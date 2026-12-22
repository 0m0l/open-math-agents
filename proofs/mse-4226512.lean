import OMAStatements.S_mse_4226512
import Mathlib
open Complex renaming cos → 𝒢,exp → 𝒥,norm_real → 𝒴,continuous_ofReal → 𝒷,sin → 𝓀,norm_exp → 𝓆,normSq_eq_norm_sq → 𝓋,conj_ofReal → 𝓌,exp_add → 𝓏,re_le_norm → 𝓐,normSq_apply → 𝓙,cpow_def_of_ne_zero → 𝓠,norm_ofNat → 𝓣,norm_le_of_forall_mem_frontier_norm_le → 𝓧,continuous_conj → 𝓫,hasSum_taylorSeries_of_entire → 𝓴,cos_zero → 𝓿,ext → 𝔀,arg → 𝔁,zero_re → 𝔄,hasDerivAt_cos → 𝔑,continuous_im → 𝔗,ofReal_log → 𝔦,ofReal_re → 𝔫,norm_conj → 𝔬,conj_conj → 𝔭,I_sq → 𝔶,log → 𝔸,re → 𝕀,im → 𝕁,taylorSeries_eq_of_entire' → 𝕱,reCLM → 𝕲,ofReal_pow → 𝕳,ofReal_cosh → 𝕴,ofRealCLM → 𝕵,norm_mul_exp_arg_mul_I → 𝕶,norm_cderiv_le → 𝕷,norm_I → 𝕸,hasDerivAt_sin → 𝕹,exp_zero → 𝕺,exp_neg → 𝕻,exp_ne_zero → 𝕼,exp_nat_mul → 𝕽,exp_log → 𝕾,differentiableOn_tsum_of_summable_norm → 𝕿,cos_sub → 𝖀,cos_neg → 𝖁,cos_mul_I → 𝖂,cos_conj → 𝖃,cos_add → 𝖄,conjCLE → 𝖅,cderiv_eq_deriv → 𝖆,borelCaratheodory → 𝖇,Gamma_ne_zero → 𝖈
open Finset renaming range → 𝒶,sum_le_sum_of_subset_of_nonneg → 𝒾,mem_sdiff → 𝓇,mem_range → 𝓈,induction_on → 𝓜,sum_nonneg → 𝓦,sum_congr → 𝓭,sum_range_succ → 𝓲,prod_le_prod → 𝓶,prod_insert → 𝓻,sum_le_sum → 𝓼,sum_insert → 𝓽,union_sdiff_of_subset → 𝔈,mem_coe → 𝔊,prod_ne_zero_iff → 𝔐,sum_range_zero → 𝔚,disjoint_sdiff → 𝔛,sum_eq_single → 𝔢,sdiff_subset → 𝔥,sum_eq_zero → 𝔪,prod_union → 𝔯,mem_erase → 𝔰,sum_mul → 𝔴,mul_sum → 𝔵,univ → 𝖊,sum_union_inter → 𝖋,sum_union → 𝖌,sum_div → 𝖍,sum_const → 𝖎,single_le_sum → 𝖏,sdiff_empty → 𝖐,prod_pow_eq_pow_sum → 𝖑,prod_eq_zero_iff → 𝖒,prod_const → 𝖓,prod_congr → 𝖔,prod_bij → 𝖕,mul_prod_erase → 𝖖,mem_union → 𝖗,mem_insert_self → 𝖘,mem_insert_of_mem → 𝖙,mem_image → 𝖚,mem_biUnion → 𝖛,image → 𝖜,empty_subset → 𝖝,disjoint_left → 𝖞,card_range → 𝖟,card_le_card → Ā,card_image_of_injOn → ā,card_eq_sum_ones → Ă,biUnion_insert → ă
open Function renaming comp_def → 𝓂,support → 𝓗,iterate_succ_apply' → 𝓛,iterate_succ_apply → 𝔅,mem_support → 𝔖,comp_apply → 𝔙,iterate_zero → 𝕮,Even → 𝕯,Bijective → 𝕰
open Multiset renaming mem_cons_of_mem → 𝓎,map_map → 𝓨,induction_on → 𝓱,mem_cons_self → 𝔎,prod_pos → 𝕨,prod_map_mul → 𝕩,prod_cons → 𝕪,mem_map → 𝕫,map_cons → 𝕬,map_congr → 𝕭
open Nat renaming cast_nonneg → 𝒲,cast_analyticOrderNatAt → 𝒽,cast_one → 𝔣,cast_add → 𝔤,factorial_zero → 𝔲,factorial_succ → 𝔳,cast_sum → 𝕆,le_ceil → 𝕊,find → 𝕧
open Polynomial renaming aeval → 𝒦,C → 𝒳,X → 𝒵,coeff_map → 𝓁,aeval_def → 𝓉,eval_map → 𝓊,leadingCoeff_ne_zero → 𝓒,coeff_eq_zero_of_natDegree_lt → 𝓮,map_mul → 𝓳,splits_iff_card_roots → 𝓷,map_C → 𝓺,coeff_C_mul_X_pow → 𝓾,leadingCoeff → 𝔉,map_ne_zero → 𝔍,eval_mul → 𝔏,map_sub → 𝔓,map_pow → 𝔔,eval_C → 𝔘,map_X → 𝔡,roots_map_of_injective_of_card_eq_natDegree → 𝕌,natDegree_map_eq_of_injective → 𝕍,natDegree_comp → 𝕎,natDegree_X_add_C → 𝕏,monic_X_add_C → 𝕐,mem_roots → 𝕒,map_zero → 𝕓,map_prod → 𝕔,map_one → 𝕕,map_comp → 𝕖,map_add → 𝕗,leadingCoeff_comp → 𝕘,finset_sum_coeff → 𝕙,finsetSum_coeff → 𝕚,eval_prod → 𝕛,eval_multiset_prod → 𝕝,eval_comp → 𝕞,eval → 𝕟,differentiable → 𝕠,coeff_zero → 𝕡,coeff_mul_C → 𝕢,coeff_add → 𝕣,aeval_conj → 𝕤,C_leadingCoeff_mul_prod_multiset_X_sub_C → 𝕥
open Real renaming exp → 𝒜,exp_pos → 𝒞,exp_le_exp → 𝒩,cosh → 𝒪,exp_add → 𝒬,sqrt → 𝒯,norm_of_nonneg → 𝒰,log → 𝒱,norm_eq_abs → 𝒸,cosh_pos → 𝒹,exp_nat_mul → 𝒻,one_le_exp → 𝒿,sq_sqrt → 𝓃,exp_zero → 𝓅,rpow_nonneg → 𝓍,rpow_mul → 𝓑,sinh → 𝓓,exp_neg → 𝓔,rpow_natCast → 𝓖,rpow_le_rpow_of_exponent_le → 𝓘,pi_gt_three → 𝓚,continuous_exp → 𝓢,dist_eq → 𝓥,sum_le_exp_of_nonneg → 𝓩,rpow_le_rpow → 𝓪,mul_rpow → 𝓬,sqrt_nonneg → 𝓰,hasDerivAt_cosh → 𝓵,exp_lt_one_iff → 𝓸,add_one_le_exp → 𝓹,rpow_sub_one → 𝔂,one_le_rpow → 𝔇,rpow_one → 𝔒,log_exp → 𝔜,exp_mul → 𝔞,rpow_pos_of_pos → 𝔧,rpow_def_of_pos → 𝔨,hasDerivAt_sinh → 𝔩,sqrt_eq_rpow → 𝔱,sinh_zero → 𝔷,rpow_neg → 𝔹,rpow_add → 𝔾,log_mul → 𝕂,exp_sum → 𝕃,exp_log → 𝕄,tendsto_exp_atBot → Ć,sqrt_sq_eq_abs → ć,sqrt_sq → Ĉ,sqrt_pos → ĉ,sqrt_mul → Ċ,sqrt_le_sqrt → ċ,sInf_of_not_bddBelow → Č,rpow_lt_one_of_one_lt_of_neg → č,pi_pos → Ď,one_rpow → Đ,one_lt_exp_iff → đ,one_le_cosh → Ē,log_rpow → ē,log_pos → Ĕ,log_one → ĕ,log_nonneg → Ė,log_le_sub_one_of_pos → ė,log_le_log → Ę,log_div → ę,hasDerivAt_log → Ě,hasDerivAt_exp → ě,exp_sub → Ĝ,exp_injective → ĝ,cosh_zero → Ğ,cosh_neg → ğ
open Set renaming univ → 𝔃,indicator_of_notMem → 𝔟,indicator_of_mem → 𝔮,EqOn → 𝕦


namespace OMA.Mse4226512Proof

open MeasureTheory Filter Topology Complex Metric Set
open OMA.S_mse_4226512

/-! ### Section 1: Hurwitz zero-location theorem and T_h strip-shrinking for polynomials -/

lemma hurwitz_zeros_in_closed {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {K : Set ℂ}
    (hK : IsClosed K)
    (hf : ∀ n, Differentiable ℂ (f n))
    (hg : Differentiable ℂ g)
    (hg_ne : ∃ w, g w ≠ 0)
    (hconv : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R))
    (hzeros : ∀ n z, f n z = 0 → z ∈ K) :
    ∀ z, g z = 0 → z ∈ K := by
  intro z₀ hz₀
  by_contra hz₀K
  obtain ⟨r₁, hr₁_pos, hr₁_disj⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z₀ hz₀K
  have hg_an : AnalyticOnNhd ℂ g 𝔃        := fun z _ => hg.analyticAt z
  have hg_iso : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := by
    rcases (hg.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      obtain ⟨w, hw⟩ := hg_ne
      have heq : 𝕦        g 0 𝔃        :=
        hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z₀) hzero
      exact hw (heq (mem_univ w))
    · exact hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hg_iso
  obtain ⟨r₂, hr₂_pos, hr₂_ne⟩ := hg_iso
  set r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  have hr_lt₁ : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have hr_lt₂ : r < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂_pos)
  have hcb_sub : closedBall z₀ r ⊆ ball z₀ r₁ := closedBall_subset_ball hr_lt₁
  have hne_sphere : ∀ w ∈ sphere z₀ r, g w ≠ 0 := by
    intro w hw
    have hdist : dist w z₀ = r := mem_sphere.mp hw
    have hne : w ≠ z₀ := by
      intro h; rw [h, dist_self] at hdist; linarith
    exact hr₂_ne (by rw [dist_eq_norm, ← mem_ball_iff_norm]; exact mem_ball.mpr (by rwa [hdist])) hne
  have hs_ne : (sphere z₀ r).Nonempty := NormedSpace.sphere_nonempty.mpr hr_pos.le
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    (isCompact_sphere z₀ r).exists_isMinOn hs_ne hg.continuous.norm.continuousOn
  set m : ℝ := ‖g w_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne_sphere w_min hw_min_mem)
  have hball_in : closedBall z₀ r ⊆ closedBall 0 (‖z₀‖ + r) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ r + ‖z₀‖ := by linarith [mem_closedBall_iff_norm.mp hw]
      _ = ‖z₀‖ + r := add_comm _ _
  have hconv_loc : TendstoUniformlyOn f g atTop (closedBall z₀ r) :=
    (hconv (‖z₀‖ + r)).mono hball_in
  rw [Metric.tendstoUniformlyOn_iff] at hconv_loc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv_loc (m / 2) (half_pos hm_pos))
  have hfN_ne : ∀ w ∈ closedBall z₀ r, f N w ≠ 0 := by
    intro w hw hfw
    have hwK : w ∈ K := hzeros N w hfw
    exact hr₁_disj (hcb_sub hw) hwK
  have hinv_bd : ∀ w ∈ frontier (ball z₀ r), ‖(f N w)⁻¹‖ ≤ 2 / m := by
    intro w hw
    have hw_sph : w ∈ sphere z₀ r := frontier_ball_subset_sphere hw
    have hgw : m ≤ ‖g w‖ := hw_min hw_sph
    have hdiff : ‖g w - f N w‖ < m / 2 := by
      simpa [dist_eq_norm] using hN N le_rfl w (sphere_subset_closedBall hw_sph)
    have hfw_ge : m / 2 ≤ ‖f N w‖ := by
      have := norm_sub_norm_le (g w) (f N w)
      linarith
    rw [norm_inv]
    exact (inv_le_comm₀ (by linarith) (by positivity)).mpr (by rw [inv_div]; exact hfw_ge)
  have hdiff_inv : DiffContOnCl ℂ (fun w => (f N w)⁻¹) (ball z₀ r) := by
    refine ⟨?_, ?_⟩
    · intro w hw
      exact ((hf N w).inv (hfN_ne w (ball_subset_closedBall hw))).differentiableWithinAt
    · intro w hw
      rw [closure_ball z₀ hr_pos.ne'] at hw
      exact ((hf N w).continuousAt.inv₀ (hfN_ne w hw)).continuousWithinAt
  have hmax := 𝓧                                             
    isBounded_ball hdiff_inv hinv_bd (subset_closure (mem_ball_self hr_pos))
  have hfz₀_lt : ‖f N z₀‖ < m / 2 := by
    have h1 : ‖g z₀ - f N z₀‖ < m / 2 := by
      simpa [dist_eq_norm] using hN N le_rfl z₀ (mem_closedBall_self hr_pos.le)
    simpa [hz₀, norm_neg] using h1
  have hfz₀_ge : m / 2 ≤ ‖f N z₀‖ := by
    rw [norm_inv] at hmax
    have hpos : 0 < ‖f N z₀‖ := norm_pos_iff.mpr (hfN_ne z₀ (mem_closedBall_self hr_pos.le))
    have := (inv_le_comm₀ hpos (by positivity)).mp hmax
    rwa [inv_div] at this
  linarith

noncomputable def shiftOp (h : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f (z + I * (h : ℂ)) + f (z - I * (h : ℂ))) / 2

lemma normSq_shift_conj_pair (a b h Δ : ℝ) (z : ℂ)
    (hb : |b| ≤ Δ) (hy : 0 < z.im) (hh : 0 < h) (hstrip : Δ ^ 2 < z.im ^ 2 + h ^ 2) :
    ‖(z - I * h - (a + I * b)) * (z - I * h - (a - I * b))‖ ^ 2 <
    ‖(z + I * h - (a + I * b)) * (z + I * h - (a - I * b))‖ ^ 2 := by
  have hb2 : b ^ 2 ≤ Δ ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
  have h1 : ‖(z - I * h - (a + I * b)) * (z - I * h - (a - I * b))‖ ^ 2 =
      ((z.re - a) ^ 2 + (z.im - h - b) ^ 2) * ((z.re - a) ^ 2 + (z.im - h + b) ^ 2) := by
    rw [norm_mul, mul_pow, ← 𝓋                        , ← 𝓋                        ,
      𝓙                   , 𝓙                   ]
    simp; ring
  have h2 : ‖(z + I * h - (a + I * b)) * (z + I * h - (a - I * b))‖ ^ 2 =
      ((z.re - a) ^ 2 + (z.im + h - b) ^ 2) * ((z.re - a) ^ 2 + (z.im + h + b) ^ 2) := by
    rw [norm_mul, mul_pow, ← 𝓋                        , ← 𝓋                        ,
      𝓙                   , 𝓙                   ]
    simp; ring
  rw [h1, h2]
  have hdiff :
      ((z.re - a) ^ 2 + (z.im + h - b) ^ 2) * ((z.re - a) ^ 2 + (z.im + h + b) ^ 2) -
      ((z.re - a) ^ 2 + (z.im - h - b) ^ 2) * ((z.re - a) ^ 2 + (z.im - h + b) ^ 2) =
      8 * z.im * h * ((z.re - a) ^ 2 + (z.im ^ 2 + h ^ 2 - b ^ 2)) := by ring
  have hpos : 0 < 8 * z.im * h * ((z.re - a) ^ 2 + (z.im ^ 2 + h ^ 2 - b ^ 2)) := by
    have hsq : 0 ≤ (z.re - a) ^ 2 := sq_nonneg _
    exact mul_pos (by positivity) (by linarith)
  exact sub_pos.mp (hdiff.symm ▸ hpos)

lemma multiset_prod_lt_of_lt {f g : α → ℝ} (ms : Multiset α) (hne : ms ≠ 0)
    (hf : ∀ x ∈ ms, 0 ≤ f x) (hfg : ∀ x ∈ ms, f x < g x) :
    (ms.map f).prod < (ms.map g).prod := by
  induction ms using 𝓱                     with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    simp only [𝕬                , 𝕪                 ]
    have ha_lt := hfg a (𝔎                      a s)
    by_cases hs : s = 0
    · subst hs; simpa using ha_lt
    · have hs_lt := ih hs (fun x hx => hf x (𝓎                        hx))
        (fun x hx => hfg x (𝓎                        hx))
      have ha_nn := hf a (𝔎                      a s)
      have hsg_pos : 0 < (s.map g).prod := by
        apply 𝕨                
        intro y hy
        obtain ⟨x, hx, rfl⟩ := 𝕫.mp                hy
        exact lt_of_le_of_lt (hf x (𝓎                        hx))
          (hfg x (𝓎                        hx))
      calc f a * (s.map f).prod
          ≤ f a * (s.map g).prod := mul_le_mul_of_nonneg_left hs_lt.le ha_nn
        _ < g a * (s.map g).prod := mul_lt_mul_of_pos_right ha_lt hsg_pos

lemma realPoly_shiftOp_roots (P : Polynomial ℝ) (hP : P ≠ 0) (h Δ : ℝ) (hh : 0 < h) (hΔ : 0 ≤ Δ)
    (hroots : ∀ z : ℂ, 𝒦                z P = 0 → |z.im| ≤ Δ) :
    ∀ z : ℂ, shiftOp h (fun w => 𝒦                w P) z = 0 →
      z.im ^ 2 ≤ max 0 (Δ ^ 2 - h ^ 2) := by
  intro z hz
  suffices hpos_case : ∀ w : ℂ, 0 < w.im →
      shiftOp h (fun u => 𝒦                u P) w = 0 → w.im ^ 2 ≤ max 0 (Δ ^ 2 - h ^ 2) by
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · have hconj : shiftOp h (fun u => 𝒦                u P) (starRingEnd ℂ z) = 0 := by
        simp only [shiftOp] at hz ⊢
        have hPconj : ∀ u : ℂ, 𝒦                (starRingEnd ℂ u) P =
            starRingEnd ℂ (𝒦                u P) := fun u => 𝕤                     P u
        have h1 : starRingEnd ℂ z + I * (h : ℂ) = starRingEnd ℂ (z - I * (h : ℂ)) := by
          simp [map_sub, map_mul, 𝓌                  ]
        have h2 : starRingEnd ℂ z - I * (h : ℂ) = starRingEnd ℂ (z + I * (h : ℂ)) := by
          simp [map_add, map_mul, 𝓌                  ]; ring
        rw [h1, h2, hPconj, hPconj, ← map_add, add_comm]
        have hsum : 𝒦                (z + I * (h : ℂ)) P + 𝒦                (z - I * (h : ℂ)) P = 0 := by
          rcases div_eq_zero_iff.mp hz with h0 | h20
          · exact h0
          · norm_num at h20
        rw [hsum, map_zero, zero_div]
      have := hpos_case (starRingEnd ℂ z) (by simpa using hlt) hconj
      simpa using this
    · rw [heq]; norm_num
    · exact hpos_case z hgt hz
  intro w hw_pos hw_zero
  by_contra hlt
  push Not at hlt
  have hstrip : Δ ^ 2 < w.im ^ 2 + h ^ 2 := by
    have := lt_of_le_of_lt (le_max_right 0 (Δ ^ 2 - h ^ 2)) hlt
    linarith
  have hsum : 𝒦                (w + I * (h : ℂ)) P + 𝒦                (w - I * (h : ℂ)) P = 0 := by
    rcases div_eq_zero_iff.mp hw_zero with h0 | h20
    · exact h0
    · norm_num at h20
  have heq_norm : ‖𝒦                (w + I * (h : ℂ)) P‖ ^ 2 =
      ‖𝒦                (w - I * (h : ℂ)) P‖ ^ 2 := by
    have : 𝒦                (w + I * (h : ℂ)) P = -𝒦                (w - I * (h : ℂ)) P :=
      eq_neg_of_add_eq_zero_left hsum
    rw [this, norm_neg]
  set Pc : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hPc_ne : Pc ≠ 0 := 𝔍                      hP
  have hPc_eval : ∀ u : ℂ, Pc.eval u = 𝒦                u P := fun u => by
    rw [𝓉                   , 𝓊                  ]
  have hsplit : Pc.Splits := IsAlgClosed.splits Pc
  have hprod_eq : ∀ u : ℂ, Pc.eval u = Pc.leadingCoeff * (Pc.roots.map fun r => u - r).prod := by
    intro u
    have hfac := 𝕥                                                  
      (𝓷.mp                                hsplit)
    have hev := congr_arg (𝕟               u) hfac
    simpa [𝔏                  , 𝔘                , 𝕝                            ,
      𝓨               , 𝓂                ] using hev.symm
  have hroots_conj : Pc.roots.map (starRingEnd ℂ) = Pc.roots := by
    have hmap : Pc.map (starRingEnd ℂ) = Pc := by
      ext n
      simp [Pc, 𝓁                   ]
    have := 𝕌                                                      (RingHom.injective (starRingEnd ℂ))
      (𝓷.mp                                hsplit)
    rw [hmap] at this
    exact this
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using 𝓱                     with
    | empty => simp
    | cons a s ih => simp [ih]
  have hpow_mprod : ∀ s : Multiset ℝ, s.prod ^ 2 = (s.map (· ^ 2)).prod := by
    intro s
    induction s using 𝓱                     with
    | empty => simp
    | cons a s ih => simp [mul_pow, ih]
  have hsq_norm : ∀ u : ℂ, ‖Pc.eval u‖ ^ 4 =
      ‖Pc.leadingCoeff‖ ^ 4 * (Pc.roots.map fun r => ‖(u - r) * (u - starRingEnd ℂ r)‖ ^ 2).prod := by
    intro u
    have h1 : ‖Pc.eval u‖ ^ 2 =
        ‖Pc.leadingCoeff‖ ^ 2 * (Pc.roots.map fun r => ‖u - r‖ ^ 2).prod := by
      rw [hprod_eq u, norm_mul, mul_pow, hnorm_mprod, hpow_mprod]
      congr 1
      rw [𝓨               , 𝓨               ]
      rfl
    have h2 : (Pc.roots.map fun r => ‖u - r‖ ^ 2).prod =
        (Pc.roots.map fun r => ‖u - starRingEnd ℂ r‖ ^ 2).prod := by
      conv_lhs => rw [← hroots_conj]
      rw [𝓨               ]
      rfl
    calc ‖Pc.eval u‖ ^ 4
        = ‖Pc.eval u‖ ^ 2 * ‖Pc.eval u‖ ^ 2 := by ring
      _ = (‖Pc.leadingCoeff‖ ^ 2 * (Pc.roots.map fun r => ‖u - r‖ ^ 2).prod) *
          (‖Pc.leadingCoeff‖ ^ 2 * (Pc.roots.map fun r => ‖u - starRingEnd ℂ r‖ ^ 2).prod) := by
          rw [h1, ← h2]
      _ = ‖Pc.leadingCoeff‖ ^ 4 *
          ((Pc.roots.map fun r => ‖u - r‖ ^ 2).prod *
           (Pc.roots.map fun r => ‖u - starRingEnd ℂ r‖ ^ 2).prod) := by ring
      _ = ‖Pc.leadingCoeff‖ ^ 4 *
          (Pc.roots.map fun r => ‖(u - r) * (u - starRingEnd ℂ r)‖ ^ 2).prod := by
          congr 1
          rw [← 𝕩                    ]
          congr 1
          apply 𝕭                  rfl
          intro r _
          rw [norm_mul, mul_pow]
  by_cases hroots_empty : Pc.roots = 0
  · have hconst : ∀ u : ℂ, 𝒦                u P = Pc.leadingCoeff := by
      intro u; rw [← hPc_eval, hprod_eq u, hroots_empty]; simp
    rw [hconst, hconst] at hsum
    have hlc : Pc.leadingCoeff ≠ 0 := 𝓒.mpr                               hPc_ne
    have : (2 : ℂ) * Pc.leadingCoeff = 0 := by linear_combination hsum
    exact mul_ne_zero two_ne_zero hlc this
  have hfactor_lt : ∀ r ∈ Pc.roots,
      ‖(w - I * h - r) * (w - I * h - starRingEnd ℂ r)‖ ^ 2 <
      ‖(w + I * h - r) * (w + I * h - starRingEnd ℂ r)‖ ^ 2 := by
    intro r hr
    have hr_zero : 𝒦                r P = 0 := by
      rw [← hPc_eval]; exact (𝕒                    hPc_ne).mp hr
    have hr_im : |r.im| ≤ Δ := hroots r hr_zero
    have hr_eq : r = (r.re : ℂ) + I * (r.im : ℂ) := by apply 𝔀           <;> simp
    have hrc_eq : starRingEnd ℂ r = (r.re : ℂ) - I * (r.im : ℂ) := by apply 𝔀           <;> simp
    have hpair := normSq_shift_conj_pair r.re r.im h Δ w hr_im hw_pos hh hstrip
    rwa [← hr_eq, ← hrc_eq] at hpair
  have hprod_lt := multiset_prod_lt_of_lt Pc.roots hroots_empty
    (fun r _ => sq_nonneg _) hfactor_lt
  have hlc_pos : 0 < ‖Pc.leadingCoeff‖ ^ 4 :=
    pow_pos (norm_pos_iff.mpr (𝓒.mpr                               hPc_ne)) 4
  have h4_lt : ‖Pc.eval (w - I * (h : ℂ))‖ ^ 4 < ‖Pc.eval (w + I * (h : ℂ))‖ ^ 4 := by
    rw [hsq_norm, hsq_norm]
    exact mul_lt_mul_of_pos_left hprod_lt hlc_pos
  have h4_eq : ‖Pc.eval (w + I * (h : ℂ))‖ ^ 4 = ‖Pc.eval (w - I * (h : ℂ))‖ ^ 4 := by
    rw [hPc_eval, hPc_eval]
    have : (‖𝒦                (w + I * (h : ℂ)) P‖ ^ 2) ^ 2 =
        (‖𝒦                (w - I * (h : ℂ)) P‖ ^ 2) ^ 2 := by rw [heq_norm]
    linarith
  linarith

noncomputable def polyShiftOpC (h : ℝ) (P : Polynomial ℝ) : Polynomial ℂ :=
  let Pc := P.map (algebraMap ℝ ℂ)
  (Pc.comp (𝒵            + 𝒳            (I * (h : ℂ))) +
   Pc.comp (𝒵            - 𝒳            (I * (h : ℂ)))) * 𝒳            (1 / 2 : ℂ)

noncomputable def polyShiftOp (h : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ 𝒶            ((polyShiftOpC h P).natDegree + 1),
    𝒳            (((polyShiftOpC h P).coeff j).re) * 𝒵            ^ j

lemma polyShiftOpC_conj (h : ℝ) (P : Polynomial ℝ) :
    (polyShiftOpC h P).map (starRingEnd ℂ) = polyShiftOpC h P := by
  have hPc : (P.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P.map (algebraMap ℝ ℂ) := by
    ext n; simp [𝓁                   ]
  simp only [polyShiftOpC, 𝓳                 , 𝕗                 , 𝕖                  , hPc,
    𝔓                 , 𝔡               , 𝓺               ]
  have h1 : (starRingEnd ℂ) (I * (h : ℂ)) = -(I * (h : ℂ)) := by
    simp [map_mul, 𝓌                  ]
  have h2 : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [map_div₀, map_one, map_ofNat]
  rw [h1, h2]
  have hadd : 𝒵            + 𝒳            (-(I * (h : ℂ))) = 𝒵            - 𝒳            (I * (h : ℂ)) := by
    rw [map_neg, sub_eq_add_neg]
  have hsub : 𝒵            - 𝒳            (-(I * (h : ℂ))) = 𝒵            + 𝒳            (I * (h : ℂ)) := by
    rw [map_neg, sub_neg_eq_add]
  rw [hadd, hsub, add_comm]

lemma polyShiftOp_map (h : ℝ) (P : Polynomial ℝ) :
    (polyShiftOp h P).map (algebraMap ℝ ℂ) = polyShiftOpC h P := by
  ext n
  rw [𝓁                   ]
  have him : ((polyShiftOpC h P).coeff n).im = 0 := by
    have hc := congr_arg (fun q => q.coeff n) (polyShiftOpC_conj h P)
    rw [𝓁                   ] at hc
    have := congr_arg 𝕁          hc
    simp at this
    linarith
  have hre_coe : ((((polyShiftOpC h P).coeff n).re : ℝ) : ℂ) = (polyShiftOpC h P).coeff n := by
    apply 𝔀           <;> simp [him]
  simp only [polyShiftOp, 𝕙                          , 𝓾                           ]
  by_cases hn : n < (polyShiftOpC h P).natDegree + 1
  · rw [𝔢                    n]
    · simp [hre_coe]
    · intro b _ hbn; simp [hbn.symm]
    · intro hn'; exact absurd (𝓈.mpr                hn) hn'
  · have hzero : (polyShiftOpC h P).coeff n = 0 :=
      𝓮                                        (by omega)
    rw [𝔪                 ]
    · simp [hzero]
    · intro b hb
      have hbn : b ≠ n := by have := 𝓈.mp                hb; omega
      simp [hbn.symm]

lemma polyShiftOp_aeval (h : ℝ) (P : Polynomial ℝ) (z : ℂ) :
    𝒦                z (polyShiftOp h P) = shiftOp h (fun w => 𝒦                w P) z := by
  rw [𝓉                   , ← 𝓊                  , polyShiftOp_map]
  simp [polyShiftOpC, shiftOp, 𝕞                   , 𝓉                   , 𝓊                  ]
  ring

lemma polyShiftOp_ne_zero (h : ℝ) (P : Polynomial ℝ) (hP : P ≠ 0) :
    polyShiftOp h P ≠ 0 := by
  intro hzero
  have hC : polyShiftOpC h P = 0 := by
    rw [← polyShiftOp_map, hzero, 𝕓                  ]
  set d := P.natDegree
  have hcoeff := congr_arg (fun q => q.coeff d) hC
  simp only [𝕡                    ] at hcoeff
  -- Leading coeff of Pc(X + c) at degree d is Pc.leadingCoeff
  set Pc := P.map (algebraMap ℝ ℂ)
  have hd_eq : Pc.natDegree = d := by
    rw [𝕍                                        (algebraMap ℝ ℂ).injective]
  have hcomp_coeff : ∀ c : ℂ, (Pc.comp (𝒵            + 𝒳            c)).coeff d = Pc.coeff d := by
    intro c
    have hmon : (𝒵            + 𝒳            c).Monic := 𝕐                        c
    have hdeg1 : (𝒵            + 𝒳            c).natDegree = 1 := 𝕏                            c
    have hdeg_comp : (Pc.comp (𝒵            + 𝒳            c)).natDegree = d := by
      rw [𝕎                        , hd_eq, hdeg1, mul_one]
    have hlc_comp : (Pc.comp (𝒵            + 𝒳            c)).leadingCoeff = Pc.leadingCoeff := by
      rw [𝕘                            (by rw [hdeg1]; exact one_ne_zero), hmon.leadingCoeff, one_pow, mul_one]
    calc (Pc.comp (𝒵            + 𝒳            c)).coeff d
        = (Pc.comp (𝒵            + 𝒳            c)).leadingCoeff := by rw [𝔉                      , hdeg_comp]
      _ = Pc.leadingCoeff := hlc_comp
      _ = Pc.coeff d := by rw [𝔉                      , hd_eq]
  have hsub_eq : 𝒵            - 𝒳            (I * (h : ℂ)) = 𝒵            + 𝒳            (-(I * (h : ℂ))) := by
    rw [map_neg, sub_eq_add_neg]
  have hcoeff' : ((Pc.comp (𝒵            + 𝒳            (I * (h : ℂ))) +
      Pc.comp (𝒵            - 𝒳            (I * (h : ℂ)))) * 𝒳            (1 / 2 : ℂ)).coeff d = 0 := hcoeff
  rw [𝕢                     , 𝕣                   , hsub_eq, hcomp_coeff, hcomp_coeff] at hcoeff'
  have hPc_d : Pc.coeff d ≠ 0 := by
    rw [← hd_eq]; exact 𝓒.mpr                               (𝔍                      hP)
  have : Pc.coeff d = 0 := by
    have h1 : (Pc.coeff d + Pc.coeff d) * (1 / 2 : ℂ) = Pc.coeff d := by ring
    rw [h1] at hcoeff'
    exact hcoeff'
  exact hPc_d this

lemma polyShiftOp_iter_aeval (h : ℝ) (P : Polynomial ℝ) (N : ℕ) (z : ℂ) :
    𝒦                z ((polyShiftOp h)^[N] P) =
      (shiftOp h)^[N] (fun w => 𝒦                w P) z := by
  induction N generalizing P with
  | zero => simp
  | succ N ih =>
    simp only [𝔅                          ]
    rw [ih (polyShiftOp h P)]
    have hf : (fun w => 𝒦                w (polyShiftOp h P)) =
        shiftOp h (fun w => 𝒦                w P) := funext (polyShiftOp_aeval h P)
    rw [hf]

lemma realPoly_shiftOp_iter_roots (P : Polynomial ℝ) (hP : P ≠ 0) (h Δ : ℝ) (hh : 0 < h) (hΔ : 0 ≤ Δ)
    (hroots : ∀ z : ℂ, 𝒦                z P = 0 → |z.im| ≤ Δ) (N : ℕ) :
    ∀ z : ℂ, (shiftOp h)^[N] (fun w => 𝒦                w P) z = 0 →
      z.im ^ 2 ≤ max 0 (Δ ^ 2 - (N : ℝ) * h ^ 2) := by
  induction N generalizing P Δ with
  | zero =>
    intro z hz
    simp only [𝕮                    , id_eq, Nat.cast_zero, zero_mul, sub_zero] at hz ⊢
    have := hroots z hz
    calc z.im ^ 2 = |z.im| ^ 2 := (sq_abs z.im).symm
      _ ≤ Δ ^ 2 := by nlinarith [abs_nonneg z.im]
      _ ≤ max 0 (Δ ^ 2) := le_max_right _ _
  | succ N ih =>
    intro z hz
    simp only [𝔅                          ] at hz
    have hP1 : polyShiftOp h P ≠ 0 := polyShiftOp_ne_zero h P hP
    set Δ₁ := 𝒯         (max 0 (Δ ^ 2 - h ^ 2))
    have hΔ₁_nn : 0 ≤ Δ₁ := 𝓰                _
    have hΔ₁_sq : Δ₁ ^ 2 = max 0 (Δ ^ 2 - h ^ 2) := 𝓃            (le_max_left _ _)
    have hroots1 : ∀ w : ℂ, 𝒦                w (polyShiftOp h P) = 0 → |w.im| ≤ Δ₁ := by
      intro w hw
      rw [polyShiftOp_aeval] at hw
      have hsq := realPoly_shiftOp_roots P hP h Δ hh hΔ hroots w hw
      rw [← ć                  ]
      exact ċ                 hsq
    have hz1 : (shiftOp h)^[N] (fun w => 𝒦                w (polyShiftOp h P)) z = 0 := by
      have hf : (fun w => 𝒦                w (polyShiftOp h P)) =
          shiftOp h (fun w => 𝒦                w P) := funext (polyShiftOp_aeval h P)
      rwa [hf]
    have hres := ih (polyShiftOp h P) hP1 Δ₁ hΔ₁_nn hroots1 z hz1
    rw [hΔ₁_sq] at hres
    refine hres.trans ?_
    simp only [𝔤           , 𝔣           ]
    apply max_le (le_max_left _ _)
    rcases le_max_iff.mp (le_rfl : max 0 (Δ ^ 2 - h ^ 2) ≤ max 0 (Δ ^ 2 - h ^ 2)) with _ | _
    · by_cases hcase : Δ ^ 2 - h ^ 2 ≤ 0
      · rw [max_eq_left hcase]
        have : 0 - (N : ℝ) * h ^ 2 ≤ 0 := by nlinarith [sq_nonneg h]
        exact this.trans (le_max_left _ _)
      · push Not at hcase
        rw [max_eq_right hcase.le]
        have : Δ ^ 2 - h ^ 2 - (N : ℝ) * h ^ 2 = Δ ^ 2 - ((N : ℝ) + 1) * h ^ 2 := by ring
        rw [this]
        exact le_max_right _ _
    · by_cases hcase : Δ ^ 2 - h ^ 2 ≤ 0
      · rw [max_eq_left hcase]
        have : 0 - (N : ℝ) * h ^ 2 ≤ 0 := by nlinarith [sq_nonneg h]
        exact this.trans (le_max_left _ _)
      · push Not at hcase
        rw [max_eq_right hcase.le]
        have : Δ ^ 2 - h ^ 2 - (N : ℝ) * h ^ 2 = Δ ^ 2 - ((N : ℝ) + 1) * h ^ 2 := by ring
        rw [this]
        exact le_max_right _ _

/-- `shiftOp h` preserves uniform convergence on closed balls. -/
lemma tendstoUniformlyOn_shiftOp {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (h : ℝ)
    (hconv : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R)) :
    ∀ R : ℝ, TendstoUniformlyOn (fun n => shiftOp h (f n)) (shiftOp h g) atTop (closedBall 0 R) := by
  intro R
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc := Metric.tendstoUniformlyOn_iff.mp (hconv (R + |h|)) ε hε
  filter_upwards [hc] with n hn z hz
  have h1 : z + I * (h : ℂ) ∈ closedBall 0 (R + |h|) := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    calc ‖z + I * (h : ℂ)‖ ≤ ‖z‖ + ‖I * (h : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + |h| := by simp
      _ ≤ R + |h| := by linarith
  have h2 : z - I * (h : ℂ) ∈ closedBall 0 (R + |h|) := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    calc ‖z - I * (h : ℂ)‖ ≤ ‖z‖ + ‖I * (h : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + |h| := by simp
      _ ≤ R + |h| := by linarith
  have hd1 : ‖g (z + I * (h : ℂ)) - f n (z + I * (h : ℂ))‖ < ε := by
    simpa [dist_eq_norm] using hn _ h1
  have hd2 : ‖g (z - I * (h : ℂ)) - f n (z - I * (h : ℂ))‖ < ε := by
    simpa [dist_eq_norm] using hn _ h2
  rw [dist_eq_norm]
  simp only [shiftOp]
  have hsub : (g (z + I * (h : ℂ)) + g (z - I * (h : ℂ))) / 2 -
      (f n (z + I * (h : ℂ)) + f n (z - I * (h : ℂ))) / 2 =
      ((g (z + I * (h : ℂ)) - f n (z + I * (h : ℂ))) +
       (g (z - I * (h : ℂ)) - f n (z - I * (h : ℂ)))) / 2 := by ring
  rw [hsub, norm_div, 𝓣                 ]
  calc ‖(g (z + I * (h : ℂ)) - f n (z + I * (h : ℂ))) +
        (g (z - I * (h : ℂ)) - f n (z - I * (h : ℂ)))‖ / 2
      ≤ (‖g (z + I * (h : ℂ)) - f n (z + I * (h : ℂ))‖ +
         ‖g (z - I * (h : ℂ)) - f n (z - I * (h : ℂ))‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ < (ε + ε) / 2 := by linarith
    _ = ε := by ring

lemma tendstoUniformlyOn_shiftOp_iter {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (h : ℝ) (N : ℕ)
    (hconv : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R)) :
    ∀ R : ℝ, TendstoUniformlyOn (fun n => (shiftOp h)^[N] (f n)) ((shiftOp h)^[N] g) atTop
      (closedBall 0 R) := by
  induction N with
  | zero => exact hconv
  | succ N ih =>
    simp only [𝓛                           ]
    exact tendstoUniformlyOn_shiftOp h ih

lemma differentiable_shiftOp {f : ℂ → ℂ} (h : ℝ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (shiftOp h f) := by
  unfold shiftOp
  fun_prop

lemma differentiable_shiftOp_iter {f : ℂ → ℂ} (h : ℝ) (N : ℕ) (hf : Differentiable ℂ f) :
    Differentiable ℂ ((shiftOp h)^[N] f) := by
  induction N with
  | zero => exact hf
  | succ N ih =>
    simp only [𝓛                           ]
    exact differentiable_shiftOp h ih

/-! ### Section 2: Analytic properties of `phi` and `H t z` -/

noncomputable def phiTerm (k : ℕ) (u : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (9 * u) -
   3 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (5 * u)) *
    𝒜        (-Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u))

lemma phi_eq_tsum (u : ℝ) : phi u = ∑' k : ℕ, phiTerm k u := rfl

lemma phiTerm_pos (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < phiTerm k u := by
  unfold phiTerm
  set n : ℝ := (k : ℝ) + 1
  have hn : 1 ≤ n := by linarith [𝒲               (α := ℝ) k]
  have hpi : 3 < Real.pi := 𝓚               
  have he4 : 1 ≤ 𝒜        (4 * u) := 𝒿               (by linarith)
  have hfactor : 2 * Real.pi ^ 2 * n ^ 4 * 𝒜        (9 * u) -
      3 * Real.pi * n ^ 2 * 𝒜        (5 * u) =
      Real.pi * n ^ 2 * 𝒜        (5 * u) * (2 * Real.pi * n ^ 2 * 𝒜        (4 * u) - 3) := by
    have hexp : 𝒜        (9 * u) = 𝒜        (5 * u) * 𝒜        (4 * u) := by
      rw [← 𝒬           ]; ring_nf
    rw [hexp]; ring
  rw [hfactor]
  have h1 : Real.pi * n ^ 2 * 𝒜        (5 * u) > 0 := by positivity
  have h2 : 0 < 2 * Real.pi * n ^ 2 * 𝒜        (4 * u) - 3 := by
    have hnn : 1 ≤ n ^ 2 := by nlinarith
    have hne : 1 ≤ n ^ 2 * 𝒜        (4 * u) := by nlinarith
    nlinarith
  exact mul_pos (mul_pos h1 h2) (𝒞            _)

lemma phiTerm_le_bound (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    phiTerm k u ≤ (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2)) *
      𝒜        (9 * u - (Real.pi / 2) * 𝒜        (4 * u)) := by
  unfold phiTerm
  set n : ℝ := (k : ℝ) + 1
  have hn : 1 ≤ n := by linarith [𝒲               (α := ℝ) k]
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have he4 : 1 ≤ 𝒜        (4 * u) := 𝒿               (by linarith)
  have hpi : 0 < Real.pi := Ď          
  have hsub : 2 * Real.pi ^ 2 * n ^ 4 * 𝒜        (9 * u) -
      3 * Real.pi * n ^ 2 * 𝒜        (5 * u) ≤ 2 * Real.pi ^ 2 * n ^ 4 * 𝒜        (9 * u) := by
    linarith [show 0 ≤ 3 * Real.pi * n ^ 2 * 𝒜        (5 * u) by positivity]
  have hexp_le : 𝒜        (-Real.pi * n ^ 2 * 𝒜        (4 * u)) ≤
      𝒜        (-(Real.pi / 2) * n ^ 2) * 𝒜        (-(Real.pi / 2) * 𝒜        (4 * u)) := by
    rw [← 𝒬           ]
    apply 𝒩.mpr              
    have h1 : n ^ 2 ≤ n ^ 2 * 𝒜        (4 * u) := by nlinarith
    have h2 : 𝒜        (4 * u) ≤ n ^ 2 * 𝒜        (4 * u) := by nlinarith
    have h3 : (Real.pi / 2) * n ^ 2 ≤ (Real.pi / 2) * (n ^ 2 * 𝒜        (4 * u)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (Real.pi / 2) * 𝒜        (4 * u) ≤ (Real.pi / 2) * (n ^ 2 * 𝒜        (4 * u)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  calc (2 * Real.pi ^ 2 * n ^ 4 * 𝒜        (9 * u) -
        3 * Real.pi * n ^ 2 * 𝒜        (5 * u)) *
        𝒜        (-Real.pi * n ^ 2 * 𝒜        (4 * u))
      ≤ (2 * Real.pi ^ 2 * n ^ 4 * 𝒜        (9 * u)) *
        (𝒜        (-(Real.pi / 2) * n ^ 2) * 𝒜        (-(Real.pi / 2) * 𝒜        (4 * u))) := by
        exact mul_le_mul hsub hexp_le (𝒞            _).le (by positivity)
    _ = (2 * Real.pi ^ 2 * n ^ 4 * 𝒜        (-(Real.pi / 2) * n ^ 2)) *
        (𝒜        (9 * u) * 𝒜        (-(Real.pi / 2) * 𝒜        (4 * u))) := by ring
    _ = (2 * Real.pi ^ 2 * n ^ 4 * 𝒜        (-(Real.pi / 2) * n ^ 2)) *
        𝒜        (9 * u - (Real.pi / 2) * 𝒜        (4 * u)) := by
        rw [← 𝒬           ]; congr 2; ring

lemma summable_phiCoeff :
    Summable (fun k : ℕ => 2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 *
      𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2)) := by
  have hgeom : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 4 * (𝒜        (-1)) ^ k) := by
    have hnorm : ‖𝒜        (-1)‖ < 1 := by
      rw [𝒰                   (𝒞            _).le, 𝓸                  ]; norm_num
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 4 hnorm
    have h1 := (summable_nat_add_iff 1).mpr h0
    have h2 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 4 * (𝒜        (-1)) ^ k) := by
      have heq : (fun k : ℕ => ((k : ℝ) + 1) ^ 4 * (𝒜        (-1)) ^ k) =
          fun k => (𝒜        (-1))⁻¹ * ((((k + 1 : ℕ) : ℝ) ^ 4) * (𝒜        (-1)) ^ (k + 1)) := by
        ext k
        simp only [𝔤           , 𝔣           , pow_succ]
        have hne : 𝒜        (-1) ≠ 0 := (𝒞            _).ne'
        field_simp
      rw [heq]
      exact h1.mul_left _
    exact h2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hgeom.mul_left (2 * Real.pi ^ 2))
  set n : ℝ := (k : ℝ) + 1
  have hn : 1 ≤ n := by linarith [𝒲               (α := ℝ) k]
  have hpi : 3 < Real.pi := 𝓚               
  have hexp : 𝒜        (-(Real.pi / 2) * n ^ 2) ≤ (𝒜        (-1)) ^ k := by
    rw [← 𝒻               ]
    apply 𝒩.mpr              
    have : (k : ℝ) ≤ n ^ 2 := by nlinarith
    nlinarith
  have hfac : 0 ≤ 2 * Real.pi ^ 2 * n ^ 4 := by positivity
  calc 2 * Real.pi ^ 2 * n ^ 4 * 𝒜        (-(Real.pi / 2) * n ^ 2)
      ≤ 2 * Real.pi ^ 2 * n ^ 4 * (𝒜        (-1)) ^ k := mul_le_mul_of_nonneg_left hexp hfac
    _ = 2 * Real.pi ^ 2 * (n ^ 4 * (𝒜        (-1)) ^ k) := by ring

lemma summable_phiTerm {u : ℝ} (hu : 0 ≤ u) : Summable (fun k => phiTerm k u) := by
  refine Summable.of_nonneg_of_le (fun k => (phiTerm_pos k hu).le) (fun k => phiTerm_le_bound k hu) ?_
  exact summable_phiCoeff.mul_right _

lemma phi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < phi u := by
  rw [phi_eq_tsum]
  exact (phiTerm_pos 0 hu).trans_le ((summable_phiTerm hu).le_tsum 0 (fun k _ => (phiTerm_pos k hu).le))

lemma continuousOn_phi : ContinuousOn phi (Ici 0) := by
  have hM : ∀ k (u : ℝ), u ∈ Ici (0 : ℝ) →
      ‖phiTerm k u‖ ≤ 2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 *
        𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) * 𝒜        10 := by
    intro k u hu
    have hu0 : 0 ≤ u := hu
    rw [𝒰                   (phiTerm_pos k hu0).le]
    refine (phiTerm_le_bound k hu0).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply 𝒩.mpr              
    have he4 : 1 + 4 * u + (4 * u) ^ 2 / 2 ≤ 𝒜        (4 * u) := by
      have h := 𝓩                         (show 0 ≤ 4 * u by linarith) 3
      simp [𝓲                    , Nat.factorial] at h
      linarith
    have hpi : 3 < Real.pi := 𝓚               
    nlinarith [sq_nonneg (u - 1)]
  change ContinuousOn (fun u => ∑' k : ℕ, phiTerm k u) (Ici 0)
  exact continuousOn_tsum (fun k => by unfold phiTerm; fun_prop)
    (summable_phiCoeff.mul_right _) hM

lemma exists_exp_mul_phi_bound (t : ℝ) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u → 𝒜        (t * u ^ 2) * phi u ≤ C * 𝒜        (-2 * u ^ 3) := by
  set C₀ : ℝ := ∑' k : ℕ, 2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 *
    𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2)
  have hC₀_pos : 0 < C₀ := by
    refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2 * ((0 : ℕ) + 1 : ℝ) ^ 4 *
      𝒜        (-(Real.pi / 2) * ((0 : ℕ) + 1 : ℝ) ^ 2)) ?_
    exact summable_phiCoeff.le_tsum 0 (fun k _ => by positivity)
  set B : ℝ := (|t| + 1) ^ 3 + 9 * (|t| + 1)
  refine ⟨C₀ * 𝒜        B, by positivity, fun u hu => ?_⟩
  have hphi_le : phi u ≤ C₀ * 𝒜        (9 * u - (Real.pi / 2) * 𝒜        (4 * u)) := by
    rw [phi_eq_tsum]
    calc ∑' k : ℕ, phiTerm k u
        ≤ ∑' k : ℕ, (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2)) *
          𝒜        (9 * u - (Real.pi / 2) * 𝒜        (4 * u)) :=
          (summable_phiTerm hu).tsum_le_tsum (fun k => phiTerm_le_bound k hu)
            (summable_phiCoeff.mul_right _)
      _ = C₀ * 𝒜        (9 * u - (Real.pi / 2) * 𝒜        (4 * u)) := tsum_mul_right
  have he4 : (4 * u) ^ 3 / 6 ≤ 𝒜        (4 * u) := by
    have h := 𝓩                         (show 0 ≤ 4 * u by linarith) 4
    simp only [𝓲                    , 𝔚                    , 𝔳                 , 𝔲                 ] at h
    norm_num at h
    have h1 : 0 ≤ 4 * u := by linarith
    have h2 : 0 ≤ (4 * u) ^ 2 / 2 := by positivity
    linarith
  have hpi : 3 < Real.pi := 𝓚               
  have hexp_ineq : t * u ^ 2 + (9 * u - (Real.pi / 2) * 𝒜        (4 * u)) ≤ B - 2 * u ^ 3 := by
    have h1 : 16 * u ^ 3 ≤ (Real.pi / 2) * 𝒜        (4 * u) := by
      have h16 : (4 * u) ^ 3 / 6 = 32 / 3 * u ^ 3 := by ring
      rw [h16] at he4
      have hu3 : 0 ≤ u ^ 3 := by positivity
      nlinarith [𝒞            (4 * u)]
    have h2 : t * u ^ 2 + 9 * u - 14 * u ^ 3 ≤ B := by
      have ht : t ≤ |t| := le_abs_self t
      by_cases hle : u ≤ |t| + 1
      · have hu2 : u ^ 2 ≤ (|t| + 1) ^ 2 := by nlinarith [abs_nonneg t]
        have hu3 : 0 ≤ 14 * u ^ 3 := by positivity
        nlinarith [abs_nonneg t]
      · push Not at hle
        have hu1 : 1 ≤ u := by linarith [abs_nonneg t]
        have htu : t * u ^ 2 ≤ u ^ 3 := by nlinarith [abs_nonneg t]
        have h9u : 9 * u ≤ 9 * u ^ 3 := by nlinarith
        have hB : 0 ≤ B := by positivity
        nlinarith
    linarith
  calc 𝒜        (t * u ^ 2) * phi u
      ≤ 𝒜        (t * u ^ 2) * (C₀ * 𝒜        (9 * u - (Real.pi / 2) * 𝒜        (4 * u))) :=
        mul_le_mul_of_nonneg_left hphi_le (𝒞            _).le
    _ = C₀ * 𝒜        (t * u ^ 2 + (9 * u - (Real.pi / 2) * 𝒜        (4 * u))) := by
        rw [mul_left_comm, ← 𝒬           ]
    _ ≤ C₀ * 𝒜        (B - 2 * u ^ 3) :=
        mul_le_mul_of_nonneg_left (𝒩.mpr               hexp_ineq) hC₀_pos.le
    _ = (C₀ * 𝒜        B) * 𝒜        (-2 * u ^ 3) := by
        rw [show B - 2 * u ^ 3 = B + -2 * u ^ 3 by ring, 𝒬           ]; ring

lemma integrableOn_exp_neg_cube_mul_exp (R : ℝ) :
    IntegrableOn (fun u : ℝ => 𝒜        (-2 * u ^ 3 + R * u)) (Ioi 0) volume := by
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have hRR' : R ≤ R' := le_max_left _ _
  have hint : IntegrableOn (fun u : ℝ => 𝒜        (R' ^ (3 / 2 : ℝ) + 1) * 𝒜        (-u)) (Ioi 0) volume := by
    exact (integrableOn_exp_neg_Ioi 0).const_mul _
  refine hint.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [𝒰                   (𝒞            _).le, ← 𝒬           ]
  apply 𝒩.mpr              
  -- Show R' * u ≤ R'^(3/2) + u^3 and u ≤ u^3 + 1
  have hsq : 𝒯         R' ^ 2 = R' := 𝓃            hR'
  have h32 : R' ^ (3 / 2 : ℝ) = 𝒯         R' ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, 𝓑             hR', ← 𝔱                ]
    norm_cast
  have hyoung : 3 * R' * u ≤ 2 * R' ^ (3 / 2 : ℝ) + u ^ 3 := by
    rw [h32]
    have hpos : 0 ≤ (𝒯         R' - u) ^ 2 * (2 * 𝒯         R' + u) := by
      have : 0 ≤ 𝒯         R' := 𝓰                _
      positivity
    nlinarith [hsq]
  have hcube : u ≤ u ^ 3 + 1 := by
    by_cases h1 : u ≤ 1
    · nlinarith [sq_nonneg u]
    · push Not at h1; nlinarith [sq_nonneg u]
  have hR'u : R * u ≤ R' * u := mul_le_mul_of_nonneg_right hRR' hu0
  have h32nn : 0 ≤ R' ^ (3 / 2 : ℝ) := 𝓍                hR' _
  have hu3nn : 0 ≤ u ^ 3 := by positivity
  linarith

lemma norm_cos_mul_real_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖𝒢           (z * (u : ℂ))‖ ≤ 𝒜        (‖z‖ * u) := by
  rw [𝒢          ]
  have h1 : ‖𝒥           (z * (u : ℂ) * I)‖ ≤ 𝒜        (‖z‖ * u) := by
    rw [𝓆               ]
    apply 𝒩.mpr              
    calc (z * (u : ℂ) * I).re ≤ ‖z * (u : ℂ) * I‖ := 𝓐                  _
      _ = ‖z‖ * u := by simp [𝒰                   hu]
  have h2 : ‖𝒥           (-(z * (u : ℂ)) * I)‖ ≤ 𝒜        (‖z‖ * u) := by
    rw [𝓆               ]
    apply 𝒩.mpr              
    calc (-(z * (u : ℂ)) * I).re ≤ ‖-(z * (u : ℂ)) * I‖ := 𝓐                  _
      _ = ‖z‖ * u := by simp [𝒰                   hu]
  rw [norm_div, 𝓣                 ]
  calc ‖𝒥           (z * ↑u * I) + 𝒥           (-(z * ↑u) * I)‖ / 2
      ≤ (‖𝒥           (z * ↑u * I)‖ + ‖𝒥           (-(z * ↑u) * I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (𝒜        (‖z‖ * u) + 𝒜        (‖z‖ * u)) / 2 := by linarith
    _ = 𝒜        (‖z‖ * u) := by ring

lemma norm_sin_mul_real_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖𝓀           (z * (u : ℂ))‖ ≤ 𝒜        (‖z‖ * u) := by
  rw [𝓀          ]
  have h1 : ‖𝒥           (-(z * (u : ℂ)) * I)‖ ≤ 𝒜        (‖z‖ * u) := by
    rw [𝓆               ]
    apply 𝒩.mpr              
    calc (-(z * (u : ℂ)) * I).re ≤ ‖-(z * (u : ℂ)) * I‖ := 𝓐                  _
      _ = ‖z‖ * u := by simp [𝒰                   hu]
  have h2 : ‖𝒥           (z * (u : ℂ) * I)‖ ≤ 𝒜        (‖z‖ * u) := by
    rw [𝓆               ]
    apply 𝒩.mpr              
    calc (z * (u : ℂ) * I).re ≤ ‖z * (u : ℂ) * I‖ := 𝓐                  _
      _ = ‖z‖ * u := by simp [𝒰                   hu]
  rw [norm_div, norm_mul, 𝕸             , mul_one, 𝓣                 ]
  calc ‖𝒥           (-(z * ↑u) * I) - 𝒥           (z * ↑u * I)‖ / 2
      ≤ (‖𝒥           (-(z * ↑u) * I)‖ + ‖𝒥           (z * ↑u * I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (𝒜        (‖z‖ * u) + 𝒜        (‖z‖ * u)) / 2 := by linarith
    _ = 𝒜        (‖z‖ * u) := by ring

lemma integrableOn_H_integrand (t : ℝ) (z : ℂ) :
    IntegrableOn (fun u : ℝ => ((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ)))
      (Ioi 0) volume := by
  obtain ⟨C, hC_pos, hC⟩ := exists_exp_mul_phi_bound t
  have hint : IntegrableOn (fun u : ℝ => C * 𝒜        (-2 * u ^ 3 + ‖z‖ * u)) (Ioi 0) volume :=
    (integrableOn_exp_neg_cube_mul_exp ‖z‖).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => ((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ)))
      (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact 𝒷.comp_continuousOn                        
      ((by fun_prop : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2)) (Ioi 0)).mul
        (continuousOn_phi.mono Ioi_subset_Ici_self))
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [norm_mul, 𝒴                , 𝒰                   (mul_nonneg (𝒞            _).le (phi_pos hu0).le)]
  calc 𝒜        (t * u ^ 2) * phi u * ‖𝒢           (z * (u : ℂ))‖
      ≤ (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (‖z‖ * u) :=
        mul_le_mul (hC u hu0) (norm_cos_mul_real_le z hu0) (norm_nonneg _) (by positivity)
    _ = C * 𝒜        (-2 * u ^ 3 + ‖z‖ * u) := by rw [mul_assoc, ← 𝒬           ]

lemma differentiable_H (t : ℝ) : Differentiable ℂ (H t) := by
  intro z₀
  obtain ⟨C, hC_pos, hC⟩ := exists_exp_mul_phi_bound t
  let F : ℂ → ℝ → ℂ := fun z u =>
    ((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z u =>
    -((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * (u : ℂ) * 𝓀           (z * (u : ℂ))
  let bound : ℝ → ℝ := fun u => C * 𝒜        (-2 * u ^ 3 + (‖z₀‖ + 2) * u)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (x₀ := z₀) (s := ball z₀ 1)
    (F := F) (F' := F') (bound := bound)
    (ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z => (integrableOn_H_integrand t z).aestronglyMeasurable)
    (integrableOn_H_integrand t z₀)
    (by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      have hphi_c : ContinuousOn (fun u : ℝ => ((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ)) (Ioi 0) :=
        𝒷.comp_continuousOn                        
          ((by fun_prop : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2)) (Ioi 0)).mul
            (continuousOn_phi.mono Ioi_subset_Ici_self))
      exact ((hphi_c.neg.mul 𝒷.continuousOn                        ).mul (by fun_prop)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
      have hu0 : 0 ≤ u := le_of_lt hu
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
        linarith [norm_sub_norm_le z z₀]
      have hu_exp : u ≤ 𝒜        u := by linarith [𝓹                   u]
      show ‖-((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * (u : ℂ) * 𝓀           (z * (u : ℂ))‖ ≤
        C * 𝒜        (-2 * u ^ 3 + (‖z₀‖ + 2) * u)
      rw [norm_mul, norm_mul, norm_neg, 𝒴                , 𝒴                ,
        𝒰                   (mul_nonneg (𝒞            _).le (phi_pos hu0).le),
        𝒰                   hu0]
      calc 𝒜        (t * u ^ 2) * phi u * u * ‖𝓀           (z * (u : ℂ))‖
          ≤ (C * 𝒜        (-2 * u ^ 3)) * 𝒜        u * 𝒜        (‖z‖ * u) := by
            have h1 := mul_le_mul (hC u hu0) hu_exp hu0 (by positivity)
            exact mul_le_mul h1 (norm_sin_mul_real_le z hu0) (norm_nonneg _) (by positivity)
        _ = C * 𝒜        (-2 * u ^ 3 + (‖z‖ + 1) * u) := by
            rw [mul_assoc, mul_assoc, ← 𝒬           , ← 𝒬           ]; congr 2; ring
        _ ≤ C * 𝒜        (-2 * u ^ 3 + (‖z₀‖ + 2) * u) := by
            apply mul_le_mul_of_nonneg_left _ hC_pos.le
            apply 𝒩.mpr              
            nlinarith)
    ((integrableOn_exp_neg_cube_mul_exp (‖z₀‖ + 2)).const_mul C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ z _
      have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (u : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => 𝒢           (w * (u : ℂ)))
          (-𝓀           (z * (u : ℂ)) * (u : ℂ)) z :=
        by simpa only [𝓂                ] using (𝔑                      (z * (u : ℂ))).comp z h1
      have h3 := h2.const_mul ((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ)
      exact h3.congr_deriv (by ring))
  exact hres.2.differentiableAt

lemma H_even (t : ℝ) (z : ℂ) : H t (-z) = H t z := by
  unfold H
  congr 1; ext u
  rw [neg_mul, 𝖁              ]

lemma H_conj (t : ℝ) (z : ℂ) : H t (starRingEnd ℂ z) = starRingEnd ℂ (H t z) := by
  unfold H
  have hcomm : starRingEnd ℂ (∫ u in Ioi (0 : ℝ),
      ((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ))) =
      ∫ u in Ioi (0 : ℝ), starRingEnd ℂ (((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) *
        𝒢           (z * (u : ℂ))) := by
    exact (𝖅.integral_comp_comm              
      (fun u : ℝ => ((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ)))).symm
  rw [hcomm]
  congr 1; ext u
  rw [map_mul, 𝓌                  , ← 𝖃               , map_mul, 𝓌                  ]

lemma H_zero_ne_zero (t : ℝ) : H t 0 ≠ 0 := by
  have hre : 0 < (H t 0).re := by
    have heq : H t 0 = ((∫ u in Ioi (0 : ℝ), 𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) := by
      unfold H
      simp only [zero_mul, 𝓿               , mul_one]
      exact integral_ofReal
    rw [heq, 𝔫                ]
    have hint_real : IntegrableOn (fun u : ℝ => 𝒜        (t * u ^ 2) * phi u) (Ioi 0) volume := by
      have h := integrableOn_H_integrand t 0
      simp only [zero_mul, 𝓿               , mul_one] at h
      exact 𝕲.integrable_comp             h
    refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_real |>.mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (𝒞            _).le (phi_pos hu.le).le
    · have hsub : Ioi (0 : ℝ) ⊆ 𝓗                (fun u : ℝ => 𝒜        (t * u ^ 2) * phi u) ∩ Ioi 0 := by
        intro u hu
        exact ⟨mul_ne_zero (𝒞            _).ne' (phi_pos hu.le).ne', hu⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  intro h0
  rw [h0, 𝔄              ] at hre
  linarith

lemma H_growth_bound (t : ℝ) :
    ∃ A > 0, ∀ z : ℂ, ‖H t z‖ ≤ A * 𝒜        (‖z‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_exp_mul_phi_bound t
  set I0 : ℝ := ∫ u in Ioi (0 : ℝ), 𝒜        (-u ^ 3)
  have hint_cube : IntegrableOn (fun u : ℝ => 𝒜        (-u ^ 3)) (Ioi 0) volume := by
    have h := (integrableOn_exp_neg_Ioi 0).const_mul (𝒜        1)
    refine h.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [𝒰                   (𝒞            _).le, ← 𝒬           ]
    apply 𝒩.mpr              
    have hu0 : 0 ≤ u := hu.le
    by_cases h1 : u ≤ 1 <;> nlinarith [sq_nonneg u]
  have hI0_pos : 0 < I0 := by
    refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_cube |>.mpr ?_
    · filter_upwards with u; exact (𝒞            _).le
    · have hsub : Ioi (0 : ℝ) ⊆ 𝓗                (fun u : ℝ => 𝒜        (-u ^ 3)) ∩ Ioi 0 := by
        intro u hu; exact ⟨(𝒞            _).ne', hu⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  refine ⟨C * I0, by positivity, fun z => ?_⟩
  unfold H
  calc ‖∫ u in Ioi (0 : ℝ), ((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ))‖
      ≤ ∫ u in Ioi (0 : ℝ), ‖((𝒜        (t * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), C * 𝒜        (‖z‖ ^ (3 / 2 : ℝ)) * 𝒜        (-u ^ 3) := by
        refine setIntegral_mono_on (integrableOn_H_integrand t z).norm
          (hint_cube.const_mul _) measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 ≤ u := hu.le
        rw [norm_mul, 𝒴                ,
          𝒰                   (mul_nonneg (𝒞            _).le (phi_pos hu0).le)]
        have hsq : 𝒯         ‖z‖ ^ 2 = ‖z‖ := 𝓃            (norm_nonneg z)
        have h32 : ‖z‖ ^ (3 / 2 : ℝ) = 𝒯         ‖z‖ ^ 3 := by
          rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, 𝓑             (norm_nonneg z),
            ← 𝔱                ]
          norm_cast
        have hyoung : 3 * ‖z‖ * u ≤ 2 * ‖z‖ ^ (3 / 2 : ℝ) + u ^ 3 := by
          rw [h32]
          have : 0 ≤ (𝒯         ‖z‖ - u) ^ 2 * (2 * 𝒯         ‖z‖ + u) := by
            have := 𝓰                ‖z‖
            positivity
          nlinarith [hsq]
        have h32nn : 0 ≤ ‖z‖ ^ (3 / 2 : ℝ) := 𝓍                (norm_nonneg z) _
        have hu3nn : 0 ≤ u ^ 3 := by positivity
        calc 𝒜        (t * u ^ 2) * phi u * ‖𝒢           (z * (u : ℂ))‖
            ≤ (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (‖z‖ * u) :=
              mul_le_mul (hC u hu0) (norm_cos_mul_real_le z hu0) (norm_nonneg _) (by positivity)
          _ = C * 𝒜        (-2 * u ^ 3 + ‖z‖ * u) := by rw [mul_assoc, ← 𝒬           ]
          _ ≤ C * 𝒜        (‖z‖ ^ (3 / 2 : ℝ) + (-u ^ 3)) :=
              mul_le_mul_of_nonneg_left (𝒩.mpr               (by linarith)) hC_pos.le
          _ = C * 𝒜        (‖z‖ ^ (3 / 2 : ℝ)) * 𝒜        (-u ^ 3) := by
              rw [𝒬           , mul_assoc]
    _ = (C * I0) * 𝒜        (‖z‖ ^ (3 / 2 : ℝ)) := by
        rw [integral_const_mul]; ring

lemma cosh_bounds (x : ℝ) : 1 + x ^ 2 / 2 ≤ 𝒪         x ∧ 𝒪         x ≤ 𝒜        (x ^ 2 / 2) := by
  suffices hnn : ∀ y : ℝ, 0 ≤ y → 1 + y ^ 2 / 2 ≤ 𝒪         y ∧ 𝒪         y ≤ 𝒜        (y ^ 2 / 2) by
    rcases le_or_gt 0 x with hx | hx
    · exact hnn x hx
    · have h := hnn (-x) (by linarith)
      simpa [ğ            , neg_sq] using h
  intro y hy
  have hsinh_ge : ∀ s : ℝ, 0 ≤ s → s ≤ 𝓓         s := by
    intro s hs
    have hmono : MonotoneOn (fun r => 𝓓         r - r) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro r hr
      have hd : HasDerivAt (fun r => 𝓓         r - r) (𝒪         r - 1) r :=
        (𝔩                    r).sub (hasDerivAt_id r)
      rw [hd.deriv]
      linarith [Ē                r]
    have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    simp only [𝔷             , sub_zero] at this
    linarith
  have h1 : 1 + y ^ 2 / 2 ≤ 𝒪         y := by
    have hmono : MonotoneOn (fun r => 𝒪         r - (1 + r ^ 2 / 2)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro r hr
      have hd : HasDerivAt (fun r => 𝒪         r - (1 + r ^ 2 / 2)) (𝓓         r - r) r := by
        have hsq : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (2 * r ^ (2 - 1) / 2) r :=
          (hasDerivAt_pow 2 r).div_const 2
        have hd2 : HasDerivAt (fun r : ℝ => 1 + r ^ 2 / 2) r r :=
          ((hasDerivAt_const r (1 : ℝ)).add hsq).congr_deriv (by ring)
        exact (𝓵                    r).sub hd2
      rw [hd.deriv]
      have hr0 : 0 ≤ r := by
        rw [interior_Ici] at hr; exact hr.le
      linarith [hsinh_ge r hr0]
    have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
    simp only [Ğ             , ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, sub_self] at this
    linarith
  have h2 : 𝒪         y ≤ 𝒜        (y ^ 2 / 2) := by
    have hsinh_le : ∀ s : ℝ, 0 ≤ s → 𝓓         s ≤ s * 𝒪         s := by
      intro s hs
      have hanti : AntitoneOn (fun r => 𝓓         r - r * 𝒪         r) (Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop)
        intro r hr
        have hd : HasDerivAt (fun r => 𝓓         r - r * 𝒪         r) (-r * 𝓓         r) r := by
          have hprod := (hasDerivAt_id r).mul (𝓵                    r)
          exact ((𝔩                    r).sub hprod).congr_deriv (by simp only [id_eq]; ring)
        rw [hd.deriv]
        have hr0 : 0 ≤ r := by rw [interior_Ici] at hr; exact hr.le
        have hsr : 0 ≤ 𝓓         r := by linarith [hsinh_ge r hr0]
        nlinarith
      have := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
      simp only [𝔷             , zero_mul, sub_self] at this
      linarith
    have hanti : AntitoneOn (fun r => 𝒜        (-(r ^ 2 / 2)) * 𝒪         r) (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro r hr
      have hd : HasDerivAt (fun r => 𝒜        (-(r ^ 2 / 2)) * 𝒪         r)
          (𝒜        (-(r ^ 2 / 2)) * (𝓓         r - r * 𝒪         r)) r := by
        have hd1 : HasDerivAt (fun r : ℝ => 𝒜        (-(r ^ 2 / 2)))
            (𝒜        (-(r ^ 2 / 2)) * (-r)) r := by
          have hsq : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-(2 * r ^ (2 - 1) / 2)) r :=
            ((hasDerivAt_pow 2 r).div_const 2).neg
          exact (hsq.congr_deriv (by ring)).exp
        exact (hd1.mul (𝓵                    r)).congr_deriv (by ring)
      rw [hd.deriv]
      have hr0 : 0 ≤ r := by rw [interior_Ici] at hr; exact hr.le
      exact mul_nonpos_of_nonneg_of_nonpos (𝒞            _).le (by linarith [hsinh_le r hr0])
    have := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
    simp at this
    rw [𝓔           ] at this
    calc 𝒪         y = 𝒜        (y ^ 2 / 2) * ((𝒜        (y ^ 2 / 2))⁻¹ * 𝒪         y) := by
          field_simp
      _ ≤ 𝒜        (y ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left this (𝒞            _).le
      _ = 𝒜        (y ^ 2 / 2) := mul_one _
  exact ⟨h1, h2⟩

lemma shiftOp_iter_H (t h : ℝ) (N : ℕ) (z : ℂ) :
    (shiftOp h)^[N] (H t) z =
      ∫ u in Ioi (0 : ℝ),
        ((𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N : ℝ) : ℂ) *
          𝒢           (z * (u : ℂ)) := by
  induction N generalizing z with
  | zero => simp [H]
  | succ N ih =>
    simp only [𝓛                           , shiftOp]
    rw [ih (z + I * (h : ℂ)), ih (z - I * (h : ℂ))]
    have hint_g : ∀ w : ℂ, IntegrableOn
        (fun u : ℝ => ((𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N : ℝ) : ℂ) *
          𝒢           (w * (u : ℂ))) (Ioi 0) volume := by
      intro w
      obtain ⟨C, hC_pos, hC⟩ := exists_exp_mul_phi_bound (t + (N : ℝ) * h ^ 2 / 2)
      have hint := (integrableOn_exp_neg_cube_mul_exp ‖w‖).const_mul C
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ => ((𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N : ℝ) : ℂ) *
            𝒢           (w * (u : ℂ))) (volume.restrict (Ioi 0)) := by
        apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
        refine ContinuousOn.mul ?_ (by fun_prop)
        exact 𝒷.comp_continuousOn                        
          ((((by fun_prop : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2)) (Ioi 0)).mul
            (continuousOn_phi.mono Ioi_subset_Ici_self))).mul (by fun_prop))
      refine hint.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := hu.le
      rw [norm_mul, 𝒴                ,
        𝒰                   (mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
          (pow_nonneg (𝒹             _).le N))]
      have hcosh : (𝒪         (h * u)) ^ N ≤ 𝒜        ((N : ℝ) * h ^ 2 / 2 * u ^ 2) := by
        calc (𝒪         (h * u)) ^ N
            ≤ (𝒜        ((h * u) ^ 2 / 2)) ^ N :=
              pow_le_pow_left₀ (𝒹             _).le (cosh_bounds (h * u)).2 N
          _ = 𝒜        ((N : ℝ) * ((h * u) ^ 2 / 2)) := (𝒻                _ N).symm
          _ = 𝒜        ((N : ℝ) * h ^ 2 / 2 * u ^ 2) := by congr 1; ring
      have hprod : 𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N ≤
          C * 𝒜        (-2 * u ^ 3) := by
        calc 𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N
            ≤ 𝒜        (t * u ^ 2) * phi u * 𝒜        ((N : ℝ) * h ^ 2 / 2 * u ^ 2) :=
              mul_le_mul_of_nonneg_left hcosh (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
          _ = 𝒜        ((t + (N : ℝ) * h ^ 2 / 2) * u ^ 2) * phi u := by
              rw [add_mul, 𝒬           ]; ring
          _ ≤ C * 𝒜        (-2 * u ^ 3) := hC u hu0
      calc 𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N * ‖𝒢           (w * (u : ℂ))‖
          ≤ (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (‖w‖ * u) :=
            mul_le_mul hprod (norm_cos_mul_real_le w hu0) (norm_nonneg _) (by positivity)
        _ = C * 𝒜        (-2 * u ^ 3 + ‖w‖ * u) := by rw [mul_assoc, ← 𝒬           ]
    rw [← integral_add (hint_g _) (hint_g _), ← integral_div]
    congr 1; ext u
    have hcos_avg : (𝒢           ((z + I * (h : ℂ)) * (u : ℂ)) +
        𝒢           ((z - I * (h : ℂ)) * (u : ℂ))) / 2 =
        ((𝒪         (h * u) : ℝ) : ℂ) * 𝒢           (z * (u : ℂ)) := by
      have h1 : (z + I * (h : ℂ)) * (u : ℂ) = z * (u : ℂ) + (h * u : ℝ) * I := by
        push_cast; ring
      have h2 : (z - I * (h : ℂ)) * (u : ℂ) = z * (u : ℂ) - (h * u : ℝ) * I := by
        push_cast; ring
      rw [h1, h2, 𝖄              , 𝖀              ]
      have hci : 𝒢           (((h * u : ℝ) : ℂ) * I) = ((𝒪         (h * u) : ℝ) : ℂ) := by
        rw [𝖂                , 𝕴                  ]
      rw [hci]
      ring
    calc (((𝒜        (t * u ^ 2) * phi u * 𝒪         (h * u) ^ N : ℝ) : ℂ) *
            𝒢           ((z + I * (h : ℂ)) * (u : ℂ)) +
          ((𝒜        (t * u ^ 2) * phi u * 𝒪         (h * u) ^ N : ℝ) : ℂ) *
            𝒢           ((z - I * (h : ℂ)) * (u : ℂ))) / 2
        = ((𝒜        (t * u ^ 2) * phi u * 𝒪         (h * u) ^ N : ℝ) : ℂ) *
            ((𝒢           ((z + I * (h : ℂ)) * (u : ℂ)) +
              𝒢           ((z - I * (h : ℂ)) * (u : ℂ))) / 2) := by ring
      _ = ((𝒜        (t * u ^ 2) * phi u * 𝒪         (h * u) ^ N : ℝ) : ℂ) *
            (((𝒪         (h * u) : ℝ) : ℂ) * 𝒢           (z * (u : ℂ))) := by rw [hcos_avg]
      _ = ((𝒜        (t * u ^ 2) * phi u * 𝒪         (h * u) ^ (N + 1) : ℝ) : ℂ) *
            𝒢           (z * (u : ℂ)) := by
          push_cast [pow_succ]; ring

lemma shiftOp_iter_H_zero_ne_zero (t h : ℝ) (N : ℕ) : (shiftOp h)^[N] (H t) 0 ≠ 0 := by
  rw [shiftOp_iter_H]
  have hre : 0 < (∫ u in Ioi (0 : ℝ),
      ((𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N : ℝ) : ℂ) *
        𝒢           ((0 : ℂ) * (u : ℂ))).re := by
    have heq : (∫ u in Ioi (0 : ℝ),
        ((𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N : ℝ) : ℂ) *
          𝒢           ((0 : ℂ) * (u : ℂ))) =
        ((∫ u in Ioi (0 : ℝ), 𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N : ℝ) : ℂ) := by
      simp only [zero_mul, 𝓿               , mul_one]
      exact integral_ofReal
    rw [heq, 𝔫                ]
    obtain ⟨C, hC_pos, hC⟩ := exists_exp_mul_phi_bound (t + (N : ℝ) * h ^ 2 / 2)
    have hint_real : IntegrableOn
        (fun u : ℝ => 𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N) (Ioi 0) volume := by
      have hint := (integrableOn_exp_neg_cube_mul_exp 0).const_mul C
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ => 𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N)
          (volume.restrict (Ioi 0)) := by
        apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
        exact (((by fun_prop : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2)) (Ioi 0)).mul
          (continuousOn_phi.mono Ioi_subset_Ici_self))).mul (by fun_prop)
      refine hint.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := hu.le
      rw [𝒰                   (mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
        (pow_nonneg (𝒹             _).le N))]
      have hcosh : (𝒪         (h * u)) ^ N ≤ 𝒜        ((N : ℝ) * h ^ 2 / 2 * u ^ 2) := by
        calc (𝒪         (h * u)) ^ N
            ≤ (𝒜        ((h * u) ^ 2 / 2)) ^ N :=
              pow_le_pow_left₀ (𝒹             _).le (cosh_bounds (h * u)).2 N
          _ = 𝒜        ((N : ℝ) * ((h * u) ^ 2 / 2)) := (𝒻                _ N).symm
          _ = 𝒜        ((N : ℝ) * h ^ 2 / 2 * u ^ 2) := by congr 1; ring
      calc 𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N
          ≤ 𝒜        (t * u ^ 2) * phi u * 𝒜        ((N : ℝ) * h ^ 2 / 2 * u ^ 2) :=
            mul_le_mul_of_nonneg_left hcosh (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
        _ = 𝒜        ((t + (N : ℝ) * h ^ 2 / 2) * u ^ 2) * phi u := by
            rw [add_mul, 𝒬           ]; ring
        _ ≤ C * 𝒜        (-2 * u ^ 3) := hC u hu0
        _ = C * 𝒜        (-2 * u ^ 3 + 0 * u) := by ring_nf
    refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_real |>.mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu.le).le)
        (pow_nonneg (𝒹             _).le N)
    · have hsub : Ioi (0 : ℝ) ⊆
          𝓗                (fun u : ℝ => 𝒜        (t * u ^ 2) * phi u * (𝒪         (h * u)) ^ N) ∩ Ioi 0 := by
        intro u hu
        exact ⟨mul_ne_zero (mul_ne_zero (𝒞            _).ne' (phi_pos hu.le).ne')
          (pow_ne_zero N (𝒹             _).ne'), hu⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  intro h0
  rw [h0, 𝔄              ] at hre
  linarith

lemma tendsto_cosh_pow_exp (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (𝒪         (𝒯         (2 * a / (n + 1 : ℝ)))) ^ (n + 1))
      atTop (𝓝 (𝒜        a)) := by
  have hlow : Tendsto (fun n : ℕ => (1 + a / ((n : ℝ) + 1)) ^ (n + 1)) atTop (𝓝 (𝒜        a)) := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hlog : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * 𝒱        (1 + a / ((n : ℝ) + 1))) atTop (𝓝 a) := by
        have hd : HasDerivAt 𝒱        1 1 := by simpa using Ě                   one_ne_zero
        have hsl := hd.tendsto_slope_zero
        have harg : Tendsto (fun n : ℕ => a / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n => div_ne_zero ha_pos.ne' (by positivity)⟩
          have h0 : Tendsto (fun n : ℕ => a * (1 / ((n : ℝ) + 1))) atTop (𝓝 (a * 0)) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
          have h0' : Tendsto (fun n : ℕ => a / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            refine h0.congr (fun n => by ring) |>.trans ?_
            simp
          exact h0'
        have hcomp := (hsl.comp harg).const_mul a
        simp only [smul_eq_mul, ĕ           , sub_zero, mul_one, 𝓂                ] at hcomp
        refine hcomp.congr' (Eventually.of_forall fun n => ?_)
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [ha_pos.ne', hn]
      have hexp := (𝓢.tendsto                   a).comp hlog
      refine hexp.congr' (Eventually.of_forall fun n => ?_)
      simp only [𝓂                ]
      rw [← 𝓖                , 𝔨                    (by positivity)]
      congr 1
      push_cast; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have harg : (𝒯         (2 * a / ((n : ℝ) + 1))) ^ 2 / 2 = a / ((n : ℝ) + 1) := by
      rw [𝓃            (by positivity)]; ring
    have hcb := (cosh_bounds (𝒯         (2 * a / ((n : ℝ) + 1)))).1
    rw [harg] at hcb
    exact pow_le_pow_left₀ (by positivity) hcb (n + 1)
  · intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have harg : (𝒯         (2 * a / ((n : ℝ) + 1))) ^ 2 / 2 = a / ((n : ℝ) + 1) := by
      rw [𝓃            (by positivity)]; ring
    have hcb := (cosh_bounds (𝒯         (2 * a / ((n : ℝ) + 1)))).2
    rw [harg] at hcb
    calc (𝒪         (𝒯         (2 * a / ((n : ℝ) + 1)))) ^ (n + 1)
        ≤ (𝒜        (a / ((n : ℝ) + 1))) ^ (n + 1) :=
          pow_le_pow_left₀ (𝒹             _).le hcb (n + 1)
      _ = 𝒜        (((n + 1 : ℕ) : ℝ) * (a / ((n : ℝ) + 1))) := (𝒻                _ _).symm
      _ = 𝒜        a := by
          congr 1
          push_cast
          field_simp

lemma tendstoUniformlyOn_shiftOp_H (t δ : ℝ) (hδ : 0 < δ) (R : ℝ) :
    TendstoUniformlyOn
      (fun n : ℕ => (shiftOp (𝒯         (2 * δ / ((n : ℝ) + 1))))^[n + 1] (H t))
      (H (t + δ)) atTop (closedBall 0 R) := by
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  -- Dominated convergence for the z-independent error integral
  let err : ℕ → ℝ → ℝ := fun n u =>
    𝒜        (t * u ^ 2) * phi u *
      |(𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) - 𝒜        (δ * u ^ 2)| *
      𝒜        (R' * u)
  obtain ⟨C, hC_pos, hC⟩ := exists_exp_mul_phi_bound (t + δ)
  let dom : ℝ → ℝ := fun u => 2 * C * 𝒜        (-2 * u ^ 3 + R' * u)
  have hdom_int : IntegrableOn dom (Ioi 0) volume :=
    (integrableOn_exp_neg_cube_mul_exp R').const_mul (2 * C)
  have herr_tendsto : Tendsto (fun n => ∫ u in Ioi (0 : ℝ), err n u) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ∫ u in Ioi (0 : ℝ), err n u) atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · simpa using hlim
    · intro n
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      have hc1 : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2) * phi u) (Ioi 0) :=
        (by fun_prop : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2)) (Ioi 0)).mul
          (continuousOn_phi.mono Ioi_subset_Ici_self)
      have hc2 : ContinuousOn (fun u : ℝ =>
          |(𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) - 𝒜        (δ * u ^ 2)|) (Ioi 0) := by
        fun_prop
      exact (hc1.mul hc2).mul (by fun_prop)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := hu.le
      rw [𝒰                   (mul_nonneg (mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
        (abs_nonneg _)) (𝒞            _).le)]
      have hcosh : (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) ≤
          𝒜        (δ * u ^ 2) := by
        have h1 := (cosh_bounds (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)).2
        calc (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1)
            ≤ (𝒜        ((𝒯         (2 * δ / ((n : ℝ) + 1)) * u) ^ 2 / 2)) ^ (n + 1) :=
              pow_le_pow_left₀ (𝒹             _).le h1 _
          _ = 𝒜        (((n + 1 : ℕ) : ℝ) * ((𝒯         (2 * δ / ((n : ℝ) + 1)) * u) ^ 2 / 2)) :=
              (𝒻                _ _).symm
          _ = 𝒜        (δ * u ^ 2) := by
              congr 1
              rw [mul_pow, 𝓃            (by positivity)]
              push_cast
              have hn : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp
      have habs : |(𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) -
          𝒜        (δ * u ^ 2)| ≤ 2 * 𝒜        (δ * u ^ 2) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hcosh)]
        linarith [pow_nonneg (𝒹             (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)).le (n + 1)]
      calc err n u
          ≤ 𝒜        (t * u ^ 2) * phi u * (2 * 𝒜        (δ * u ^ 2)) * 𝒜        (R' * u) := by
            dsimp only [err]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left habs (mul_nonneg (𝒞            _).le (phi_pos hu0).le))
              (𝒞            _).le
        _ = 2 * (𝒜        ((t + δ) * u ^ 2) * phi u) * 𝒜        (R' * u) := by
            rw [add_mul, 𝒬           ]; ring
        _ ≤ 2 * (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (R' * u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num))
              (𝒞            _).le
        _ = dom u := by
            dsimp only [dom]; rw [𝒬           ]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := hu.le
      have harg : ∀ n : ℕ, 𝒯         (2 * δ / ((n : ℝ) + 1)) * u =
          𝒯         (2 * (δ * u ^ 2) / ((n : ℝ) + 1)) := by
        intro n
        conv_lhs => rw [← Ĉ            hu0]
        rw [← Ċ             (by positivity)]
        congr 1
        ring
      have hlim : Tendsto
          (fun n : ℕ => (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1))
          atTop (𝓝 (𝒜        (δ * u ^ 2))) := by
        simp_rw [harg]
        exact tendsto_cosh_pow_exp (δ * u ^ 2) (by positivity)
      have hsub : Tendsto
          (fun n : ℕ => |(𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) -
            𝒜        (δ * u ^ 2)|)
          atTop (𝓝 0) := by
        have h := (hlim.sub (tendsto_const_nhds (x := 𝒜        (δ * u ^ 2)))).abs
        simpa [sub_self, abs_zero] using h
      simpa [err] using (hsub.const_mul (𝒜        (t * u ^ 2) * phi u)).mul_const (𝒜        (R' * u))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr_tendsto) ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn z hz => ?_⟩
  have hn := hN n hn
  have hzR' : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)
  rw [dist_eq_norm, shiftOp_iter_H]
  have hint_n : IntegrableOn
      (fun u : ℝ => ((𝒜        (t * u ^ 2) * phi u *
        (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) : ℝ) : ℂ) *
        𝒢           (z * (u : ℂ))) (Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ => ((𝒜        (t * u ^ 2) * phi u *
          (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) : ℝ) : ℂ) *
          𝒢           (z * (u : ℂ))) (volume.restrict (Ioi 0)) := by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact 𝒷.comp_continuousOn                        
        ((((by fun_prop : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2)) (Ioi 0)).mul
          (continuousOn_phi.mono Ioi_subset_Ici_self))).mul (by fun_prop))
    refine hdom_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := hu.le
    rw [norm_mul, 𝒴                ,
      𝒰                   (mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
        (pow_nonneg (𝒹             _).le _))]
    have hcosh : (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) ≤
        𝒜        (δ * u ^ 2) := by
      have h1 := (cosh_bounds (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)).2
      calc (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1)
          ≤ (𝒜        ((𝒯         (2 * δ / ((n : ℝ) + 1)) * u) ^ 2 / 2)) ^ (n + 1) :=
            pow_le_pow_left₀ (𝒹             _).le h1 _
        _ = 𝒜        (((n + 1 : ℕ) : ℝ) * ((𝒯         (2 * δ / ((n : ℝ) + 1)) * u) ^ 2 / 2)) :=
            (𝒻                _ _).symm
        _ = 𝒜        (δ * u ^ 2) := by
            congr 1; rw [mul_pow, 𝓃            (by positivity)]; push_cast
            have : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
    calc 𝒜        (t * u ^ 2) * phi u *
          (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) * ‖𝒢           (z * (u : ℂ))‖
        ≤ 𝒜        (t * u ^ 2) * phi u * 𝒜        (δ * u ^ 2) * 𝒜        (R' * u) := by
          have h1 : 𝒜        (t * u ^ 2) * phi u *
              (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) ≤
              𝒜        (t * u ^ 2) * phi u * 𝒜        (δ * u ^ 2) :=
            mul_le_mul_of_nonneg_left hcosh (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
          have h2 : ‖𝒢           (z * (u : ℂ))‖ ≤ 𝒜        (R' * u) :=
            (norm_cos_mul_real_le z hu0).trans (𝒩.mpr               (mul_le_mul_of_nonneg_right hzR' hu0))
          exact mul_le_mul h1 h2 (norm_nonneg _) (by
            exact mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu0).le) (𝒞            _).le)
      _ = (𝒜        ((t + δ) * u ^ 2) * phi u) * 𝒜        (R' * u) := by
          rw [add_mul, 𝒬           ]; ring
      _ ≤ (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (R' * u) :=
          mul_le_mul_of_nonneg_right (hC u hu0) (𝒞            _).le
      _ ≤ 2 * C * 𝒜        (-2 * u ^ 3 + R' * u) := by
          rw [𝒬           ]; linarith [show 0 ≤ C * 𝒜        (-2 * u ^ 3) * 𝒜        (R' * u) by positivity]
  have herr_int : IntegrableOn (err n) (Ioi 0) volume := by
    refine hdom_int.mono' ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      have hc1 : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2) * phi u) (Ioi 0) :=
        (by fun_prop : ContinuousOn (fun u : ℝ => 𝒜        (t * u ^ 2)) (Ioi 0)).mul
          (continuousOn_phi.mono Ioi_subset_Ici_self)
      have hc2 : ContinuousOn (fun u : ℝ =>
          |(𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) - 𝒜        (δ * u ^ 2)|) (Ioi 0) := by
        fun_prop
      exact (hc1.mul hc2).mul (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := hu.le
      rw [𝒰                   (mul_nonneg (mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
        (abs_nonneg _)) (𝒞            _).le)]
      have hcosh : (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) ≤
          𝒜        (δ * u ^ 2) := by
        have h1 := (cosh_bounds (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)).2
        calc (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1)
            ≤ (𝒜        ((𝒯         (2 * δ / ((n : ℝ) + 1)) * u) ^ 2 / 2)) ^ (n + 1) :=
              pow_le_pow_left₀ (𝒹             _).le h1 _
          _ = 𝒜        (((n + 1 : ℕ) : ℝ) * ((𝒯         (2 * δ / ((n : ℝ) + 1)) * u) ^ 2 / 2)) :=
              (𝒻                _ _).symm
          _ = 𝒜        (δ * u ^ 2) := by
              congr 1; rw [mul_pow, 𝓃            (by positivity)]; push_cast
              have : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp
      have habs : |(𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) -
          𝒜        (δ * u ^ 2)| ≤ 2 * 𝒜        (δ * u ^ 2) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hcosh)]
        linarith [pow_nonneg (𝒹             (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)).le (n + 1)]
      calc err n u
          ≤ 𝒜        (t * u ^ 2) * phi u * (2 * 𝒜        (δ * u ^ 2)) * 𝒜        (R' * u) := by
            dsimp only [err]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left habs (mul_nonneg (𝒞            _).le (phi_pos hu0).le))
              (𝒞            _).le
        _ = 2 * (𝒜        ((t + δ) * u ^ 2) * phi u) * 𝒜        (R' * u) := by
            rw [add_mul, 𝒬           ]; ring
        _ ≤ 2 * (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (R' * u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num))
              (𝒞            _).le
        _ = dom u := by dsimp only [dom]; rw [𝒬           ]; ring
  have hdiff : ‖H (t + δ) z - ∫ u in Ioi (0 : ℝ),
      ((𝒜        (t * u ^ 2) * phi u *
        (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) : ℝ) : ℂ) *
        𝒢           (z * (u : ℂ))‖ ≤ ∫ u in Ioi (0 : ℝ), err n u := by
    unfold H
    rw [← integral_sub (integrableOn_H_integrand (t + δ) z) hint_n]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ((integrableOn_H_integrand (t + δ) z).sub hint_n).norm
      herr_int measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := hu.le
    have hfac : ((𝒜        ((t + δ) * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ)) -
        ((𝒜        (t * u ^ 2) * phi u *
          (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1) : ℝ) : ℂ) *
          𝒢           (z * (u : ℂ)) =
        ((𝒜        (t * u ^ 2) * phi u *
          (𝒜        (δ * u ^ 2) - (𝒪         (𝒯         (2 * δ / ((n : ℝ) + 1)) * u)) ^ (n + 1)) : ℝ) : ℂ) *
          𝒢           (z * (u : ℂ)) := by
      push_cast [add_mul, 𝒬           ]; ring
    rw [hfac, norm_mul, 𝒴                , 𝒸               , abs_mul,
      abs_of_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu0).le), abs_sub_comm]
    have hcos : ‖𝒢           (z * (u : ℂ))‖ ≤ 𝒜        (R' * u) :=
      (norm_cos_mul_real_le z hu0).trans (𝒩.mpr               (mul_le_mul_of_nonneg_right hzR' hu0))
    exact mul_le_mul_of_nonneg_left hcos (mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu0).le)
      (abs_nonneg _))
  have herr_lt : ∫ u in Ioi (0 : ℝ), err n u < ε := by
    have h := hn
    rw [𝓥           , sub_zero, abs_of_nonneg] at h
    · exact h
    · exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
        mul_nonneg (mul_nonneg (mul_nonneg (𝒞            _).le (phi_pos hu.le).le) (abs_nonneg _))
          (𝒞            _).le
  exact hdiff.trans_lt herr_lt

lemma tendstoUniformlyOn_H_to_zero (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => H (1 / ((n : ℝ) + 1))) (H 0) atTop (closedBall 0 R) := by
  set R' := max R 0
  let err : ℕ → ℝ → ℝ := fun n u =>
    phi u * |𝒜        ((1 / ((n : ℝ) + 1)) * u ^ 2) - 1| * 𝒜        (R' * u)
  obtain ⟨C, hC_pos, hC⟩ := exists_exp_mul_phi_bound 1
  let dom : ℝ → ℝ := fun u => 2 * C * 𝒜        (-2 * u ^ 3 + R' * u)
  have hdom_int : IntegrableOn dom (Ioi 0) volume :=
    (integrableOn_exp_neg_cube_mul_exp R').const_mul (2 * C)
  have herr_le_dom : ∀ n : ℕ, ∀ u ∈ Ioi (0 : ℝ), err n u ≤ dom u := by
    intro n u hu
    have hu0 : 0 ≤ u := hu.le
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [𝒲               (α := ℝ) n]
    have hexp_ge : 1 ≤ 𝒜        ((1 / ((n : ℝ) + 1)) * u ^ 2) := 𝒿               (by positivity)
    have hexp_le : 𝒜        ((1 / ((n : ℝ) + 1)) * u ^ 2) ≤ 𝒜        (1 * u ^ 2) := by
      apply 𝒩.mpr              ; nlinarith [sq_nonneg u]
    have habs : |𝒜        ((1 / ((n : ℝ) + 1)) * u ^ 2) - 1| ≤ 2 * 𝒜        (1 * u ^ 2) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge)]
      linarith [𝒞            (1 * u ^ 2)]
    calc err n u
        ≤ phi u * (2 * 𝒜        (1 * u ^ 2)) * 𝒜        (R' * u) := by
          dsimp only [err]
          have hphi_nn : 0 ≤ phi u := (phi_pos hu0).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hphi_nn) (𝒞            _).le
      _ = 2 * (𝒜        (1 * u ^ 2) * phi u) * 𝒜        (R' * u) := by ring
      _ ≤ 2 * (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (R' * u) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num))
            (𝒞            _).le
      _ = dom u := by dsimp only [dom]; rw [𝒬           ]; ring
  have herr_tendsto : Tendsto (fun n => ∫ u in Ioi (0 : ℝ), err n u) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => ∫ u in Ioi (0 : ℝ), err n u) atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · simpa using hlim
    · intro n
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      have hc : ContinuousOn (fun u : ℝ => |𝒜        (1 / ((n : ℝ) + 1) * u ^ 2) - 1|) (Ioi 0) := by
        fun_prop
      exact ((continuousOn_phi.mono Ioi_subset_Ici_self).mul hc).mul (by fun_prop)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [𝒰                   (mul_nonneg (mul_nonneg (phi_pos hu.le).le (abs_nonneg _))
        (𝒞            _).le)]
      exact herr_le_dom n u hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * u ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (u ^ 2)
      have h1 : Tendsto (fun n : ℕ => |𝒜        ((1 / ((n : ℝ) + 1)) * u ^ 2) - 1|) atTop (𝓝 0) := by
        have h := (((𝓢.tendsto                   0).comp h0).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
        simpa [𝓅            , sub_self, abs_zero] using h
      simpa [err] using (h1.const_mul (phi u)).mul_const (𝒜        (R' * u))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr_tendsto) ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn z hz => ?_⟩
  have hn := hN n hn
  have hzR' : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)
  rw [dist_eq_norm]
  have herr_int : IntegrableOn (err n) (Ioi 0) volume := by
    refine hdom_int.mono' ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      have hc : ContinuousOn (fun u : ℝ => |𝒜        (1 / ((n : ℝ) + 1) * u ^ 2) - 1|) (Ioi 0) := by
        fun_prop
      exact ((continuousOn_phi.mono Ioi_subset_Ici_self).mul hc).mul (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [𝒰                   (mul_nonneg (mul_nonneg (phi_pos hu.le).le (abs_nonneg _))
        (𝒞            _).le)]
      exact herr_le_dom n u hu
  have hdiff : ‖H 0 z - H (1 / ((n : ℝ) + 1)) z‖ ≤ ∫ u in Ioi (0 : ℝ), err n u := by
    unfold H
    rw [← integral_sub (integrableOn_H_integrand 0 z) (integrableOn_H_integrand _ z)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ((integrableOn_H_integrand 0 z).sub (integrableOn_H_integrand _ z)).norm
      herr_int measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := hu.le
    have hfac : ((𝒜        (0 * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ)) -
        ((𝒜        (1 / ((n : ℝ) + 1) * u ^ 2) * phi u : ℝ) : ℂ) * 𝒢           (z * (u : ℂ)) =
        ((phi u * (1 - 𝒜        (1 / ((n : ℝ) + 1) * u ^ 2)) : ℝ) : ℂ) * 𝒢           (z * (u : ℂ)) := by
      simp only [zero_mul, 𝓅            , one_mul]; push_cast; ring
    rw [hfac, norm_mul, 𝒴                , 𝒸               , abs_mul,
      abs_of_nonneg (phi_pos hu0).le, abs_sub_comm]
    have hcos : ‖𝒢           (z * (u : ℂ))‖ ≤ 𝒜        (R' * u) :=
      (norm_cos_mul_real_le z hu0).trans (𝒩.mpr               (mul_le_mul_of_nonneg_right hzR' hu0))
    exact mul_le_mul_of_nonneg_left hcos (mul_nonneg (phi_pos hu0).le (abs_nonneg _))
  have herr_lt : ∫ u in Ioi (0 : ℝ), err n u < ε := by
    have h := hn
    rw [𝓥           , sub_zero, abs_of_nonneg] at h
    · exact h
    · exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
        mul_nonneg (mul_nonneg (phi_pos hu.le).le (abs_nonneg _)) (𝒞            _).le
  exact hdiff.trans_lt herr_lt

/-! ### Section 3: Exact identity `16 * H 0 z = 1 + s * (s - 1) * completedRiemannZeta₀ s` -/

noncomputable def psi (x : ℝ) : ℝ :=
  ∑' k : ℕ, 𝒜        (-Real.pi * ((k : ℝ) + 1) ^ 2 * x)

noncomputable def fJacTerm (k : ℕ) (u : ℝ) : ℝ :=
  𝒜        (u - Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u))

noncomputable def fJacTerm' (k : ℕ) (u : ℝ) : ℝ :=
  (1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)) * fJacTerm k u

noncomputable def fJacTerm'' (k : ℕ) (u : ℝ) : ℝ :=
  (1 - 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) +
   16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * u)) * fJacTerm k u

noncomputable def fJac (u : ℝ) : ℝ := ∑' k : ℕ, fJacTerm k u
noncomputable def fJac' (u : ℝ) : ℝ := ∑' k : ℕ, fJacTerm' k u
noncomputable def fJac'' (u : ℝ) : ℝ := ∑' k : ℕ, fJacTerm'' k u

lemma fJac_eq_exp_mul_psi (u : ℝ) : fJac u = 𝒜        u * psi (𝒜        (4 * u)) := by
  unfold fJac psi fJacTerm
  rw [← tsum_mul_left]
  congr 1; ext k
  rw [sub_eq_add_neg, 𝒬           ]
  congr 1; ring

lemma hasDerivAt_fJacTerm (k : ℕ) (u : ℝ) : HasDerivAt (fJacTerm k) (fJacTerm' k u) u := by
  unfold fJacTerm fJacTerm'
  set n : ℝ := (k : ℝ) + 1
  have h1 : HasDerivAt (fun v : ℝ => v - Real.pi * n ^ 2 * 𝒜        (4 * v))
      (1 - 4 * Real.pi * n ^ 2 * 𝒜        (4 * u)) u := by
    have he : HasDerivAt (fun v : ℝ => 𝒜        (4 * v)) (𝒜        (4 * u) * 4) u :=
      (((hasDerivAt_id u).const_mul 4).exp).congr_deriv (by simp only [id_eq]; ring)
    exact ((hasDerivAt_id u).sub (he.const_mul (Real.pi * n ^ 2))).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by dsimp only [fJacTerm]; ring)

lemma hasDerivAt_fJacTerm' (k : ℕ) (u : ℝ) : HasDerivAt (fJacTerm' k) (fJacTerm'' k u) u := by
  unfold fJacTerm' fJacTerm''
  set n : ℝ := (k : ℝ) + 1
  have hfac : HasDerivAt (fun v : ℝ => 1 - 4 * Real.pi * n ^ 2 * 𝒜        (4 * v))
      (-16 * Real.pi * n ^ 2 * 𝒜        (4 * u)) u := by
    have he : HasDerivAt (fun v : ℝ => 𝒜        (4 * v)) (𝒜        (4 * u) * 4) u :=
      (((hasDerivAt_id u).const_mul 4).exp).congr_deriv (by simp only [id_eq]; ring)
    exact ((hasDerivAt_const u (1 : ℝ)).sub (he.const_mul (4 * Real.pi * n ^ 2))).congr_deriv (by ring)
  have hprod := hfac.mul (hasDerivAt_fJacTerm k u)
  refine hprod.congr_deriv ?_
  unfold fJacTerm'
  have hexp : 𝒜        (8 * u) = 𝒜        (4 * u) * 𝒜        (4 * u) := by
    rw [← 𝒬           ]; ring_nf
  rw [hexp]; ring

lemma fJacTerm''_sub_fJacTerm (k : ℕ) (u : ℝ) :
    fJacTerm'' k u - fJacTerm k u = 8 * phiTerm k u := by
  unfold fJacTerm'' fJacTerm phiTerm
  set n : ℝ := (k : ℝ) + 1
  have h1 : 𝒜        (u - Real.pi * n ^ 2 * 𝒜        (4 * u)) =
      𝒜        u * 𝒜        (-Real.pi * n ^ 2 * 𝒜        (4 * u)) := by
    rw [sub_eq_add_neg, 𝒬           ]; congr 2; ring
  have h5 : 𝒜        (5 * u) = 𝒜        (4 * u) * 𝒜        u := by
    rw [← 𝒬           ]; ring_nf
  have h9 : 𝒜        (9 * u) = 𝒜        (8 * u) * 𝒜        u := by
    rw [← 𝒬           ]; ring_nf
  rw [h1, h5, h9]
  ring

lemma summable_pow_mul_exp_neg_sq (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p * 𝒜        (-c * ((k : ℝ) + 1) ^ 2)) := by
  have hnorm : ‖𝒜        (-c)‖ < 1 := by
    rw [𝒰                   (𝒞            _).le, 𝓸                  ]; linarith
  have h0 := summable_pow_mul_geometric_of_norm_lt_one p hnorm
  have h1 := (summable_nat_add_iff 1).mpr h0
  have hgeom : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p * (𝒜        (-c)) ^ k) := by
    have heq : (fun k : ℕ => ((k : ℝ) + 1) ^ p * (𝒜        (-c)) ^ k) =
        fun k => (𝒜        (-c))⁻¹ * ((((k + 1 : ℕ) : ℝ) ^ p) * (𝒜        (-c)) ^ (k + 1)) := by
      ext k
      simp only [𝔤           , 𝔣           , pow_succ]
      have hne : 𝒜        (-c) ≠ 0 := (𝒞            _).ne'
      field_simp
    rw [heq]; exact h1.mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [𝒲               (α := ℝ) k]
  have hexp : 𝒜        (-c * ((k : ℝ) + 1) ^ 2) ≤ (𝒜        (-c)) ^ k := by
    rw [← 𝒻               ]
    apply 𝒩.mpr              
    nlinarith
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

lemma summable_fJacTerm (u : ℝ) : Summable (fun k => fJacTerm k u) := by
  have hc : 0 < Real.pi * 𝒜        (4 * u) := by positivity
  have hs := (summable_pow_mul_exp_neg_sq 0 hc).mul_left (𝒜        u)
  refine Summable.of_nonneg_of_le (fun k => 𝒞            _ |>.le) (fun k => ?_) hs
  unfold fJacTerm
  rw [sub_eq_add_neg, 𝒬           ]
  simp only [pow_zero, one_mul]
  apply mul_le_mul_of_nonneg_left _ (𝒞            _).le
  apply 𝒩.mpr              
  linarith [show Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) =
    Real.pi * 𝒜        (4 * u) * ((k : ℝ) + 1) ^ 2 by ring]

lemma hasDerivAt_fJac_and_fJac' (a b : ℝ) (hab : a < b) :
    (∀ u ∈ Ioo a b, HasDerivAt fJac (fJac' u) u) ∧
    (∀ u ∈ Ioo a b, HasDerivAt fJac' (fJac'' u) u) := by
  set c : ℝ := Real.pi * 𝒜        (4 * a)
  have hc_pos : 0 < c := by positivity
  set M₁ : ℝ := 𝒜        b
  set M₂ : ℝ := 1 + 4 * Real.pi * 𝒜        (4 * b)
  set M₃ : ℝ := 1 + 24 * Real.pi * 𝒜        (4 * b) + 16 * Real.pi ^ 2 * 𝒜        (8 * b)
  have hbound_exp : ∀ (k : ℕ) (u : ℝ), u ∈ Ioo a b →
      fJacTerm k u ≤ M₁ * 𝒜        (-c * ((k : ℝ) + 1) ^ 2) := by
    intro k u hu
    unfold fJacTerm
    rw [sub_eq_add_neg, 𝒬           ]
    have h1 : 𝒜        u ≤ M₁ := 𝒩.mpr               hu.2.le
    have h2 : 𝒜        (-(Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u))) ≤
        𝒜        (-c * ((k : ℝ) + 1) ^ 2) := by
      apply 𝒩.mpr              
      have he4 : 𝒜        (4 * a) ≤ 𝒜        (4 * u) := 𝒩.mpr               (by linarith [hu.1])
      have hfac : 0 ≤ Real.pi * ((k : ℝ) + 1) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left he4 hfac
      dsimp only [c]; linarith
    exact mul_le_mul h1 h2 (𝒞            _).le (𝒞            _).le
  have h1_sum : Summable (fun k : ℕ => M₂ * M₁ * (((k : ℝ) + 1) ^ 2 * 𝒜        (-c * ((k : ℝ) + 1) ^ 2))) :=
    (summable_pow_mul_exp_neg_sq 2 hc_pos).mul_left (M₂ * M₁)
  have h2_sum : Summable (fun k : ℕ => M₃ * M₁ * (((k : ℝ) + 1) ^ 4 * 𝒜        (-c * ((k : ℝ) + 1) ^ 2))) :=
    (summable_pow_mul_exp_neg_sq 4 hc_pos).mul_left (M₃ * M₁)
  have hd1 : ∀ u ∈ Ioo a b, HasDerivAt fJac (fJac' u) u := by
    intro u hu
    refine hasDerivAt_tsum_of_isPreconnected h1_sum isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => hasDerivAt_fJacTerm k y) ?_ hu (summable_fJacTerm u) hu
    intro k y hy
    unfold fJacTerm'
    rw [𝒸               , abs_mul, abs_of_nonneg (show 0 ≤ fJacTerm k y from (𝒞            _).le)]
    have hn1 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [𝒲               (α := ℝ) k]
    have he4 : 𝒜        (4 * y) ≤ 𝒜        (4 * b) := 𝒩.mpr               (by linarith [hy.2])
    have habs : |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y)| ≤
        M₂ * ((k : ℝ) + 1) ^ 2 := by
      have htri : |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y)| ≤
          1 + 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) := by
        calc |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y)|
            ≤ |1| + |4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y)| := abs_sub _ _
          _ = 1 + 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) := by
              rw [abs_one, abs_of_nonneg (by positivity)]
      refine htri.trans ?_
      dsimp only [M₂]
      have : 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) ≤
          4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * b) :=
        mul_le_mul_of_nonneg_left he4 (by positivity)
      nlinarith
    calc |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y)| * fJacTerm k y
        ≤ (M₂ * ((k : ℝ) + 1) ^ 2) * (M₁ * 𝒜        (-c * ((k : ℝ) + 1) ^ 2)) :=
          mul_le_mul habs (hbound_exp k y hy) (𝒞            _).le (by positivity)
      _ = M₂ * M₁ * (((k : ℝ) + 1) ^ 2 * 𝒜        (-c * ((k : ℝ) + 1) ^ 2)) := by ring
  have hd2 : ∀ u ∈ Ioo a b, HasDerivAt fJac' (fJac'' u) u := by
    intro u hu
    have hsum' : Summable (fun k => fJacTerm' k u) := by
      refine Summable.of_norm_bounded h1_sum fun k => ?_
      unfold fJacTerm'
      rw [𝒸               , abs_mul, abs_of_nonneg (show 0 ≤ fJacTerm k u from (𝒞            _).le)]
      have hn1 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [𝒲               (α := ℝ) k]
      have he4 : 𝒜        (4 * u) ≤ 𝒜        (4 * b) := 𝒩.mpr               (by linarith [hu.2])
      have habs : |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)| ≤
          M₂ * ((k : ℝ) + 1) ^ 2 := by
        have htri : |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)| ≤
            1 + 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) := by
          calc |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)|
              ≤ |1| + |4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)| := abs_sub _ _
            _ = 1 + 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) := by
                rw [abs_one, abs_of_nonneg (by positivity)]
        refine htri.trans ?_
        dsimp only [M₂]
        have : 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) ≤
            4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * b) :=
          mul_le_mul_of_nonneg_left he4 (by positivity)
        nlinarith
      calc |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)| * fJacTerm k u
          ≤ (M₂ * ((k : ℝ) + 1) ^ 2) * (M₁ * 𝒜        (-c * ((k : ℝ) + 1) ^ 2)) :=
            mul_le_mul habs (hbound_exp k u hu) (𝒞            _).le (by positivity)
        _ = M₂ * M₁ * (((k : ℝ) + 1) ^ 2 * 𝒜        (-c * ((k : ℝ) + 1) ^ 2)) := by ring
    refine hasDerivAt_tsum_of_isPreconnected h2_sum isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => hasDerivAt_fJacTerm' k y) ?_ hu hsum' hu
    intro k y hy
    unfold fJacTerm''
    rw [𝒸               , abs_mul, abs_of_nonneg (show 0 ≤ fJacTerm k y from (𝒞            _).le)]
    have hn1 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [𝒲               (α := ℝ) k]
    have hn2 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := by nlinarith
    have he4 : 𝒜        (4 * y) ≤ 𝒜        (4 * b) := 𝒩.mpr               (by linarith [hy.2])
    have he8 : 𝒜        (8 * y) ≤ 𝒜        (8 * b) := 𝒩.mpr               (by linarith [hy.2])
    have habs : |1 - 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) +
        16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y)| ≤ M₃ * ((k : ℝ) + 1) ^ 4 := by
      have htri : |1 - 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) +
          16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y)| ≤
          1 + 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) +
          16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y) := by
        calc |1 - 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) +
              16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y)|
            ≤ |1 - 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y)| +
              |16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y)| := abs_add_le _ _
          _ ≤ (|1| + |24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y)|) +
              |16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y)| := by
              gcongr; exact abs_sub _ _
          _ = 1 + 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) +
              16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y) := by
              rw [abs_one, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      refine htri.trans ?_
      dsimp only [M₃]
      have h4 : 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) ≤
          24 * Real.pi * ((k : ℝ) + 1) ^ 4 * 𝒜        (4 * b) := by
        calc 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y)
            ≤ 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * b) :=
              mul_le_mul_of_nonneg_left he4 (by positivity)
          _ ≤ 24 * Real.pi * ((k : ℝ) + 1) ^ 4 * 𝒜        (4 * b) := by
              have : 0 ≤ 24 * Real.pi * 𝒜        (4 * b) := by positivity
              nlinarith
      have h8 : 16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y) ≤
          16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * b) :=
        mul_le_mul_of_nonneg_left he8 (by positivity)
      nlinarith
    calc |1 - 24 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * y) +
          16 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 4 * 𝒜        (8 * y)| * fJacTerm k y
        ≤ (M₃ * ((k : ℝ) + 1) ^ 4) * (M₁ * 𝒜        (-c * ((k : ℝ) + 1) ^ 2)) :=
          mul_le_mul habs (hbound_exp k y hy) (𝒞            _).le (by positivity)
      _ = M₃ * M₁ * (((k : ℝ) + 1) ^ 4 * 𝒜        (-c * ((k : ℝ) + 1) ^ 2)) := by ring
  exact ⟨hd1, hd2⟩

lemma hasDerivAt_fJac (u : ℝ) : HasDerivAt fJac (fJac' u) u :=
  (hasDerivAt_fJac_and_fJac' (u - 1) (u + 1) (by linarith)).1 u ⟨by linarith, by linarith⟩

lemma hasDerivAt_fJac' (u : ℝ) : HasDerivAt fJac' (fJac'' u) u :=
  (hasDerivAt_fJac_and_fJac' (u - 1) (u + 1) (by linarith)).2 u ⟨by linarith, by linarith⟩

lemma fJac''_sub_fJac {u : ℝ} (hu : 0 ≤ u) : fJac'' u - fJac u = 8 * phi u := by
  have hs1 : Summable (fun k => fJacTerm k u) := summable_fJacTerm u
  have hs_phi : Summable (fun k => 8 * phiTerm k u) := (summable_phiTerm hu).mul_left 8
  have hs2 : Summable (fun k => fJacTerm'' k u) := by
    have heq : (fun k => fJacTerm'' k u) = fun k => fJacTerm k u + 8 * phiTerm k u := by
      ext k; linarith [fJacTerm''_sub_fJacTerm k u]
    rw [heq]; exact hs1.add hs_phi
  unfold fJac'' fJac
  rw [← hs2.tsum_sub hs1]
  simp_rw [fJacTerm''_sub_fJacTerm, tsum_mul_left]
  rfl

lemma evenKernel_zero_eq_one_add_two_psi {x : ℝ} (hx : 0 < x) :
    HurwitzZeta.evenKernel 0 x = 1 + 2 * psi x := by
  have hs := HurwitzZeta.hasSum_int_evenKernel (0 : ℝ) hx
  rw [QuotientAddGroup.mk_zero] at hs
  rw [← hs.tsum_eq]
  have heven : 𝕯             (fun n : ℤ => 𝒜        (-Real.pi * ((n : ℝ) + 0) ^ 2 * x)) := by
    intro n; push_cast; ring_nf
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs.summable]
  simp only [Int.cast_zero, add_zero, zero_pow two_ne_zero, mul_zero, zero_mul, 𝓅            ]
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  congr 2
  unfold psi
  have hbi : 𝕰                  (fun k : ℕ => (⟨k + 1, Nat.succ_pos k⟩ : ℕ+)) :=
    ⟨fun a b h => by have := Subtype.ext_iff.mp h; dsimp at this; omega,
     fun ⟨m, hm⟩ => ⟨m - 1, Subtype.ext (by dsimp; omega)⟩⟩
  have heq_sum := Equiv.tsum_eq (Equiv.ofBijective _ hbi)
    (fun n : ℕ+ => 𝒜        (-Real.pi * ((n : ℝ)) ^ 2 * x))
  refine heq_sum.symm.trans ?_
  congr 1; ext k
  change 𝒜        (-Real.pi * (((k + 1 : ℕ) : ℝ)) ^ 2 * x) =
    𝒜        (-Real.pi * ((k : ℝ) + 1) ^ 2 * x)
  push_cast; rfl

lemma fJac'_zero : fJac' 0 = -1 / 2 := by
  let g : ℝ → ℝ := fun u => 𝒜        u * HurwitzZeta.evenKernel 0 (𝒜        (4 * u))
  have hg_eq : ∀ u : ℝ, g u = 𝒜        u + 2 * fJac u := by
    intro u
    dsimp only [g]
    rw [evenKernel_zero_eq_one_add_two_psi (𝒞            (4 * u)), fJac_eq_exp_mul_psi]
    ring
  have hg_even : ∀ u : ℝ, g (-u) = g u := by
    intro u
    dsimp only [g]
    rw [HurwitzZeta.evenKernel_functional_equation 0 (𝒜        (4 * (-u))),
      ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
    have hinv : 1 / 𝒜        (4 * -u) = 𝒜        (4 * u) := by
      rw [one_div, ← 𝓔           ]; congr 1; ring
    have hrpow : 1 / (𝒜        (4 * -u)) ^ (1 / 2 : ℝ) = 𝒜        (2 * u) := by
      rw [← 𝔞           , one_div, ← 𝓔           ]; congr 1; ring
    rw [hinv, hrpow, ← mul_assoc, ← 𝒬           ]
    congr 2; ring
  have hdg : HasDerivAt g (1 + 2 * fJac' 0) 0 := by
    have heq : g = fun u => 𝒜        u + 2 * fJac u := funext hg_eq
    rw [heq]
    have h1 : HasDerivAt 𝒜        1 0 := by simpa using ě                   0
    have h2 : HasDerivAt (fun u => 2 * fJac u) (2 * fJac' 0) 0 := (hasDerivAt_fJac 0).const_mul 2
    exact h1.add h2
  have hdg_neg : HasDerivAt (fun u => g (-u)) (-(1 + 2 * fJac' 0)) 0 := by
    have hdg0 : HasDerivAt g (1 + 2 * fJac' 0) (-0) := by simpa using hdg
    exact (hdg0.comp (0 : ℝ) (hasDerivAt_neg 0)).congr_deriv (by ring)
  have hdg_neg_eq : (fun u => g (-u)) = g := funext hg_even
  rw [hdg_neg_eq] at hdg_neg
  have heq_d := hdg.unique hdg_neg
  linarith

lemma fJac_and_fJac'_decay :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u →
      |fJac u| ≤ C * 𝒜        (-2 * u ^ 3) ∧ |fJac' u| ≤ C * 𝒜        (-2 * u ^ 3) := by
  set C₀ := ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2)
  have hsC : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2)) :=
    summable_pow_mul_exp_neg_sq 2 (by positivity)
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (by positivity) (hsC.le_tsum 0 (fun k _ => by positivity))
  set B : ℝ := 100
  refine ⟨(1 + 4 * Real.pi) * C₀ * 𝒜        B, by positivity, fun u hu => ?_⟩
  have he4 : (4 * u) ^ 3 / 6 ≤ 𝒜        (4 * u) := by
    have h := 𝓩                         (show 0 ≤ 4 * u by linarith) 4
    simp only [𝓲                    , 𝔚                    , 𝔳                 , 𝔲                 ] at h
    norm_num at h
    have h1 : 0 ≤ 4 * u := by linarith
    have h2 : 0 ≤ (4 * u) ^ 2 / 2 := by positivity
    linarith
  have hpi : 3 < Real.pi := 𝓚               
  have hexp_u : 5 * u - (Real.pi / 2) * 𝒜        (4 * u) ≤ B - 2 * u ^ 3 := by
    have h1 : 16 * u ^ 3 ≤ (Real.pi / 2) * 𝒜        (4 * u) := by
      have h16 : (4 * u) ^ 3 / 6 = 32 / 3 * u ^ 3 := by ring
      rw [h16] at he4
      have hu3 : 0 ≤ u ^ 3 := by positivity
      nlinarith [𝒞            (4 * u)]
    have h2 : 5 * u ≤ 14 * u ^ 3 + B := by
      dsimp only [B]
      by_cases hle : u ≤ 1 <;> nlinarith [sq_nonneg u]
    linarith
  have hterm_le : ∀ k : ℕ, fJacTerm k u ≤
      𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) * 𝒜        (u - (Real.pi / 2) * 𝒜        (4 * u)) := by
    intro k
    unfold fJacTerm
    rw [← 𝒬           ]
    apply 𝒩.mpr              
    have hn2 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [𝒲               (α := ℝ) k]
    have he4_1 : 1 ≤ 𝒜        (4 * u) := 𝒿               (by linarith)
    have h1 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) := by nlinarith
    have h2 : 𝒜        (4 * u) ≤ ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) := by nlinarith
    nlinarith
  constructor
  · unfold fJac
    rw [abs_of_nonneg (tsum_nonneg fun k => (show 0 ≤ fJacTerm k u from (𝒞            _).le))]
    calc ∑' k : ℕ, fJacTerm k u
        ≤ ∑' k : ℕ, (((k : ℝ) + 1) ^ 2 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2)) *
            𝒜        (u - (Real.pi / 2) * 𝒜        (4 * u)) := by
          refine (summable_fJacTerm u).tsum_le_tsum (fun k => ?_) (hsC.mul_right _)
          have hn2 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [𝒲               (α := ℝ) k]
          refine (hterm_le k).trans ?_
          have : 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) ≤
              ((k : ℝ) + 1) ^ 2 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) := by
            nlinarith [𝒞            (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2)]
          exact mul_le_mul_of_nonneg_right this (𝒞            _).le
      _ = C₀ * 𝒜        (u - (Real.pi / 2) * 𝒜        (4 * u)) := tsum_mul_right
      _ ≤ (1 + 4 * Real.pi) * C₀ * 𝒜        (B - 2 * u ^ 3) := by
          have hC1 : C₀ ≤ (1 + 4 * Real.pi) * C₀ := by nlinarith
          have he : 𝒜        (u - (Real.pi / 2) * 𝒜        (4 * u)) ≤ 𝒜        (B - 2 * u ^ 3) :=
            𝒩.mpr               (by linarith)
          exact mul_le_mul hC1 he (𝒞            _).le (by positivity)
      _ = (1 + 4 * Real.pi) * C₀ * 𝒜        B * 𝒜        (-2 * u ^ 3) := by
          rw [show B - 2 * u ^ 3 = B + -2 * u ^ 3 by ring, 𝒬           ]; ring
  · have hnorm_term : ∀ k : ℕ, ‖fJacTerm' k u‖ ≤
        ((k : ℝ) + 1) ^ 2 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) *
          ((1 + 4 * Real.pi) * 𝒜        (5 * u - (Real.pi / 2) * 𝒜        (4 * u))) := by
      intro k
      unfold fJacTerm'
      rw [𝒸               , abs_mul, abs_of_nonneg (show 0 ≤ fJacTerm k u from (𝒞            _).le)]
      have hn2 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [𝒲               (α := ℝ) k]
      have he4_1 : 1 ≤ 𝒜        (4 * u) := 𝒿               (by linarith)
      have habs : |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)| ≤
          (1 + 4 * Real.pi) * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) := by
        calc |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)|
            ≤ |1| + |4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)| := abs_sub _ _
          _ = 1 + 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) := by
              rw [abs_one, abs_of_nonneg (by positivity)]
          _ ≤ (1 + 4 * Real.pi) * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u) := by nlinarith
      calc |1 - 4 * Real.pi * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)| * fJacTerm k u
          ≤ ((1 + 4 * Real.pi) * ((k : ℝ) + 1) ^ 2 * 𝒜        (4 * u)) *
            (𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) * 𝒜        (u - (Real.pi / 2) * 𝒜        (4 * u))) :=
            mul_le_mul habs (hterm_le k) (𝒞            _).le (by positivity)
        _ = ((k : ℝ) + 1) ^ 2 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) *
            ((1 + 4 * Real.pi) * (𝒜        (4 * u) * 𝒜        (u - (Real.pi / 2) * 𝒜        (4 * u)))) := by
            ring
        _ = ((k : ℝ) + 1) ^ 2 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) *
            ((1 + 4 * Real.pi) * 𝒜        (5 * u - (Real.pi / 2) * 𝒜        (4 * u))) := by
            rw [← 𝒬           ]; congr 3; ring
    have hsum_f' : Summable (fun k : ℕ => ‖fJacTerm' k u‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term (hsC.mul_right _)
    have hnorm := norm_tsum_le_tsum_norm hsum_f'
    rw [𝒸               ] at hnorm
    refine hnorm.trans ?_
    calc ∑' k : ℕ, ‖fJacTerm' k u‖
        ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * 𝒜        (-(Real.pi / 2) * ((k : ℝ) + 1) ^ 2) *
            ((1 + 4 * Real.pi) * 𝒜        (5 * u - (Real.pi / 2) * 𝒜        (4 * u))) :=
          hsum_f'.tsum_le_tsum hnorm_term (hsC.mul_right _)
      _ = C₀ * ((1 + 4 * Real.pi) * 𝒜        (5 * u - (Real.pi / 2) * 𝒜        (4 * u))) := tsum_mul_right
      _ ≤ (1 + 4 * Real.pi) * C₀ * 𝒜        (B - 2 * u ^ 3) := by
          have := 𝒩.mpr               hexp_u
          have hpos : 0 ≤ (1 + 4 * Real.pi) * C₀ := by positivity
          calc C₀ * ((1 + 4 * Real.pi) * 𝒜        (5 * u - (Real.pi / 2) * 𝒜        (4 * u)))
              = (1 + 4 * Real.pi) * C₀ * 𝒜        (5 * u - (Real.pi / 2) * 𝒜        (4 * u)) := by ring
            _ ≤ (1 + 4 * Real.pi) * C₀ * 𝒜        (B - 2 * u ^ 3) := mul_le_mul_of_nonneg_left this hpos
      _ = (1 + 4 * Real.pi) * C₀ * 𝒜        B * 𝒜        (-2 * u ^ 3) := by
          rw [show B - 2 * u ^ 3 = B + -2 * u ^ 3 by ring, 𝒬           ]; ring

lemma integrableOn_fJac_cos (z : ℂ) :
    IntegrableOn (fun u : ℝ => (fJac u : ℂ) * 𝒢           (z * (u : ℂ))) (Ioi 0) volume := by
  obtain ⟨C, hC_pos, hC⟩ := fJac_and_fJac'_decay
  have hint := (integrableOn_exp_neg_cube_mul_exp ‖z‖).const_mul C
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (fJac u : ℂ) * 𝒢           (z * (u : ℂ)))
      (volume.restrict (Ioi 0)) := by
    have hcont : Continuous fJac := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_fJac u).continuousAt
    exact ((𝒷.comp                         hcont).mul (by fun_prop)).aestronglyMeasurable
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, 𝒴                , 𝒸               ]
  calc |fJac u| * ‖𝒢           (z * (u : ℂ))‖
      ≤ (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (‖z‖ * u) :=
        mul_le_mul (hC u hu.le).1 (norm_cos_mul_real_le z hu.le) (norm_nonneg _) (by positivity)
    _ = C * 𝒜        (-2 * u ^ 3 + ‖z‖ * u) := by rw [mul_assoc, ← 𝒬           ]

lemma eight_mul_H_zero_add (z : ℂ) :
    8 * H 0 z + (1 + z ^ 2) * ∫ u in Ioi (0 : ℝ), (fJac u : ℂ) * 𝒢           (z * (u : ℂ)) = 1 / 2 := by
  let W : ℝ → ℂ := fun u =>
    (fJac' u : ℂ) * 𝒢           (z * (u : ℂ)) + z * (fJac u : ℂ) * 𝓀           (z * (u : ℂ))
  let G : ℝ → ℂ := fun u =>
    8 * (phi u : ℂ) * 𝒢           (z * (u : ℂ)) + (1 + z ^ 2) * (fJac u : ℂ) * 𝒢           (z * (u : ℂ))
  have hW_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt W (G u) u := by
    intro u hu
    have hf1 : HasDerivAt (fun v : ℝ => (fJac v : ℂ)) (fJac' u : ℂ) u :=
      (hasDerivAt_fJac u).ofReal_comp
    have hf2 : HasDerivAt (fun v : ℝ => (fJac' v : ℂ)) (fJac'' u : ℂ) u :=
      (hasDerivAt_fJac' u).ofReal_comp
    have harg : HasDerivAt (fun v : ℝ => z * (v : ℂ)) z u := by
      have := (𝕵.hasDerivAt                 (x := u)).const_mul z
      simpa using this
    have hcos : HasDerivAt (fun v : ℝ => 𝒢           (z * (v : ℂ))) (-𝓀           (z * (u : ℂ)) * z) u := by
      simpa only [𝓂                , smul_eq_mul, mul_comm] using
        HasDerivAt.scomp u (𝔑                      (z * (u : ℂ))) harg
    have hsin : HasDerivAt (fun v : ℝ => 𝓀           (z * (v : ℂ))) (𝒢           (z * (u : ℂ)) * z) u := by
      simpa only [𝓂                , smul_eq_mul, mul_comm] using
        HasDerivAt.scomp u (𝕹                      (z * (u : ℂ))) harg
    have h1 := hf2.mul hcos
    have h2 := (hf1.const_mul z).mul hsin
    have hadd := h1.add h2
    have hode : (fJac'' u : ℂ) = (fJac u : ℂ) + 8 * (phi u : ℂ) := by
      have := fJac''_sub_fJac hu
      exact_mod_cast (show fJac'' u = fJac u + 8 * phi u by linarith)
    refine hadd.congr_deriv ?_
    dsimp only [G]
    rw [hode]
    ring
  have hG_int : IntegrableOn G (Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => 8 * ((phi u : ℂ) * 𝒢           (z * (u : ℂ)))) (Ioi 0) volume := by
      have h := integrableOn_H_integrand 0 z
      simp only [zero_mul, 𝓅            , one_mul] at h
      exact h.const_mul 8
    have h2 : IntegrableOn (fun u : ℝ => (1 + z ^ 2) * ((fJac u : ℂ) * 𝒢           (z * (u : ℂ)))) (Ioi 0) volume :=
      (integrableOn_fJac_cos z).const_mul (1 + z ^ 2)
    have hG_eq : G = fun u => 8 * ((phi u : ℂ) * 𝒢           (z * (u : ℂ))) +
        (1 + z ^ 2) * ((fJac u : ℂ) * 𝒢           (z * (u : ℂ))) := by
      ext u; dsimp only [G]; ring
    rw [hG_eq]
    exact h1.add h2
  have hftc : ∀ R : ℝ, 0 ≤ R → ∫ u in (0 : ℝ)..R, G u = W R - W 0 := by
    intro R hR
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) ?_
    · rw [Set.uIcc_of_le hR] at hu
      exact hW_deriv u hu.1
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact hG_int.mono_set Ioc_subset_Ioi_self
  have hW_zero : W 0 = -1 / 2 := by
    dsimp only [W]
    rw [fJac'_zero]
    simp
  have hW_tendsto : Tendsto W atTop (𝓝 0) := by
    obtain ⟨C, hC_pos, hC⟩ := fJac_and_fJac'_decay
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun u : ℝ => (1 + ‖z‖) * C * 𝒜        (-2 * u ^ 3 + ‖z‖ * u)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun u : ℝ => -2 * u ^ 3 + ‖z‖ * u) atTop atBot := by
        have hneg : Tendsto (fun u : ℝ => 2 * u ^ 3 - ‖z‖ * u) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b
          refine ⟨max 1 (‖z‖ + |b|), fun u hu => ?_⟩
          have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
          have hub : ‖z‖ + |b| ≤ u := (le_max_right _ _).trans hu
          have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith
          have : ‖z‖ * u ≤ u ^ 2 := by nlinarith [abs_nonneg b]
          nlinarith [le_abs_self b]
        have := Filter.tendsto_neg_atTop_atBot.comp hneg
        refine this.congr fun u => by simp [𝓂                ]; ring
      simpa using ((Ć.comp                      hlin).const_mul ((1 + ‖z‖) * C))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [𝒸               , abs_of_nonneg (norm_nonneg _)]
    dsimp only [W]
    calc ‖(fJac' u : ℂ) * 𝒢           (z * (u : ℂ)) + z * (fJac u : ℂ) * 𝓀           (z * (u : ℂ))‖
        ≤ ‖(fJac' u : ℂ) * 𝒢           (z * (u : ℂ))‖ + ‖z * (fJac u : ℂ) * 𝓀           (z * (u : ℂ))‖ :=
          norm_add_le _ _
      _ = |fJac' u| * ‖𝒢           (z * (u : ℂ))‖ + ‖z‖ * |fJac u| * ‖𝓀           (z * (u : ℂ))‖ := by
          simp [norm_mul, 𝒴                , 𝒸               ]
      _ ≤ (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (‖z‖ * u) +
          ‖z‖ * (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (‖z‖ * u) := by
          gcongr
          · exact (hC u hu).2
          · exact norm_cos_mul_real_le z hu
          · exact (hC u hu).1
          · exact norm_sin_mul_real_le z hu
      _ = (1 + ‖z‖) * C * 𝒜        (-2 * u ^ 3 + ‖z‖ * u) := by
          rw [𝒬           ]; ring
  have hlim1 : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, G u) atTop (𝓝 (∫ u in Ioi (0 : ℝ), G u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hG_int tendsto_id
  have hlim2 : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, G u) atTop (𝓝 (1 / 2 : ℂ)) := by
    have hsub : Tendsto (fun R : ℝ => W R - W 0) atTop (𝓝 (0 - (-1 / 2 : ℂ))) := by
      rw [← hW_zero]; exact hW_tendsto.sub tendsto_const_nhds
    have hsub' : Tendsto (fun R : ℝ => W R - W 0) atTop (𝓝 (1 / 2 : ℂ)) := by
      convert hsub using 2; ring
    exact hsub'.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact (hftc R hR).symm)
  have hI_eq : ∫ u in Ioi (0 : ℝ), G u = 1 / 2 := tendsto_nhds_unique hlim1 hlim2
  have hsplit : ∫ u in Ioi (0 : ℝ), G u =
      8 * H 0 z + (1 + z ^ 2) * ∫ u in Ioi (0 : ℝ), (fJac u : ℂ) * 𝒢           (z * (u : ℂ)) := by
    have h1 : IntegrableOn (fun u : ℝ => 8 * ((phi u : ℂ) * 𝒢           (z * (u : ℂ)))) (Ioi 0) volume := by
      have h := integrableOn_H_integrand 0 z
      simp only [zero_mul, 𝓅            , one_mul] at h
      exact h.const_mul 8
    have h2 : IntegrableOn (fun u : ℝ => (1 + z ^ 2) * ((fJac u : ℂ) * 𝒢           (z * (u : ℂ)))) (Ioi 0) volume :=
      (integrableOn_fJac_cos z).const_mul (1 + z ^ 2)
    have hG_eq : G = fun u => 8 * ((phi u : ℂ) * 𝒢           (z * (u : ℂ))) +
        (1 + z ^ 2) * ((fJac u : ℂ) * 𝒢           (z * (u : ℂ))) := by
      ext u; dsimp only [G]; ring
    rw [hG_eq, integral_add h1 h2, integral_const_mul, integral_const_mul]
    congr 2
    unfold H
    congr 1; ext u
    simp
  rw [← hsplit, hI_eq]

lemma completedRiemannZeta₀_eq_eight_integral (z : ℂ) :
    completedRiemannZeta₀ (1 / 2 + I * z / 2) =
      8 * ∫ u in Ioi (0 : ℝ), (fJac u : ℂ) * 𝒢           (z * (u : ℂ)) := by
  set s : ℂ := 1 / 2 + I * z / 2
  rw [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀, WeakFEPair.Λ₀, mellin]
  let φ : ℝ → ℝ := fun u => 𝒜        (4 * u)
  have hφ_deriv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt φ (4 * 𝒜        (4 * u)) univ u := by
    intro u _
    have h1 := ((hasDerivAt_id u).const_mul 4).exp
    have h2 : HasDerivAt φ (4 * 𝒜        (4 * u)) u := h1.congr_deriv (by simp only [id_eq]; ring)
    exact h2.hasDerivWithinAt
  have hφ_inj : InjOn φ univ := fun u₁ _ u₂ _ h => by
    dsimp only [φ] at h
    have := ĝ                  h
    linarith
  have hφ_img : φ '' univ = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_Ioi, φ]
    constructor
    · rintro ⟨u, rfl⟩; exact 𝒞            _
    · intro hx; exact ⟨𝒱        x / 4, by rw [mul_div_cancel₀ _ (by norm_num), 𝕄            hx]⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hφ_deriv hφ_inj
    (fun x : ℝ => (x : ℂ) ^ (s / 2 - 1) • (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x)
  rw [hφ_img] at hcov
  let F : ℝ → ℂ := fun u =>
    |4 * 𝒜        (4 * u)| • ((𝒜        (4 * u) : ℂ) ^ (s / 2 - 1) •
      (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (𝒜        (4 * u)))
  have hF_pos : ∀ u : ℝ, 0 < u → F u = 8 * (fJac u : ℂ) * 𝒥           (I * z * (u : ℂ)) := by
    intro u hu
    dsimp only [F]
    rw [abs_of_pos (by positivity : 0 < 4 * 𝒜        (4 * u)), real_smul, smul_eq_mul]
    have he1 : 1 < 𝒜        (4 * u) := đ.mpr                   (by linarith)
    have hfmod : (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (𝒜        (4 * u)) =
        ((2 * psi (𝒜        (4 * u)) : ℝ) : ℂ) := by
      simp only [WeakFEPair.f_modif, Pi.add_apply, 𝔮                    (mem_Ioi.mpr he1),
        𝔟                       (fun h : 𝒜        (4 * u) ∈ Ioo 0 1 => not_lt_of_gt he1 h.2),
        add_zero, HurwitzZeta.hurwitzEvenFEPair, 𝔙                  , ite_true]
      rw [evenKernel_zero_eq_one_add_two_psi (𝒞            (4 * u))]
      push_cast; ring
    rw [hfmod]
    have hcpow : ((𝒜        (4 * u) : ℝ) : ℂ) ^ (s / 2 - 1) =
        𝒥           ((4 * (u : ℂ)) * (s / 2 - 1)) := by
      rw [𝓠                           (Complex.ofReal_ne_zero.mpr (𝒞            _).ne'),
        ← 𝔦                  (𝒞            _).le, 𝔜           ]
      push_cast; rfl
    rw [hcpow, fJac_eq_exp_mul_psi]
    push_cast
    have hexp_comb : 𝒥           (4 * (u : ℂ)) * 𝒥           (4 * (u : ℂ) * (s / 2 - 1)) =
        𝒥           (u : ℂ) * 𝒥           (I * z * (u : ℂ)) := by
      rw [← 𝓏              , ← 𝓏              ]
      congr 1
      dsimp only [s]; ring
    calc 4 * 𝒥           (4 * (u : ℂ)) * (𝒥           (4 * (u : ℂ) * (s / 2 - 1)) * (2 * (psi (𝒜        (4 * u)) : ℂ)))
        = 8 * (𝒥           (4 * (u : ℂ)) * 𝒥           (4 * (u : ℂ) * (s / 2 - 1))) * (psi (𝒜        (4 * u)) : ℂ) := by
          ring
      _ = 8 * (𝒥           (u : ℂ) * 𝒥           (I * z * (u : ℂ))) * (psi (𝒜        (4 * u)) : ℂ) := by
          rw [hexp_comb]
      _ = 8 * (𝒥           (u : ℂ) * (psi (𝒜        (4 * u)) : ℂ)) * 𝒥           (I * z * (u : ℂ)) := by
          ring
  have hF_neg : ∀ u : ℝ, 0 < u → F (-u) = 8 * (fJac u : ℂ) * 𝒥           (-(I * z * (u : ℂ))) := by
    intro u hu
    dsimp only [F]
    rw [abs_of_pos (by positivity : 0 < 4 * 𝒜        (4 * -u)), real_smul, smul_eq_mul]
    have he1 : 𝒜        (4 * -u) < 1 := 𝓸.mpr                   (by linarith)
    have hfmod : (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (𝒜        (4 * -u)) =
        ((𝒜        (2 * u) * (2 * psi (𝒜        (4 * u))) : ℝ) : ℂ) := by
      simp only [WeakFEPair.f_modif, Pi.add_apply,
        𝔟                       (fun h : 𝒜        (4 * -u) ∈ Ioi 1 => not_lt_of_gt he1 h),
        𝔮                    (mem_Ioo.mpr ⟨𝒞            _, he1⟩),
        zero_add, HurwitzZeta.hurwitzEvenFEPair, 𝔙                  , one_mul, smul_eq_mul, mul_one]
      rw [HurwitzZeta.evenKernel_functional_equation 0 (𝒜        (4 * -u)),
        ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
      have hinv : 1 / 𝒜        (4 * -u) = 𝒜        (4 * u) := by
        rw [one_div, ← 𝓔           ]; congr 1; ring
      have hrpow1 : 1 / (𝒜        (4 * -u)) ^ (1 / 2 : ℝ) = 𝒜        (2 * u) := by
        rw [← 𝔞           , one_div, ← 𝓔           ]; congr 1; ring
      have hrpow2 : (𝒜        (4 * -u)) ^ (-(1 / 2 : ℝ)) = 𝒜        (2 * u) := by
        rw [← 𝔞           ]; congr 1; ring
      rw [hinv, hrpow1, hrpow2, evenKernel_zero_eq_one_add_two_psi (𝒞            (4 * u))]
      push_cast; ring
    rw [hfmod]
    have hcpow : ((𝒜        (4 * -u) : ℝ) : ℂ) ^ (s / 2 - 1) =
        𝒥           ((4 * (-u : ℂ)) * (s / 2 - 1)) := by
      rw [𝓠                           (Complex.ofReal_ne_zero.mpr (𝒞            _).ne'),
        ← 𝔦                  (𝒞            _).le, 𝔜           ]
      push_cast; rfl
    rw [hcpow, fJac_eq_exp_mul_psi]
    push_cast
    have hexp_comb : 𝒥           (4 * -(u : ℂ)) * 𝒥           (4 * -(u : ℂ) * (s / 2 - 1)) *
        𝒥           (2 * (u : ℂ)) = 𝒥           (u : ℂ) * 𝒥           (-(I * z * (u : ℂ))) := by
      rw [← 𝓏              , ← 𝓏              , ← 𝓏              ]
      congr 1
      dsimp only [s]; ring
    calc 4 * 𝒥           (4 * -(u : ℂ)) *
          (𝒥           (4 * -(u : ℂ) * (s / 2 - 1)) * (𝒥           (2 * (u : ℂ)) * (2 * (psi (𝒜        (4 * u)) : ℂ))))
        = 8 * (𝒥           (4 * -(u : ℂ)) * 𝒥           (4 * -(u : ℂ) * (s / 2 - 1)) * 𝒥           (2 * (u : ℂ))) *
            (psi (𝒜        (4 * u)) : ℂ) := by ring
      _ = 8 * (𝒥           (u : ℂ) * 𝒥           (-(I * z * (u : ℂ)))) * (psi (𝒜        (4 * u)) : ℂ) := by
          rw [hexp_comb]
      _ = 8 * (𝒥           (u : ℂ) * (psi (𝒜        (4 * u)) : ℂ)) * 𝒥           (-(I * z * (u : ℂ))) := by
          ring
  have hint_exp : ∀ w : ℂ, IntegrableOn (fun u : ℝ => 8 * (fJac u : ℂ) * 𝒥           (w * (u : ℂ)))
      (Ioi 0) volume := by
    intro w
    obtain ⟨C, hC_pos, hC⟩ := fJac_and_fJac'_decay
    have hint := (integrableOn_exp_neg_cube_mul_exp ‖w‖).const_mul (8 * C)
    have hcont : Continuous fJac := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_fJac u).continuousAt
    have hmeas : AEStronglyMeasurable (fun u : ℝ => 8 * (fJac u : ℂ) * 𝒥           (w * (u : ℂ)))
        (volume.restrict (Ioi 0)) :=
      (((continuous_const.mul (𝒷.comp                         hcont)).mul (by fun_prop))).aestronglyMeasurable
    refine hint.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, norm_mul, 𝓣                 , 𝒴                , 𝒸               , 𝓆               ]
    have hre : (w * (u : ℂ)).re ≤ ‖w‖ * u := by
      calc (w * (u : ℂ)).re ≤ ‖w * (u : ℂ)‖ := 𝓐                  _
        _ = ‖w‖ * u := by rw [norm_mul, 𝒴                , 𝒰                   hu.le]
    calc 8 * |fJac u| * 𝒜        (w * (u : ℂ)).re
        ≤ 8 * (C * 𝒜        (-2 * u ^ 3)) * 𝒜        (‖w‖ * u) := by
          have h1 : 8 * |fJac u| ≤ 8 * (C * 𝒜        (-2 * u ^ 3)) := by linarith [(hC u hu.le).1]
          exact mul_le_mul h1 (𝒩.mpr               hre) (𝒞            _).le (by positivity)
      _ = 8 * C * 𝒜        (-2 * u ^ 3 + ‖w‖ * u) := by rw [𝒬           ]; ring
  have hF_int_pos : IntegrableOn F (Ioi 0) volume := by
    refine (hint_exp (I * z)).congr_fun (fun u hu => (hF_pos u hu).symm) measurableSet_Ioi
  have hF_int_neg : IntegrableOn F (Iio 0) volume := by
    have h1 : IntegrableOn (fun u => F (-u)) (Ioi 0) volume := by
      refine (hint_exp (-(I * z))).congr_fun (fun u hu => ?_) measurableSet_Ioi
      dsimp only
      rw [hF_neg u hu, neg_mul]
    have h2 : IntegrableOn (fun u => F (-(-u))) (Iio 0) volume := by
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [← hpre]
      exact h1.comp_neg
    simpa only [neg_neg] using h2
  have huniv_eq : (∫ u in (univ : Set ℝ), F u) = (∫ u in Ioi (0 : ℝ), F u) + (∫ u in Iio (0 : ℝ), F u) := by
    have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => lt_asymm (mem_Ioi.mp hx1) (mem_Iio.mp hx2)
    have hsplit : (∫ u in Ioi (0 : ℝ) ∪ Iio (0 : ℝ), F u) =
        (∫ u in Ioi (0 : ℝ), F u) + (∫ u in Iio (0 : ℝ), F u) :=
      setIntegral_union hdisj measurableSet_Iio hF_int_pos hF_int_neg
    rw [← hsplit]
    refine setIntegral_congr_set ?_
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {0} := by
      ext x; simp [ne_iff_lt_or_gt, or_comm]
    rw [ae_eq_set]
    constructor
    · have : univ \ (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = {0} := by
        rw [Set.sdiff_eq, univ_inter, hcompl]
      rw [this]; simp
    · simp
  have hneg_eq : (∫ u in Iio (0 : ℝ), F u) = ∫ u in Ioi (0 : ℝ), F (-u) := by
    have hder : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioi 0) u :=
      fun u _ => (hasDerivAt_neg u).hasDerivWithinAt
    have hinj : InjOn (fun x : ℝ => -x) (Ioi 0) := fun _ _ _ _ h => neg_injective h
    have himg : (fun x : ℝ => -x) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x; simp only [mem_image, mem_Ioi, mem_Iio]
      exact ⟨fun ⟨y, hy, hxy⟩ => by linarith, fun hx => ⟨-x, by linarith, by ring⟩⟩
    have hcov2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj F
    rw [himg] at hcov2
    simpa using hcov2
  have hI_pos : (∫ u in Ioi (0 : ℝ), F u) =
      ∫ u in Ioi (0 : ℝ), 8 * (fJac u : ℂ) * 𝒥           (I * z * (u : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi hF_pos
  have hI_neg : (∫ u in Ioi (0 : ℝ), F (-u)) =
      ∫ u in Ioi (0 : ℝ), 8 * (fJac u : ℂ) * 𝒥           (-(I * z * (u : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi hF_neg
  have hsum_int : (∫ u in (univ : Set ℝ), F u) =
      16 * ∫ u in Ioi (0 : ℝ), (fJac u : ℂ) * 𝒢           (z * (u : ℂ)) := by
    rw [huniv_eq, hneg_eq, hI_pos, hI_neg]
    have h2 : IntegrableOn (fun u : ℝ => 8 * (fJac u : ℂ) * 𝒥           (-(I * z * (u : ℂ))))
        (Ioi 0) volume := by
      convert hint_exp (-(I * z)) using 1; ext u; rw [neg_mul]
    rw [← integral_add (hint_exp (I * z)) h2, ← integral_const_mul]
    congr 1; ext u
    rw [𝒢          ]
    have h1 : z * (u : ℂ) * I = I * z * (u : ℂ) := by ring
    have h2' : -(z * (u : ℂ)) * I = -(I * z * (u : ℂ)) := by ring
    rw [h1, h2']
    ring
  rw [hcov]
  change (∫ u in (univ : Set ℝ), F u) / 2 = 8 * ∫ u in Ioi (0 : ℝ), (fJac u : ℂ) * 𝒢           (z * (u : ℂ))
  rw [hsum_int]
  ring

lemma sixteen_mul_H_zero (z : ℂ) :
    16 * H 0 z = 1 + (1 / 2 + I * z / 2) * (-1 / 2 + I * z / 2) *
      completedRiemannZeta₀ (1 / 2 + I * z / 2) := by
  have h1 := eight_mul_H_zero_add z
  have h2 := completedRiemannZeta₀_eq_eight_integral z
  have hquad : (1 / 2 + I * z / 2) * (-1 / 2 + I * z / 2) = -(1 + z ^ 2) / 4 := by
    have : I ^ 2 = -1 := 𝔶           
    linear_combination (z ^ 2 / 4) * this
  rw [hquad, h2]
  linear_combination 2 * h1

lemma sixteen_mul_H_zero_eq_completedRiemannZeta (z : ℂ)
    (hs0 : 1 / 2 + I * z / 2 ≠ 0) (hs1 : 1 / 2 + I * z / 2 ≠ 1) :
    16 * H 0 z = (1 / 2 + I * z / 2) * (1 / 2 + I * z / 2 - 1) *
      completedRiemannZeta (1 / 2 + I * z / 2) := by
  set s : ℂ := 1 / 2 + I * z / 2
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hsub : -1 / 2 + I * z / 2 = s - 1 := by dsimp only [s]; ring
  have h0 : 16 * H 0 z = 1 + s * (s - 1) * completedRiemannZeta₀ s := by
    have := sixteen_mul_H_zero z
    rw [hsub] at this
    exact this
  rw [h0, completedRiemannZeta_eq s]
  field_simp [hs0, h1s]
  ring

lemma H_zero_eq_zero_iff (z : ℂ) :
    H 0 z = 0 ↔
      let s := 1 / 2 + I * z / 2
      riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1 := by
  set s : ℂ := 1 / 2 + I * z / 2
  have h16 : (16 : ℂ) ≠ 0 := by norm_num
  have hne0 : s = 0 → H 0 z ≠ 0 := by
    intro hs0 hHz
    have h := sixteen_mul_H_zero z
    rw [hHz, mul_zero, show (1 / 2 + I * z / 2) = s from rfl, hs0, zero_mul, zero_mul, add_zero] at h
    norm_num at h
  have hne1 : s = 1 → H 0 z ≠ 0 := by
    intro hs1 hHz
    have h := sixteen_mul_H_zero z
    have hs1' : -1 / 2 + I * z / 2 = 0 := by
      have : s - 1 = -1 / 2 + I * z / 2 := by dsimp only [s]; ring
      rw [← this, hs1, sub_self]
    rw [hHz, mul_zero, hs1', mul_zero, zero_mul, add_zero] at h
    norm_num at h
  have htriv : ∀ n : ℕ, s = -2 * ((n : ℂ) + 1) → H 0 z ≠ 0 := by
    intro n hsn hHz
    have hs0 : s ≠ 0 := by
      rw [hsn]
      intro h0
      have hre := congr_arg 𝕀          h0
      simp at hre
      linarith [𝒲               (α := ℝ) n]
    have hs1 : s ≠ 1 := by
      rw [hsn]
      intro h1
      have hre := congr_arg 𝕀          h1
      simp at hre
      linarith [𝒲               (α := ℝ) n]
    have h := sixteen_mul_H_zero_eq_completedRiemannZeta z hs0 hs1
    rw [hHz, mul_zero] at h
    have hcz0 : completedRiemannZeta s = 0 := by
      rcases mul_eq_zero.mp h.symm with hfac | hcz
      · rcases mul_eq_zero.mp hfac with h0 | h1
        · exact absurd h0 hs0
        · exact absurd (sub_eq_zero.mp h1) hs1
      · exact hcz
    -- By functional equation completedRiemannZeta s = completedRiemannZeta (1 - s), and Re(1 - s) > 1
    rw [← completedRiemannZeta_one_sub s] at hcz0
    have hre1s : 1 ≤ (1 - s).re := by
      rw [hsn]; simp; linarith [𝒲               (α := ℝ) n]
    have h1s0 : 1 - s ≠ 0 := by
      intro h0; rw [h0, 𝔄              ] at hre1s; linarith
    have hzeta := riemannZeta_def_of_ne_zero h1s0
    rw [hcz0, zero_div] at hzeta
    exact riemannZeta_ne_zero_of_one_le_re hre1s hzeta
  constructor
  · intro hHz
    have hs0 : s ≠ 0 := fun h => hne0 h hHz
    have hs1 : s ≠ 1 := fun h => hne1 h hHz
    have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩; exact htriv n hn hHz
    have h := sixteen_mul_H_zero_eq_completedRiemannZeta z hs0 hs1
    rw [hHz, mul_zero] at h
    have hcz0 : completedRiemannZeta s = 0 := by
      rcases mul_eq_zero.mp h.symm with hfac | hcz
      · rcases mul_eq_zero.mp hfac with h0 | h1
        · exact absurd h0 hs0
        · exact absurd (sub_eq_zero.mp h1) hs1
      · exact hcz
    have hzeta : riemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0, hcz0, zero_div]
    exact ⟨hzeta, hnot_triv, hs1⟩
  · rintro ⟨hzeta, hnot_triv, hs1⟩
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hzeta; norm_num at hzeta
    have hgamma_ne : Gammaℝ s ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ (𝖈                     fun m hm => ?_)
      · rw [𝓠                           (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
        exact 𝕼                   _
      · rcases m with _ | m
        · simp at hm; exact hs0 hm
        · apply hnot_triv
          refine ⟨m, ?_⟩
          have : s = -2 * ((m : ℂ) + 1) := by
            push_cast at hm
            linear_combination 2 * hm
          exact this
    have hcz0 : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0] at hzeta
      exact (div_eq_zero_iff.mp hzeta).resolve_right hgamma_ne
    have h := sixteen_mul_H_zero_eq_completedRiemannZeta z hs0 hs1
    rw [hcz0, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h16

lemma rh_iff_realZeros_zero : RiemannHypothesis ↔ realZeros 0 := by
  constructor
  · intro hRH z hHz
    obtain ⟨hzeta, hnt, hs1⟩ := (H_zero_eq_zero_iff z).mp hHz
    have hre := hRH (1 / 2 + I * z / 2) hzeta hnt hs1
    simp at hre
    linarith
  · intro hRZ s hzeta hnt hs1
    set z : ℂ := -2 * I * (s - 1 / 2)
    have hs_eq : 1 / 2 + I * z / 2 = s := by
      dsimp only [z]
      have : I ^ 2 = -1 := 𝔶           
      linear_combination -(s - 1 / 2) * this
    have hHz : H 0 z = 0 := (H_zero_eq_zero_iff z).mpr (by rw [hs_eq]; exact ⟨hzeta, hnt, hs1⟩)
    have him : z.im = 0 := hRZ z hHz
    have hre : (1 / 2 + I * z / 2).re = 1 / 2 := by simp [him]
    rwa [hs_eq] at hre

lemma H_zero_zeros_strip (z : ℂ) (hHz : H 0 z = 0) : |z.im| ≤ 1 := by
  obtain ⟨hzeta, hnt, hs1⟩ := (H_zero_eq_zero_iff z).mp hHz
  set s : ℂ := 1 / 2 + I * z / 2
  have hs_lt1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hzeta
  have hs_gt0 : 0 < s.re := by
    -- By symmetry H 0 (-z) = H 0 z = 0, s' = 1 - s also satisfies Re s' < 1
    have hneg : H 0 (-z) = 0 := by rwa [H_even]
    obtain ⟨hzeta', _, _⟩ := (H_zero_eq_zero_iff (-z)).mp hneg
    have hre' : (1 / 2 + I * (-z) / 2).re < 1 := by
      by_contra hge
      push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hzeta'
    have hsum : s.re + (1 / 2 + I * (-z) / 2).re = 1 := by
      dsimp only [s]; simp; ring
    linarith
  have hs_re : s.re = 1 / 2 - z.im / 2 := by dsimp only [s]; simp; ring
  rw [abs_le]
  constructor <;> linarith

/-! ### Section 4: Genus-0 Hadamard factorization for even entire functions of order < 2 -/

/-- Unconditional telescoping product bound: `‖∏ (1 - a_i) - 1‖ ≤ exp(∑ ‖a_i‖) - 1`. -/
lemma norm_prod_one_sub_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, (1 - a i)) - 1‖ ≤ 𝒜        (∑ i ∈ s, ‖a i‖) - 1 := by
  classical
  induction s using 𝓜                   with
  | empty => simp
  | @insert x s hx ih =>
    rw [𝓻                  hx, 𝓽                 hx]
    set Q := ∏ i ∈ s, (1 - a i)
    set S := ∑ i ∈ s, ‖a i‖
    have hsplit : (1 - a x) * Q - 1 = (Q - 1) - a x * (1 + (Q - 1)) := by ring
    rw [hsplit]
    have h1 : ‖(Q - 1) - a x * (1 + (Q - 1))‖ ≤ ‖Q - 1‖ + ‖a x‖ * (1 + ‖Q - 1‖) := by
      calc ‖(Q - 1) - a x * (1 + (Q - 1))‖
          ≤ ‖Q - 1‖ + ‖a x * (1 + (Q - 1))‖ := norm_sub_le _ _
        _ = ‖Q - 1‖ + ‖a x‖ * ‖1 + (Q - 1)‖ := by rw [norm_mul]
        _ ≤ ‖Q - 1‖ + ‖a x‖ * (1 + ‖Q - 1‖) := by
            gcongr; simpa using norm_add_le (1 : ℂ) (Q - 1)
    have h2 : 1 + ‖Q - 1‖ ≤ 𝒜        S := by linarith
    have h3 : 1 + ‖a x‖ ≤ 𝒜        ‖a x‖ := by linarith [𝓹                   ‖a x‖]
    have h4 : (1 + ‖a x‖) * (1 + ‖Q - 1‖) ≤ 𝒜        (‖a x‖ + S) := by
      rw [𝒬           ]
      exact mul_le_mul h3 h2 (by positivity) (𝒞            _).le
    nlinarith

/-- Power version of the telescoping product bound. -/
lemma norm_prod_one_sub_pow_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) (m : ι → ℕ) :
    ‖(∏ i ∈ s, (1 - a i) ^ m i) - 1‖ ≤ 𝒜        (∑ i ∈ s, (m i : ℝ) * ‖a i‖) - 1 := by
  classical
  induction s using 𝓜                   with
  | empty => simp
  | @insert x s hx ih =>
    rw [𝓻                  hx, 𝓽                 hx]
    -- Apply single-factor power bound via Fin (m x)
    have hpow : ‖(1 - a x) ^ m x - 1‖ ≤ 𝒜        ((m x : ℝ) * ‖a x‖) - 1 := by
      have h := norm_prod_one_sub_sub_one_le (𝖊           : Finset (Fin (m x))) (fun _ => a x)
      simpa [𝖓                , 𝖎               , nsmul_eq_mul] using h
    set A := (1 - a x) ^ m x
    set Q := ∏ i ∈ s, (1 - a i) ^ m i
    set S := ∑ i ∈ s, (m i : ℝ) * ‖a i‖
    have hsplit : A * Q - 1 = (A - 1) + (Q - 1) + (A - 1) * (Q - 1) := by ring
    rw [hsplit]
    have htri : ‖(A - 1) + (Q - 1) + (A - 1) * (Q - 1)‖ ≤
        ‖A - 1‖ + ‖Q - 1‖ + ‖A - 1‖ * ‖Q - 1‖ := by
      calc ‖(A - 1) + (Q - 1) + (A - 1) * (Q - 1)‖
          ≤ ‖(A - 1) + (Q - 1)‖ + ‖(A - 1) * (Q - 1)‖ := norm_add_le _ _
        _ ≤ ‖A - 1‖ + ‖Q - 1‖ + ‖A - 1‖ * ‖Q - 1‖ := by
            rw [norm_mul]; linarith [norm_add_le (A - 1) (Q - 1)]
    have hprod : (1 + ‖A - 1‖) * (1 + ‖Q - 1‖) ≤ 𝒜        ((m x : ℝ) * ‖a x‖ + S) := by
      rw [𝒬           ]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (𝒞            _).le
    nlinarith

/-- Elementary inequality `Real.exp (-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    𝒜        (-2 * x) ≤ 1 - x := by
  have hmono : MonotoneOn (fun r : ℝ => (1 - r) * 𝒜        (2 * r)) (Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop) (by fun_prop)
    intro r hr
    rw [interior_Icc] at hr
    have hd : HasDerivAt (fun r : ℝ => (1 - r) * 𝒜        (2 * r))
        ((1 - 2 * r) * 𝒜        (2 * r)) r := by
      have h1 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun r : ℝ => 𝒜        (2 * r)) (𝒜        (2 * r) * 2) r :=
        (((hasDerivAt_id r).const_mul 2).exp).congr_deriv (by simp only [id_eq]; ring)
      exact (h1.mul h2).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_nonneg (by linarith [hr.2]) (𝒞            _).le
  have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [sub_zero, mul_zero, 𝓅            , mul_one] at hge
  have hpos : 0 < 𝒜        (2 * x) := 𝒞            _
  rw [show -2 * x = -(2 * x) by ring, 𝓔           ]
  calc (𝒜        (2 * x))⁻¹ = (𝒜        (2 * x))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (𝒜        (2 * x))⁻¹ * ((1 - x) * 𝒜        (2 * x)) :=
        mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hpos.le)
    _ = 1 - x := by field_simp [hpos.ne']

/-- Discrete pigeonhole for choosing a good radius `R ∈ [T, 2 * T]` separated from `‖u‖` for all `u ∈ S`. -/
lemma exists_good_radius (S : Finset ℂ) (T : ℝ) (hT : 0 < T) :
    ∃ R ∈ Icc T (2 * T), ∀ u ∈ S, T / (2 * ((S.card : ℝ) + 1)) ≤ |R - ‖u‖| := by
  classical
  set k := S.card
  set step : ℝ := T / ((k : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  let Rpt : ℕ → ℝ := fun j => T + (j : ℝ) * step
  -- Suppose every j ∈ range (k + 1) is bad: ∃ u ∈ S with |Rpt j - ‖u‖| < step / 2
  by_contra hnone
  push Not at hnone
  have hbad : ∀ j ∈ 𝒶            (k + 1), ∃ u ∈ S, |Rpt j - ‖u‖| < step / 2 := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (k : ℝ) + 1 := by
      have : j < k + 1 := 𝓈.mp                hj
      exact_mod_cast this.le
    have hR_mem : Rpt j ∈ Icc T (2 * T) := by
      refine ⟨by dsimp only [Rpt]; nlinarith [𝒲               (α := ℝ) j], ?_⟩
      dsimp only [Rpt, step]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have : (j : ℝ) * (T / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1) * (T / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hj_le (by positivity)
      rw [mul_div_cancel₀ _ hk1] at this
      linarith
    obtain ⟨u, huS, hlt⟩ := hnone (Rpt j) hR_mem
    refine ⟨u, huS, ?_⟩
    have hstep2 : T / (2 * ((S.card : ℝ) + 1)) = step / 2 := by dsimp only [step, k]; field_simp
    rwa [hstep2] at hlt
  choose f hfS hf_lt using hbad
  have hinj : Set.InjOn (fun j => if h : j ∈ 𝒶            (k + 1) then f j h else 0)
      (𝒶            (k + 1)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ ∈ 𝒶            (k + 1) := 𝔊.mp              hj₁
    have hj₂' : j₂ ∈ 𝒶            (k + 1) := 𝔊.mp              hj₂
    dsimp only at heq
    rw [dif_pos hj₁', dif_pos hj₂'] at heq
    have h1 := hf_lt j₁ hj₁'
    have h2 := hf_lt j₂ hj₂'
    rw [heq] at h1
    have hdiff : |Rpt j₁ - Rpt j₂| < step := by
      calc |Rpt j₁ - Rpt j₂| = |(Rpt j₁ - ‖f j₂ hj₂'‖) - (Rpt j₂ - ‖f j₂ hj₂'‖)| := by ring_nf
        _ ≤ |Rpt j₁ - ‖f j₂ hj₂'‖| + |Rpt j₂ - ‖f j₂ hj₂'‖| := abs_sub _ _
        _ < step / 2 + step / 2 := add_lt_add h1 h2
        _ = step := by ring
    have hmul : |((j₁ : ℝ) - (j₂ : ℝ))| * step < step := by
      have hsub : Rpt j₁ - Rpt j₂ = ((j₁ : ℝ) - (j₂ : ℝ)) * step := by dsimp only [Rpt]; ring
      rw [hsub, abs_mul, abs_of_pos hstep_pos] at hdiff
      exact hdiff
    have hlt1 : |((j₁ : ℝ) - (j₂ : ℝ))| < 1 := by nlinarith
    have hnat : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast h
        push_cast at hle
        rw [abs_of_neg (by linarith)] at hlt1
        linarith
      · have hle : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast h
        push_cast at hle
        rw [abs_of_pos (by linarith)] at hlt1
        linarith
    exact hnat
  have hmaps : 𝖜            (fun j => if h : j ∈ 𝒶            (k + 1) then f j h else 0)
      (𝒶            (k + 1)) ⊆ S := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := 𝖚.mp                hu
    simp only [dif_pos hj]
    exact hfS j hj
  have hcard := Ā                   hmaps
  rw [ā                          hinj, 𝖟                ] at hcard
  omega

/-- Every entire function with no zeros has a global holomorphic logarithm. -/
lemma exists_entire_exp_eq {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hne : ∀ w, h w ≠ 0) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ w, 𝒥           (u w) = h w := by
  have hlogd : Differentiable ℂ (fun w => deriv h w / h w) :=
    (hh.deriv).div hh hne
  obtain ⟨v, hv⟩ := hlogd.isExactOn_univ
  let u : ℂ → ℂ := fun w => v w - v 0 + 𝔸           (h 0)
  have hu_deriv : ∀ w, HasDerivAt u (deriv h w / h w) w := fun w => by
    have := ((hv w (mem_univ w)).sub_const (v 0)).add_const (𝔸           (h 0))
    exact this
  refine ⟨u, fun w => (hu_deriv w).differentiableAt, fun w => ?_⟩
  let q : ℂ → ℂ := fun z => h z * 𝒥           (-u z)
  have hq_deriv : ∀ z, HasDerivAt q 0 z := by
    intro z
    have h1 : HasDerivAt h (deriv h z) z := (hh z).hasDerivAt
    have h2 : HasDerivAt (fun z => 𝒥           (-u z))
        (𝒥           (-u z) * (-(deriv h z / h z))) z :=
      ((hu_deriv z).neg).cexp
    refine (h1.mul h2).congr_deriv ?_
    have hnz : h z ≠ 0 := hne z
    field_simp [hnz]
    ring
  have hq_const : q w = q 0 := is_const_of_deriv_eq_zero (fun z => (hq_deriv z).differentiableAt)
    (fun z => (hq_deriv z).deriv) w 0
  have hq0 : q 0 = 1 := by
    dsimp only [q, u]
    simp [𝕻              , 𝕾               (hne 0), mul_inv_cancel₀ (hne 0)]
  rw [hq0] at hq_const
  dsimp only [q] at hq_const
  calc 𝒥           (u w) = 1 * 𝒥           (u w) := (one_mul _).symm
    _ = (h w * 𝒥           (-u w)) * 𝒥           (u w) := by rw [hq_const]
    _ = h w * (𝒥           (-u w) * 𝒥           (u w)) := mul_assoc _ _ _
    _ = h w := by rw [← 𝓏              , neg_add_cancel, 𝕺               , mul_one]

/-- Every complex number has a square root whose norm is `√‖w‖`. -/
lemma exists_sq_eq_with_norm (w : ℂ) : ∃ z : ℂ, z ^ 2 = w ∧ ‖z‖ = 𝒯         ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; exact ⟨0, by simp, by simp⟩
  · refine ⟨(𝒯         ‖w‖ : ℂ) * 𝒥           (I * ((𝔁           w / 2 : ℝ) : ℂ)), ?_, ?_⟩
    · rw [mul_pow, ← 𝕽                  ]
      have hsq : ((𝒯         ‖w‖ : ℝ) : ℂ) ^ 2 = (‖w‖ : ℂ) := by
        rw [← 𝕳                 , 𝓃            (norm_nonneg w)]
      rw [hsq]
      have harg : (2 : ℕ) * (I * ((𝔁           w / 2 : ℝ) : ℂ)) = (𝔁           w : ℂ) * I := by
        push_cast; ring
      rw [harg]
      exact 𝕶                              w
    · rw [norm_mul, 𝒴                , 𝒰                   (𝓰                _),
        𝓆               ]
      have hre : (I * ((𝔁           w / 2 : ℝ) : ℂ)).re = 0 := by simp
      rw [hre, 𝓅            , mul_one]

/-- Helper: `∑ u ∈ s.biUnion t, f u ≤ ∑ i ∈ s, ∑ u ∈ t i, f u` for nonnegative `f`. -/
lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using 𝓜                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [ă                    , 𝓽                 ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h1 := 𝖋                      (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := 𝓦                 fun b _ => hf b
      linarith
    linarith

/-- Helper: finite product of complex-differentiable functions is differentiable. -/
lemma differentiable_finset_prod' {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    Differentiable ℂ (fun w => ∏ i ∈ s, F i w) := by
  classical
  induction s using 𝓜                   with
  | empty => simpa using differentiable_const (1 : ℂ)
  | @insert a s ha ih =>
    have h1 : (fun w => ∏ i ∈ insert a s, F i w) = fun w => F a w * ∏ i ∈ s, F i w := by
      ext w; exact 𝓻                  ha
    rw [h1]
    exact (hF a (𝖘                      a s)).mul
      (ih fun i hi => hF i (𝖙                        hi))

/-- Step 4.1: For an even entire real function `f` of order `< 2` with `f 0 ≠ 0`,
there exists an entire real function `g` of order `≤ 3/4` with `g (z^2) = f z` and `g 0 ≠ 0`. -/
lemma even_entire_to_order_lt_one (f : ℂ → ℂ)
    (hf_diff : Differentiable ℂ f)
    (hf_even : ∀ z, f (-z) = f z)
    (hf_conj : ∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hf_zero : f 0 ≠ 0)
    (A : ℝ) (hA_pos : 0 < A) (hA_bound : ∀ z : ℂ, ‖f z‖ ≤ A * 𝒜        (‖z‖ ^ (3 / 2 : ℝ))) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, g (z ^ 2) = f z) ∧
      (∀ w, g (starRingEnd ℂ w) = starRingEnd ℂ (g w)) ∧ g 0 ≠ 0 ∧
      (∀ w, ‖g w‖ ≤ A * 𝒜        (‖w‖ ^ (3 / 4 : ℝ))) := by
  let c : ℕ → ℂ := fun n => ((n.factorial : ℝ) : ℂ)⁻¹ * iteratedDeriv n f 0
  have hc_odd : ∀ k : ℕ, c (2 * k + 1) = 0 := by
    intro k
    dsimp only [c]
    suffices h : iteratedDeriv (2 * k + 1) f 0 = 0 by rw [h, mul_zero]
    have hcomp : (fun z => f (-z)) = f := funext hf_even
    have hneg : iteratedDeriv (2 * k + 1) (fun z => f (-z)) 0 =
        (-1 : ℂ) ^ (2 * k + 1) * iteratedDeriv (2 * k + 1) f (-0) :=
      iteratedDeriv_comp_neg (2 * k + 1) f 0
    rw [hcomp, neg_zero] at hneg
    have hm1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hm1] at hneg
    have h2 : (2 : ℂ) * iteratedDeriv (2 * k + 1) f 0 = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  let g : ℂ → ℂ := fun w => ∑' k : ℕ, c (2 * k) * w ^ k
  have hc_bound : ∀ R : ℝ, 0 < R → ∃ M > 0, ∀ n : ℕ, ‖c n‖ * R ^ n ≤ M := by
    intro R hR
    have hs := (𝓴                                     hf_diff 0 (R : ℂ)).summable
    have htend : Tendsto (fun n : ℕ => ‖(n.factorial : ℂ)⁻¹ • ((R : ℂ) - 0) ^ n • iteratedDeriv n f 0‖)
        atTop (𝓝 0) := by
      have h := hs.tendsto_cofinite_zero.norm
      rw [Nat.cofinite_eq_atTop, norm_zero] at h
      exact h
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    let M' : ℝ := 1 + ∑ n ∈ 𝒶            N, ‖c n‖ * R ^ n
    refine ⟨M', by positivity, fun n => ?_⟩
    have hterm_eq : ‖c n‖ * R ^ n =
        ‖(n.factorial : ℂ)⁻¹ • ((R : ℂ) - 0) ^ n • iteratedDeriv n f 0‖ := by
      dsimp only [c]
      rw [sub_zero, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_pow,
        𝒴                , 𝒰                   hR.le]
      push_cast; ring
    by_cases hn : n < N
    · have hle : ‖c n‖ * R ^ n ≤ ∑ j ∈ 𝒶            N, ‖c j‖ * R ^ j :=
        𝖏                    (f := fun j => ‖c j‖ * R ^ j) (fun j _ => by positivity)
          (𝓈.mpr                hn)
      dsimp only [M']; linarith
    · have h1 := hN n (not_lt.mp hn)
      rw [𝓥           , sub_zero, abs_of_nonneg (norm_nonneg _), ← hterm_eq] at h1
      dsimp only [M']
      have hsum_nn : 0 ≤ ∑ j ∈ 𝒶            N, ‖c j‖ * R ^ j :=
        𝓦                 fun j _ => by positivity
      linarith
  have hg_diff : Differentiable ℂ g := by
    intro w₀
    set R : ℝ := ‖w₀‖ + 2
    have hR_pos : 0 < R := by positivity
    obtain ⟨M, hM_pos, hM⟩ := hc_bound (R + 1) (by linarith)
    set q : ℝ := R / (R + 1) ^ 2
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt1 : q < 1 := by
      dsimp only [q]; rw [div_lt_one (by positivity)]; nlinarith
    have hsum_u : Summable (fun k : ℕ => M * q ^ k) :=
      (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left M
    have hdiff_on : DifferentiableOn ℂ g (ball w₀ 1) := by
      refine 𝕿                                              hsum_u
        (fun k => by fun_prop) isOpen_ball (fun k w hw => ?_)
      have hwR : ‖w‖ ≤ R := by
        have h1 : ‖w - w₀‖ < 1 := mem_ball_iff_norm.mp hw
        have := norm_sub_norm_le w w₀
        dsimp only [R]; linarith
      rw [norm_mul, norm_pow]
      have hck : ‖c (2 * k)‖ ≤ M / (R + 1) ^ (2 * k) := by
        rw [le_div_iff₀ (by positivity)]; exact hM (2 * k)
      calc ‖c (2 * k)‖ * ‖w‖ ^ k
          ≤ (M / (R + 1) ^ (2 * k)) * R ^ k :=
            mul_le_mul hck (pow_le_pow_left₀ (norm_nonneg w) hwR k) (by positivity) (by positivity)
        _ = M * (R / (R + 1) ^ 2) ^ k := by
            rw [div_pow, ← pow_mul, mul_comm 2 k]; ring
    exact hdiff_on.differentiableAt (ball_mem_nhds w₀ zero_lt_one)
  have hg_sq : ∀ z : ℂ, g (z ^ 2) = f z := by
    intro z
    have hts := 𝕱                                  hf_diff (c := 0) (z := z)
    simp only [sub_zero] at hts
    have hsum_all : Summable (fun n : ℕ => c n * z ^ n) := by
      have hs := (𝓴                                     hf_diff 0 z).summable
      refine hs.congr fun n => ?_
      dsimp only [c]; rw [sub_zero, smul_eq_mul, smul_eq_mul]; push_cast; ring
    rw [← hts]
    have heven_sum : Summable (fun k : ℕ => c (2 * k) * z ^ (2 * k)) :=
      hsum_all.comp_injective (fun a b h => by omega)
    have hodd_sum : Summable (fun k : ℕ => c (2 * k + 1) * z ^ (2 * k + 1)) :=
      hsum_all.comp_injective (fun a b h => by omega)
    have hsplit : ∑' n : ℕ, c n * z ^ n =
        (∑' k : ℕ, c (2 * k) * z ^ (2 * k)) + (∑' k : ℕ, c (2 * k + 1) * z ^ (2 * k + 1)) :=
      (tsum_even_add_odd (f := fun n : ℕ => c n * z ^ n) heven_sum hodd_sum).symm
    have hodd0 : (∑' k : ℕ, c (2 * k + 1) * z ^ (2 * k + 1)) = 0 := by simp [hc_odd]
    have hlhs : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 * z ^ n)) =
        ∑' n : ℕ, c n * z ^ n := rfl
    rw [hlhs, hsplit, hodd0, add_zero]
    dsimp only [g]
    congr 1; ext k; rw [← pow_mul]
  have hg_zero : g 0 ≠ 0 := by
    have : g 0 = f 0 := by simpa using hg_sq 0
    rwa [this]
  have hg_conj : ∀ w : ℂ, g (starRingEnd ℂ w) = starRingEnd ℂ (g w) := by
    intro w
    obtain ⟨z, rfl, _⟩ := exists_sq_eq_with_norm w
    rw [map_pow, hg_sq, hg_sq, hf_conj]
  have hg_growth : ∀ w : ℂ, ‖g w‖ ≤ A * 𝒜        (‖w‖ ^ (3 / 4 : ℝ)) := by
    intro w
    obtain ⟨z, rfl, _⟩ := exists_sq_eq_with_norm w
    rw [hg_sq]
    refine (hA_bound z).trans ?_
    have hpow : ‖z‖ ^ (3 / 2 : ℝ) = ‖z ^ 2‖ ^ (3 / 4 : ℝ) := by
      rw [norm_pow, ← 𝓖                , ← 𝓑             (norm_nonneg z)]
      congr 1; norm_num
    rw [hpow]
  exact ⟨g, hg_diff, hg_sq, hg_conj, hg_zero, hg_growth⟩

/-- Step 4.2: Zero counting and dyadic shell bounds for an entire function `g` of order `≤ 3/4`
with `g 0 ≠ 0`. -/
lemma order_lt_one_zero_bounds (g : ℂ → ℂ)
    (hg_diff : Differentiable ℂ g)
    (hg_conj : ∀ w, g (starRingEnd ℂ w) = starRingEnd ℂ (g w))
    (hg_zero : g 0 ≠ 0)
    (A : ℝ) (hA_pos : 0 < A) (hg_growth : ∀ w : ℂ, ‖g w‖ ≤ A * 𝒜        (‖w‖ ^ (3 / 4 : ℝ))) :
    ∃ (Z : ℝ → Finset ℂ) (C_n C_s : ℝ),
      0 < C_n ∧ 0 < C_s ∧
      (∀ u, analyticOrderAt g u ≠ ⊤) ∧
      (∀ u, analyticOrderNatAt g u ≠ 0 ↔ g u = 0) ∧
      (∀ u, analyticOrderNatAt g (starRingEnd ℂ u) = analyticOrderNatAt g u) ∧
      (∀ R u, u ∈ Z R ↔ u ∈ closedBall (0 : ℂ) R ∧ g u = 0) ∧
      (∀ R : ℝ, 1 ≤ R → ∑ u ∈ Z R, (analyticOrderNatAt g u : ℝ) ≤ C_n * R ^ (3 / 4 : ℝ)) ∧
      (∀ T R' : ℝ, 1 ≤ T → T ≤ R' →
        ∑ u ∈ Z R' \ Z T, (analyticOrderNatAt g u : ℝ) / ‖u‖ ≤ C_s * T ^ (-(1 / 4 : ℝ))) := by
  classical
  have hg_an : AnalyticOnNhd ℂ g 𝔃        := fun w _ => hg_diff.analyticAt w
  have hg_ord_ne_top : ∀ u : ℂ, analyticOrderAt g u ≠ ⊤ := by
    intro u htop
    have hev : ∀ᶠ z in 𝓝 u, g z = 0 := analyticOrderAt_eq_top.mp htop
    have heq0 : 𝕦        g 0 𝔃        :=
      hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ u) hev
    exact hg_zero (heq0 (mem_univ 0))
  let m : ℂ → ℕ := fun u => analyticOrderNatAt g u
  have hm_ne_zero : ∀ u : ℂ, m u ≠ 0 ↔ g u = 0 := by
    intro u
    have hcast : (m u : ℕ∞) = analyticOrderAt g u := 𝒽                           (hg_ord_ne_top u)
    rw [← Nat.cast_ne_zero (R := ℕ∞), hcast, (hg_diff.analyticAt u).analyticOrderAt_ne_zero]
  have hm_conj : ∀ u : ℂ, m (starRingEnd ℂ u) = m u := by
    intro u
    have h1 : analyticOrderAt g u = m u := (𝒽                           (hg_ord_ne_top u)).symm
    obtain ⟨g₁, hg₁_an, hg₁_ne, hg₁_eq⟩ := (hg_diff.analyticAt u).analyticOrderAt_eq_natCast.mp h1
    have h2 : analyticOrderAt g (starRingEnd ℂ u) = m u := by
      rw [(hg_diff.analyticAt (starRingEnd ℂ u)).analyticOrderAt_eq_natCast]
      let g₂ : ℂ → ℂ := fun z => starRingEnd ℂ (g₁ (starRingEnd ℂ z))
      have hg₂_an : AnalyticAt ℂ g₂ (starRingEnd ℂ u) := by
        obtain ⟨r, hr, hg₁_diff⟩ := Metric.eventually_nhds_iff.mp hg₁_an.eventually_analyticAt
        have hdiff_on : DifferentiableOn ℂ g₂ (ball (starRingEnd ℂ u) r) := by
          intro z hz
          have hcz : starRingEnd ℂ z ∈ ball u r := by
            rw [mem_ball_iff_norm] at hz ⊢
            have : starRingEnd ℂ z - u = starRingEnd ℂ (z - starRingEnd ℂ u) := by simp
            rw [this, 𝔬                ]; exact hz
          have hd1 := (hg₁_diff hcz).differentiableAt.hasDerivAt
          have hd2 : HasDerivAt g₂ (starRingEnd ℂ (deriv g₁ (starRingEnd ℂ z))) z := by
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have hs1 := hasDerivAt_iff_tendsto_slope_zero.mp hd1
            have hcomp : Tendsto (fun t : ℂ => starRingEnd ℂ (t⁻¹ • (g₁ (starRingEnd ℂ z + t) - g₁ (starRingEnd ℂ z))))
                (𝓝[≠] 0) (𝓝 (starRingEnd ℂ (deriv g₁ (starRingEnd ℂ z)))) :=
              (𝓫.tendsto                       _).comp hs1
            have hconj_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨by simpa using 𝓫.tendsto                       (0 : ℂ) |>.mono_left nhdsWithin_le_nhds,
                eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
            refine (hcomp.comp hconj_nhds).congr' (Eventually.of_forall fun t => ?_)
            simp [g₂, smul_eq_mul]
          exact hd2.differentiableAt.differentiableWithinAt
        exact (hdiff_on.analyticOnNhd isOpen_ball) (starRingEnd ℂ u) (mem_ball_self hr)
      refine ⟨g₂, hg₂_an, by simp [g₂, hg₁_ne], ?_⟩
      have hconj_tend : Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ u)) (𝓝 u) := by
        simpa using 𝓫.tendsto                       (starRingEnd ℂ u)
      filter_upwards [hconj_tend.eventually hg₁_eq] with z hz
      have := congr_arg (starRingEnd ℂ) hz
      rw [← hg_conj, 𝔭                ] at this
      simpa [g₂, smul_eq_mul] using this
    have hcast := 𝒽                           (hg_ord_ne_top (starRingEnd ℂ u))
    exact_mod_cast hcast.trans h2
  have hZ_fin : ∀ R : ℝ, {u ∈ closedBall (0 : ℂ) R | g u = 0}.Finite := by
    intro R
    have hsub : {u ∈ closedBall (0 : ℂ) R | g u = 0} ⊆
        𝓗                (MeromorphicOn.divisor g (closedBall 0 R)) := by
      intro u ⟨hu, hgu⟩
      rw [𝔖                   , (hg_an.mono (subset_univ _)).meromorphicOn.divisor_apply hu,
        (hg_diff.analyticAt u).meromorphicOrderAt_eq, ← 𝒽                           (hg_ord_ne_top u)]
      simp only [ENat.map_coe, WithTop.untop₀_coe, ne_eq, Nat.cast_eq_zero]
      exact (hm_ne_zero u).mpr hgu
    exact ((MeromorphicOn.divisor g (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R)).subset hsub
  let Z : ℝ → Finset ℂ := fun R => (hZ_fin R).toFinset
  have hmem_Z : ∀ R u, u ∈ Z R ↔ u ∈ closedBall (0 : ℂ) R ∧ g u = 0 := by
    intro R u; simp [Z]
  set C₁ := (|𝒱        (max 1 A)| + |𝒱        ‖g 0‖| + (2 : ℝ) ^ (3 / 4 : ℝ)) / 𝒱        2
  set C_n := C₁ + 1
  have hlog2 : 0 < 𝒱        2 := Ĕ            one_lt_two
  have hCn_pos : 0 < C_n := by positivity
  have hCn : ∀ R : ℝ, 1 ≤ R → ∑ u ∈ Z R, (m u : ℝ) ≤ C_n * R ^ (3 / 4 : ℝ) := by
    intro R hR
    set M := max 1 A * 𝒜        ((2 * R) ^ (3 / 4 : ℝ))
    have hM_ge1 : 1 ≤ M := by
      have h1 : 1 ≤ max 1 A := le_max_left _ _
      have h2 : 1 ≤ 𝒜        ((2 * R) ^ (3 / 4 : ℝ)) := 𝒿               (by positivity)
      nlinarith
    have hbound_sph : ∀ w ∈ sphere (0 : ℂ) |2 * R|, ‖g w‖ ≤ M := by
      intro w hw
      rw [mem_sphere_zero_iff_norm, abs_of_pos (by linarith)] at hw
      refine (hg_growth w).trans ?_
      rw [hw]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 A) (𝒞            _).le
    have hjensen := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := R) (R := 2 * R) (M := M)
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
      hM_ge1 (hg_an.mono (subset_univ _)) hg_zero hbound_sph
    have hsum_eq : (∑ u ∈ Z R, (m u : ℝ)) =
        ((∑ᶠ u, MeromorphicOn.divisor g (closedBall 0 |R|) u : ℤ) : ℝ) := by
      rw [abs_of_pos (by linarith)]
      have hsupp : 𝓗                (MeromorphicOn.divisor g (closedBall 0 R)) ⊆ (Z R : Set ℂ) := by
        intro u hu
        rw [𝔖                   ] at hu
        by_cases hcb : u ∈ closedBall (0 : ℂ) R
        · rw [𝔊             , hmem_Z]
          refine ⟨hcb, ?_⟩
          rw [(hg_an.mono (subset_univ _)).meromorphicOn.divisor_apply hcb,
            (hg_diff.analyticAt u).meromorphicOrderAt_eq] at hu
          by_contra hne
          have := (hg_diff.analyticAt u).analyticOrderAt_eq_zero.mpr hne
          simp [this] at hu
        · exfalso
          rw [MeromorphicOn.divisor_def] at hu
          simp [hcb] at hu
      rw [finsum_eq_sum_of_support_subset _ hsupp, Int.cast_sum]
      refine 𝓭                rfl fun u hu => ?_
      have hcb := ((hmem_Z R u).mp hu).1
      rw [(hg_an.mono (subset_univ _)).meromorphicOn.divisor_apply hcb,
        (hg_diff.analyticAt u).meromorphicOrderAt_eq, ← 𝒽                           (hg_ord_ne_top u)]
      simp only [ENat.map_coe, Int.cast_natCast, WithTop.untop₀_coe]
      rfl
    rw [hsum_eq]
    refine hjensen.trans ?_
    have h2R : 2 * R / R = 2 := by field_simp [show R ≠ 0 by linarith]
    rw [h2R, ę            (by positivity) (norm_pos_iff.mpr hg_zero).ne',
      𝕂            (by positivity) (𝒞            _).ne', 𝔜           ]
    have hR34 : 1 ≤ R ^ (3 / 4 : ℝ) := 𝔇                hR (by norm_num)
    have h2mul : (2 * R) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ) :=
      𝓬             (by norm_num) (by linarith)
    rw [h2mul]
    have hnum : 𝒱        (max 1 A) + (2 : ℝ) ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ) - 𝒱        ‖g 0‖ ≤
        (|𝒱        (max 1 A)| + |𝒱        ‖g 0‖| + (2 : ℝ) ^ (3 / 4 : ℝ)) * R ^ (3 / 4 : ℝ) := by
      have h1 : 𝒱        (max 1 A) ≤ |𝒱        (max 1 A)| := le_abs_self _
      have h2 : -𝒱        ‖g 0‖ ≤ |𝒱        ‖g 0‖| := neg_le_abs _
      have h3 : (|𝒱        (max 1 A)| + |𝒱        ‖g 0‖|) * 1 ≤
          (|𝒱        (max 1 A)| + |𝒱        ‖g 0‖|) * R ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hR34 (by positivity)
      linarith
    have hdiv : (𝒱        (max 1 A) + (2 : ℝ) ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ) - 𝒱        ‖g 0‖) / 𝒱        2 ≤
        C₁ * R ^ (3 / 4 : ℝ) := by
      dsimp only [C₁]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum hlog2.le
    dsimp only [C_n]
    linarith [show 0 ≤ R ^ (3 / 4 : ℝ) by positivity]
  set C_s : ℝ := C_n * (2 : ℝ) ^ (3 / 4 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))
  have h2m14_lt1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := č                                 one_lt_two (by norm_num)
  have hCs_pos : 0 < C_s := div_pos (by positivity) (by linarith)
  have hshell_sum : ∀ T R' : ℝ, 1 ≤ T → T ≤ R' →
      ∑ u ∈ Z R' \ Z T, (m u : ℝ) / ‖u‖ ≤ C_s * T ^ (-(1 / 4 : ℝ)) := by
    intro T R' hT hTR'
    obtain ⟨K, hK⟩ : ∃ K : ℕ, R' ≤ (2 : ℝ) ^ K * T := by
      obtain ⟨K, hK⟩ := exists_nat_gt (R' / T)
      refine ⟨K, ?_⟩
      have h2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      exact (div_le_iff₀ (by linarith)).mp (hK.le.trans h2K)
    have hsub_union : Z R' \ Z T ⊆
        (𝒶            K).biUnion (fun k => Z ((2 : ℝ) ^ (k + 1) * T) \ Z ((2 : ℝ) ^ k * T)) := by
      intro u hu
      rw [𝓇               , hmem_Z, hmem_Z] at hu
      have hgt : T < ‖u‖ := by
        by_contra hle; push Not at hle
        exact hu.2 ⟨mem_closedBall_zero_iff.mpr hle, hu.1.2⟩
      have hleK : ‖u‖ ≤ (2 : ℝ) ^ K * T := (mem_closedBall_zero_iff.mp hu.1.1).trans hK
      have hex : ∃ k : ℕ, ‖u‖ ≤ (2 : ℝ) ^ (k + 1) * T := ⟨K, hleK.trans (by
        have : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
        exact mul_le_mul_of_nonneg_right this (by linarith))⟩
      set k := 𝕧        hex with hkeq
      have hk_le : ‖u‖ ≤ (2 : ℝ) ^ (k + 1) * T := Nat.find_spec hex
      have hk_gt : (2 : ℝ) ^ k * T < ‖u‖ := by
        rcases hkm : k with _ | k'
        · simpa using hgt
        · have hnot := Nat.find_min hex (show k' < 𝕧        hex by omega)
          push Not at hnot; exact hnot
      have hk_lt_K : k < K := by
        by_contra hge; push Not at hge
        have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hge
        have : (2 : ℝ) ^ K * T ≤ (2 : ℝ) ^ k * T := mul_le_mul_of_nonneg_right hpow (by linarith)
        linarith
      rw [𝖛                 ]
      refine ⟨k, 𝓈.mpr                hk_lt_K, ?_⟩
      rw [𝓇               , hmem_Z, hmem_Z]
      exact ⟨⟨mem_closedBall_zero_iff.mpr hk_le, hu.1.2⟩,
        fun h => not_lt_of_ge (mem_closedBall_zero_iff.mp h.1) hk_gt⟩
    calc ∑ u ∈ Z R' \ Z T, (m u : ℝ) / ‖u‖
        ≤ ∑ u ∈ (𝒶            K).biUnion (fun k => Z ((2 : ℝ) ^ (k + 1) * T) \ Z ((2 : ℝ) ^ k * T)),
            (m u : ℝ) / ‖u‖ :=
          𝒾                                     hsub_union (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ 𝒶            K, ∑ u ∈ Z ((2 : ℝ) ^ (k + 1) * T) \ Z ((2 : ℝ) ^ k * T), (m u : ℝ) / ‖u‖ :=
          finset_sum_biUnion_le _ _ _ (fun _ => by positivity)
      _ ≤ ∑ k ∈ 𝒶            K, C_n * (2 : ℝ) ^ (3 / 4 : ℝ) * T ^ (-(1 / 4 : ℝ)) *
            ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := by
          refine 𝓼                 fun k _ => ?_
          have h2kT : 0 < (2 : ℝ) ^ k * T := by positivity
          have hshell : ∑ u ∈ Z ((2 : ℝ) ^ (k + 1) * T) \ Z ((2 : ℝ) ^ k * T), (m u : ℝ) / ‖u‖ ≤
              (∑ u ∈ Z ((2 : ℝ) ^ (k + 1) * T), (m u : ℝ)) / ((2 : ℝ) ^ k * T) := by
            rw [𝖍             ]
            calc ∑ u ∈ Z ((2 : ℝ) ^ (k + 1) * T) \ Z ((2 : ℝ) ^ k * T), (m u : ℝ) / ‖u‖
                ≤ ∑ u ∈ Z ((2 : ℝ) ^ (k + 1) * T) \ Z ((2 : ℝ) ^ k * T), (m u : ℝ) / ((2 : ℝ) ^ k * T) := by
                  refine 𝓼                 fun u hu => ?_
                  rw [𝓇               , hmem_Z, hmem_Z] at hu
                  have hgt : (2 : ℝ) ^ k * T < ‖u‖ := by
                    by_contra hle; push Not at hle
                    exact hu.2 ⟨mem_closedBall_zero_iff.mpr hle, hu.1.2⟩
                  exact div_le_div_of_nonneg_left (𝒲               _) h2kT hgt.le
              _ ≤ ∑ u ∈ Z ((2 : ℝ) ^ (k + 1) * T), (m u : ℝ) / ((2 : ℝ) ^ k * T) :=
                  𝒾                                     𝔥                   (fun _ _ _ => by positivity)
          refine hshell.trans ?_
          have hge1 : 1 ≤ (2 : ℝ) ^ (k + 1) * T := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
            nlinarith
          have hdiv := div_le_div_of_nonneg_right (hCn ((2 : ℝ) ^ (k + 1) * T) hge1) h2kT.le
          refine hdiv.trans_eq ?_
          rw [𝓬             (by positivity) (by linarith),
            show ((2 : ℝ) ^ (k + 1)) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ k by
              rw [pow_succ, 𝓬             (by positivity) (by norm_num),
                ← 𝓖                 (2 : ℝ) k, ← 𝓑             (by norm_num),
                mul_comm (k : ℝ), 𝓑             (by norm_num), 𝓖                ]; ring]
          have hT_pow : T ^ (3 / 4 : ℝ) / T = T ^ (-(1 / 4 : ℝ)) := by
            rw [← 𝔂                 (by linarith : T ≠ 0)]; norm_num
          have h2_pow : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ k / (2 : ℝ) ^ k = ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := by
            rw [← div_pow, ← 𝔂                 (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          calc C_n * ((2 : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ k * T ^ (3 / 4 : ℝ)) / ((2 : ℝ) ^ k * T)
              = C_n * (2 : ℝ) ^ (3 / 4 : ℝ) * (T ^ (3 / 4 : ℝ) / T) * (((2 : ℝ) ^ (3 / 4 : ℝ)) ^ k / (2 : ℝ) ^ k) := by
                ring
            _ = C_n * (2 : ℝ) ^ (3 / 4 : ℝ) * T ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := by
                rw [hT_pow, h2_pow]
      _ = C_n * (2 : ℝ) ^ (3 / 4 : ℝ) * T ^ (-(1 / 4 : ℝ)) *
            ∑ k ∈ 𝒶            K, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := by rw [𝔵             ]
      _ ≤ C_n * (2 : ℝ) ^ (3 / 4 : ℝ) * T ^ (-(1 / 4 : ℝ)) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
          have hgs : ∑ k ∈ 𝒶            K, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k ≤
              (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
            rw [geom_sum_eq h2m14_lt1.ne]
            have hneg : 1 - ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ K ≤ 1 := by
              linarith [pow_nonneg (𝓍                (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 4 : ℝ))) K]
            rw [show (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ K - 1) / ((2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1) =
                (1 - ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ K) / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) by
              have : (2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1 ≠ 0 := by linarith
              have : 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≠ 0 := by linarith
              field_simp; ring]
            rw [div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) hneg
          exact mul_le_mul_of_nonneg_left hgs (by positivity)
      _ = C_s * T ^ (-(1 / 4 : ℝ)) := by dsimp only [C_s]; ring
  exact ⟨Z, C_n, C_s, hCn_pos, hCs_pos, hg_ord_ne_top, hm_ne_zero, hm_conj, hmem_Z, hCn, hshell_sum⟩

/-- Step 4.3: Uniform convergence and tail factorization of the genus-0 Weierstrass product. -/
lemma order_lt_one_weierstrass_product (g : ℂ → ℂ) (Z : ℝ → Finset ℂ) (C_s : ℝ)
    (hCs_pos : 0 < C_s)
    (hmem_Z : ∀ R u, u ∈ Z R ↔ u ∈ closedBall (0 : ℂ) R ∧ g u = 0)
    (hshell_sum : ∀ T R' : ℝ, 1 ≤ T → T ≤ R' →
      ∑ u ∈ Z R' \ Z T, (analyticOrderNatAt g u : ℝ) / ‖u‖ ≤ C_s * T ^ (-(1 / 4 : ℝ))) :
    ∃ P : ℂ → ℂ,
      Differentiable ℂ P ∧ P 0 = 1 ∧
      (∀ R : ℝ, TendstoUniformlyOn
        (fun (N : ℕ) w => ∏ u ∈ Z (N : ℝ), (1 - w / u) ^ (analyticOrderNatAt g u)) P atTop (closedBall 0 R)) ∧
      (∀ N : ℕ, 1 ≤ N →
        ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
          (∀ w : ℂ, P w = (∏ u ∈ Z (N : ℝ), (1 - w / u) ^ (analyticOrderNatAt g u)) * Q w) ∧
          (∀ w : ℂ, 2 * ‖w‖ ≤ (N : ℝ) →
            𝒜        (-2 * C_s * ‖w‖ * (N : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ‖Q w‖)) := by
  classical
  let m : ℂ → ℕ := fun u => analyticOrderNatAt g u
  have hZ_mono : ∀ {R₁ R₂ : ℝ}, R₁ ≤ R₂ → Z R₁ ⊆ Z R₂ := by
    intro R₁ R₂ h12 u hu
    rw [hmem_Z] at hu ⊢
    exact ⟨closedBall_subset_closedBall h12 hu.1, hu.2⟩
  set S₀ : ℝ := ∑ u ∈ Z 1, (m u : ℝ) / ‖u‖
  have hS0_nn : 0 ≤ S₀ := 𝓦                 fun _ _ => by positivity
  have htotal_sum : ∀ R : ℝ, ∑ u ∈ Z R, (m u : ℝ) / ‖u‖ ≤ S₀ + C_s := by
    intro R
    by_cases hR1 : R ≤ 1
    · calc ∑ u ∈ Z R, (m u : ℝ) / ‖u‖
          ≤ ∑ u ∈ Z 1, (m u : ℝ) / ‖u‖ :=
            𝒾                                     (hZ_mono hR1) (fun _ _ _ => by positivity)
        _ ≤ S₀ + C_s := by dsimp only [S₀]; linarith [hCs_pos]
    · push Not at hR1
      have hunion : Z 1 ∪ (Z R \ Z 1) = Z R := 𝔈                            (hZ_mono hR1.le)
      rw [← hunion, 𝖌                𝔛                    ]
      have hs := hshell_sum 1 R le_rfl hR1.le
      simp only [Đ            , mul_one] at hs
      dsimp only [S₀]; linarith
  -- Reusable tail-product convergence for any cutoff N₀ : ℕ (N₀ = 0 gives Pseq, N₀ ≥ 1 gives Qseq)
  have htail_conv : ∀ (B : Finset ℂ) (N₀ : ℕ) (hB : ∀ M : ℕ, N₀ ≤ M → B ⊆ Z (M : ℝ)),
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∀ w : ℂ, Tendsto (fun M : ℕ => ∏ u ∈ Z (M : ℝ) \ B, (1 - w / u) ^ (m u)) atTop (𝓝 (L w))) ∧
        (∀ R : ℝ, TendstoUniformlyOn
          (fun (M : ℕ) w => ∏ u ∈ Z (M : ℝ) \ B, (1 - w / u) ^ (m u)) L atTop (closedBall 0 R)) := by
    intro B N₀ hB
    let Fseq : ℕ → ℂ → ℂ := fun M w => ∏ u ∈ Z (M : ℝ) \ B, (1 - w / u) ^ (m u)
    have hF_bd : ∀ M : ℕ, ∀ w : ℂ, ‖Fseq M w‖ ≤ 𝒜        ((S₀ + C_s) * ‖w‖) := by
      intro M w
      dsimp only [Fseq]
      rw [norm_prod]
      calc ∏ u ∈ Z (M : ℝ) \ B, ‖(1 - w / u) ^ m u‖
          ≤ ∏ u ∈ Z (M : ℝ) \ B, 𝒜        ((m u : ℝ) * (‖w‖ / ‖u‖)) := by
            refine 𝓶                   (fun _ _ => norm_nonneg _) fun u _ => ?_
            rw [norm_pow]
            have h1 : ‖1 - w / u‖ ≤ 𝒜        (‖w‖ / ‖u‖) := by
              calc ‖1 - w / u‖ ≤ ‖(1 : ℂ)‖ + ‖w / u‖ := norm_sub_le _ _
                _ = 1 + ‖w‖ / ‖u‖ := by simp
                _ ≤ 𝒜        (‖w‖ / ‖u‖) := by linarith [𝓹                   (‖w‖ / ‖u‖)]
            calc ‖1 - w / u‖ ^ m u ≤ (𝒜        (‖w‖ / ‖u‖)) ^ m u :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 _
              _ = 𝒜        ((m u : ℝ) * (‖w‖ / ‖u‖)) := (𝒻                _ _).symm
        _ = 𝒜        ((∑ u ∈ Z (M : ℝ) \ B, (m u : ℝ) / ‖u‖) * ‖w‖) := by
            rw [← 𝕃           , 𝔴             ]
            congr 1; refine 𝓭                rfl fun u _ => by ring
        _ ≤ 𝒜        ((S₀ + C_s) * ‖w‖) := by
            apply 𝒩.mpr              
            have hle : ∑ u ∈ Z (M : ℝ) \ B, (m u : ℝ) / ‖u‖ ≤ ∑ u ∈ Z (M : ℝ), (m u : ℝ) / ‖u‖ :=
              𝒾                                     𝔥                   (fun _ _ _ => by positivity)
            exact mul_le_mul_of_nonneg_right (hle.trans (htotal_sum M)) (norm_nonneg w)
    have hF_diff : ∀ {M₁ M₂ : ℕ}, max N₀ 1 ≤ M₁ → M₁ ≤ M₂ → ∀ w : ℂ,
        ‖Fseq M₂ w - Fseq M₁ w‖ ≤
          𝒜        ((S₀ + C_s) * ‖w‖) * (𝒜        (C_s * ‖w‖ * (M₁ : ℝ) ^ (-(1 / 4 : ℝ))) - 1) := by
      intro M₁ M₂ hM₁ h12 w
      have hN₀M₁ : N₀ ≤ M₁ := (le_max_left _ _).trans hM₁
      have h1M₁ : 1 ≤ M₁ := (le_max_right _ _).trans hM₁
      have hdisj : Disjoint (Z (M₁ : ℝ) \ B) (Z (M₂ : ℝ) \ Z (M₁ : ℝ)) :=
        𝖞.mpr                    fun u hu1 hu2 => (𝓇.mp                hu2).2 (𝓇.mp                hu1).1
      have hunion : (Z (M₁ : ℝ) \ B) ∪ (Z (M₂ : ℝ) \ Z (M₁ : ℝ)) = Z (M₂ : ℝ) \ B := by
        ext u; simp only [𝖗               , 𝓇               ]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨hZ_mono (by exact_mod_cast h12) h1, h2⟩
          · exact ⟨h1, fun huB => h2 (hB M₁ hN₀M₁ huB)⟩
        · rintro ⟨h2, hnotB⟩
          by_cases h1 : u ∈ Z (M₁ : ℝ)
          · exact Or.inl ⟨h1, hnotB⟩
          · exact Or.inr ⟨h2, h1⟩
      have hfac : Fseq M₂ w = Fseq M₁ w * ∏ u ∈ Z (M₂ : ℝ) \ Z (M₁ : ℝ), (1 - w / u) ^ (m u) := by
        dsimp only [Fseq]; rw [← 𝔯                 hdisj, hunion]
      rw [hfac, show Fseq M₁ w * (∏ u ∈ Z (M₂ : ℝ) \ Z (M₁ : ℝ), (1 - w / u) ^ (m u)) - Fseq M₁ w =
          Fseq M₁ w * ((∏ u ∈ Z (M₂ : ℝ) \ Z (M₁ : ℝ), (1 - w / u) ^ (m u)) - 1) by ring, norm_mul]
      have htail := norm_prod_one_sub_pow_sub_one_le (Z (M₂ : ℝ) \ Z (M₁ : ℝ)) (fun u => w / u) m
      have hsum_tail : ∑ u ∈ Z (M₂ : ℝ) \ Z (M₁ : ℝ), (m u : ℝ) * ‖w / u‖ ≤
          C_s * ‖w‖ * (M₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have heq : ∑ u ∈ Z (M₂ : ℝ) \ Z (M₁ : ℝ), (m u : ℝ) * ‖w / u‖ =
            (∑ u ∈ Z (M₂ : ℝ) \ Z (M₁ : ℝ), (m u : ℝ) / ‖u‖) * ‖w‖ := by
          rw [𝔴             ]; refine 𝓭                rfl fun u _ => by rw [norm_div]; ring
        rw [heq]
        have hs := hshell_sum (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast h1M₁) (by exact_mod_cast h12)
        calc (∑ u ∈ Z (M₂ : ℝ) \ Z (M₁ : ℝ), (m u : ℝ) / ‖u‖) * ‖w‖
            ≤ (C_s * (M₁ : ℝ) ^ (-(1 / 4 : ℝ))) * ‖w‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg w)
          _ = C_s * ‖w‖ * (M₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
      have htail2 : ‖(∏ u ∈ Z (M₂ : ℝ) \ Z (M₁ : ℝ), (1 - w / u) ^ (m u)) - 1‖ ≤
          𝒜        (C_s * ‖w‖ * (M₁ : ℝ) ^ (-(1 / 4 : ℝ))) - 1 := by
        refine htail.trans ?_; linarith [𝒩.mpr               hsum_tail]
      exact mul_le_mul (hF_bd M₁ w) htail2 (norm_nonneg _) (𝒞            _).le
    have hF_cauchy : ∀ w : ℂ, CauchySeq (fun M => Fseq M w) := by
      intro w
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htend : Tendsto (fun M : ℕ => 𝒜        ((S₀ + C_s) * ‖w‖) *
          (𝒜        (C_s * ‖w‖ * (M : ℝ) ^ (-(1 / 4 : ℝ))) - 1)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
        have hexp : Tendsto (fun M : ℕ => 𝒜        (C_s * ‖w‖ * (M : ℝ) ^ (-(1 / 4 : ℝ))) - 1) atTop (𝓝 0) := by
          have h := ((𝓢.tendsto                   0).comp (by simpa using hpow.const_mul (C_s * ‖w‖))).sub
            (tendsto_const_nhds (x := (1 : ℝ)))
          simpa [𝓅            ] using h
        simpa using hexp.const_mul (𝒜        ((S₀ + C_s) * ‖w‖))
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
      refine ⟨max M₀ (max N₀ 1), fun a ha b hb => ?_⟩
      have hbd : ∀ x y : ℕ, max N₀ 1 ≤ x → x ≤ y → M₀ ≤ x → ‖Fseq y w - Fseq x w‖ < ε := by
        intro x y hx1 hxy hx0
        have h1 := hF_diff hx1 hxy w
        have h2 := hM₀ x hx0
        rw [𝓥           , sub_zero, abs_of_nonneg (mul_nonneg (𝒞            _).le
          (sub_nonneg.mpr (𝒿               (by positivity))))] at h2
        linarith
      rcases le_total a b with hle | hle
      · rw [dist_comm, dist_eq_norm]
        exact hbd a b ((le_max_right _ _).trans ha) hle ((le_max_left _ _).trans ha)
      · rw [dist_eq_norm]
        exact hbd b a ((le_max_right _ _).trans hb) hle ((le_max_left _ _).trans hb)
    let L : ℂ → ℂ := fun w => limUnder atTop (fun M => Fseq M w)
    have hL_tend : ∀ w : ℂ, Tendsto (fun M => Fseq M w) atTop (𝓝 (L w)) := fun w => by
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hF_cauchy w)
      have hlim : L w = l := hl.limUnder_eq
      rwa [hlim]
    have hL_unif : ∀ R : ℝ, TendstoUniformlyOn Fseq L atTop (closedBall 0 R) := by
      intro R
      set R' := max R 0
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htend : Tendsto (fun M : ℕ => 𝒜        ((S₀ + C_s) * R') *
          (𝒜        (C_s * R' * (M : ℝ) ^ (-(1 / 4 : ℝ))) - 1)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
        have hexp : Tendsto (fun M : ℕ => 𝒜        (C_s * R' * (M : ℝ) ^ (-(1 / 4 : ℝ))) - 1) atTop (𝓝 0) := by
          have h := ((𝓢.tendsto                   0).comp (by simpa using hpow.const_mul (C_s * R'))).sub
            (tendsto_const_nhds (x := (1 : ℝ)))
          simpa [𝓅            ] using h
        simpa using hexp.const_mul (𝒜        ((S₀ + C_s) * R'))
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨max M₀ (max N₀ 1), fun M hM w hw => ?_⟩
      have hwR' : ‖w‖ ≤ R' := (mem_closedBall_zero_iff.mp hw).trans (le_max_left _ _)
      have hlim_le : ‖L w - Fseq M w‖ ≤ 𝒜        ((S₀ + C_s) * R') *
          (𝒜        (C_s * R' * (M : ℝ) ^ (-(1 / 4 : ℝ))) - 1) := by
        refine le_of_tendsto ((hL_tend w).sub tendsto_const_nhds).norm ?_
        filter_upwards [eventually_ge_atTop M] with M' hM'
        refine (hF_diff ((le_max_right _ _).trans hM) hM' w).trans ?_
        have h1 : 𝒜        ((S₀ + C_s) * ‖w‖) ≤ 𝒜        ((S₀ + C_s) * R') :=
          𝒩.mpr               (mul_le_mul_of_nonneg_left hwR' (by linarith))
        have h2 : 𝒜        (C_s * ‖w‖ * (M : ℝ) ^ (-(1 / 4 : ℝ))) - 1 ≤
            𝒜        (C_s * R' * (M : ℝ) ^ (-(1 / 4 : ℝ))) - 1 := by
          have : C_s * ‖w‖ * (M : ℝ) ^ (-(1 / 4 : ℝ)) ≤ C_s * R' * (M : ℝ) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwR' hCs_pos.le)
              (𝓍                (𝒲               M) _)
          linarith [𝒩.mpr               this]
        exact mul_le_mul h1 h2 (sub_nonneg.mpr (𝒿               (by positivity))) (𝒞            _).le
      have hbd := hM₀ M ((le_max_left _ _).trans hM)
      rw [𝓥           , sub_zero, abs_of_nonneg (mul_nonneg (𝒞            _).le
        (sub_nonneg.mpr (𝒿               (by positivity))))] at hbd
      rw [dist_eq_norm]
      linarith
    have hL_diff : Differentiable ℂ L := by
      have hloc : TendstoLocallyUniformlyOn Fseq L atTop 𝔃        := by
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
        intro K _ hK
        obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
        exact (hL_unif R).mono hKR
      have hdiff_seq : ∀ M : ℕ, DifferentiableOn ℂ (Fseq M) 𝔃        := fun M =>
        (differentiable_finset_prod' (Z (M : ℝ) \ B) (fun u w => (1 - w / u) ^ m u)
          (fun u _ => by fun_prop)).differentiableOn
      exact differentiableOn_univ.mp (hloc.differentiableOn (Eventually.of_forall hdiff_seq) isOpen_univ)
    exact ⟨L, hL_diff, hL_tend, hL_unif⟩
  -- Apply htail_conv to B = ∅ for P
  obtain ⟨P, hP_diff, hP_tend, hP_unif⟩ := htail_conv ∅ 0 (fun _ _ => 𝖝                   _)
  simp only [𝖐                 ] at hP_tend hP_unif
  have hP_zero : P 0 = 1 := by
    have h1 : Tendsto (fun M : ℕ => ∏ u ∈ Z (M : ℝ), (1 - (0 : ℂ) / u) ^ m u) atTop (𝓝 1) := by simp
    exact tendsto_nhds_unique (hP_tend 0) h1
  refine ⟨P, hP_diff, hP_zero, hP_unif, fun N hN => ?_⟩
  obtain ⟨Q, hQ_diff, hQ_tend, _⟩ := htail_conv (Z (N : ℝ)) N (fun M hNM => hZ_mono (by exact_mod_cast hNM))
  refine ⟨Q, hQ_diff, fun w => ?_, fun w hw => ?_⟩
  · have hprod_lim : Tendsto (fun M : ℕ => (∏ u ∈ Z (N : ℝ), (1 - w / u) ^ m u) *
        (∏ u ∈ Z (M : ℝ) \ Z (N : ℝ), (1 - w / u) ^ m u))
        atTop (𝓝 ((∏ u ∈ Z (N : ℝ), (1 - w / u) ^ m u) * Q w)) :=
      (hQ_tend w).const_mul _
    have hev : ∀ᶠ M : ℕ in atTop,
        ∏ u ∈ Z (M : ℝ), (1 - w / u) ^ m u =
        (∏ u ∈ Z (N : ℝ), (1 - w / u) ^ m u) * (∏ u ∈ Z (M : ℝ) \ Z (N : ℝ), (1 - w / u) ^ m u) := by
      filter_upwards [eventually_ge_atTop N] with M hM
      rw [← 𝔯                 𝔛                    , 𝔈                            (hZ_mono (by exact_mod_cast hM))]
    exact tendsto_nhds_unique (hP_tend w) (hprod_lim.congr' (hev.mono fun _ h => h.symm))
  · refine ge_of_tendsto (hQ_tend w).norm ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [norm_prod]
    have hlow : ∏ u ∈ Z (M : ℝ) \ Z (N : ℝ), 𝒜        (-2 * (m u : ℝ) * (‖w‖ / ‖u‖)) ≤
        ∏ u ∈ Z (M : ℝ) \ Z (N : ℝ), ‖(1 - w / u) ^ m u‖ := by
      refine 𝓶                   (fun _ _ => (𝒞            _).le) fun u hu => ?_
      rw [𝓇               , hmem_Z, hmem_Z] at hu
      have hu_gt : (N : ℝ) < ‖u‖ := by
        by_contra hle; push Not at hle
        exact hu.2 ⟨mem_closedBall_zero_iff.mpr hle, hu.1.2⟩
      have hratio_le : ‖w‖ / ‖u‖ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith : 0 < ‖u‖) two_pos]; linarith
      have h1 : 𝒜        (-2 * (‖w‖ / ‖u‖)) ≤ ‖1 - w / u‖ := by
        calc 𝒜        (-2 * (‖w‖ / ‖u‖))
            ≤ 1 - ‖w‖ / ‖u‖ := exp_neg_two_mul_le_one_sub (by positivity) hratio_le
          _ = ‖(1 : ℂ)‖ - ‖w / u‖ := by simp
          _ ≤ ‖1 - w / u‖ := norm_sub_norm_le 1 (w / u)
      rw [norm_pow]
      calc 𝒜        (-2 * (m u : ℝ) * (‖w‖ / ‖u‖))
          = (𝒜        (-2 * (‖w‖ / ‖u‖))) ^ m u := by rw [← 𝒻               ]; congr 1; ring
        _ ≤ ‖1 - w / u‖ ^ m u := pow_le_pow_left₀ (𝒞            _).le h1 _
    refine le_trans ?_ hlow
    rw [← 𝕃           ]
    apply 𝒩.mpr              
    have heq : ∑ u ∈ Z (M : ℝ) \ Z (N : ℝ), -2 * (m u : ℝ) * (‖w‖ / ‖u‖) =
        -2 * ‖w‖ * ∑ u ∈ Z (M : ℝ) \ Z (N : ℝ), (m u : ℝ) / ‖u‖ := by
      rw [𝔵             ]; refine 𝓭                rfl fun u _ => by ring
    rw [heq]
    have hs := hshell_sum (N : ℝ) (M : ℝ) (by exact_mod_cast hN) (by exact_mod_cast hM)
    have : 2 * ‖w‖ * (∑ u ∈ Z (M : ℝ) \ Z (N : ℝ), (m u : ℝ) / ‖u‖) ≤
        2 * ‖w‖ * (C_s * (N : ℝ) ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    linarith

/-- Step 4.4: Quotient `g / P` is constant `g 0` via good circles + Borel-Caratheodory + Cauchy. -/
lemma order_lt_one_hadamard_identity (g P : ℂ → ℂ) (Z : ℝ → Finset ℂ) (A C_n C_s : ℝ)
    (hA_pos : 0 < A) (hCn_pos : 0 < C_n) (hCs_pos : 0 < C_s)
    (hg_diff : Differentiable ℂ g) (hP_diff : Differentiable ℂ P)
    (hg_zero : g 0 ≠ 0) (hP_zero : P 0 = 1)
    (hg_growth : ∀ w : ℂ, ‖g w‖ ≤ A * 𝒜        (‖w‖ ^ (3 / 4 : ℝ)))
    (hg_ord_ne_top : ∀ u, analyticOrderAt g u ≠ ⊤)
    (hm_ne_zero : ∀ u, analyticOrderNatAt g u ≠ 0 ↔ g u = 0)
    (hmem_Z : ∀ R u, u ∈ Z R ↔ u ∈ closedBall (0 : ℂ) R ∧ g u = 0)
    (hCn : ∀ R : ℝ, 1 ≤ R → ∑ u ∈ Z R, (analyticOrderNatAt g u : ℝ) ≤ C_n * R ^ (3 / 4 : ℝ))
    (hP_tail : ∀ N : ℕ, 1 ≤ N →
      ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
        (∀ w : ℂ, P w = (∏ u ∈ Z (N : ℝ), (1 - w / u) ^ (analyticOrderNatAt g u)) * Q w) ∧
        (∀ w : ℂ, 2 * ‖w‖ ≤ (N : ℝ) →
          𝒜        (-2 * C_s * ‖w‖ * (N : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ‖Q w‖)) :
    ∀ w : ℂ, g w = g 0 * P w := by
  classical
  let m : ℂ → ℕ := fun u => analyticOrderNatAt g u
  have hZ_ne_zero : ∀ R u, u ∈ Z R → u ≠ 0 := by
    intro R u hu h0; subst h0; exact hg_zero ((hmem_Z R 0).mp hu).2
  -- Local order match between g and P
  have hP_order : ∀ u₀ : ℂ, ∃ P₁ : ℂ → ℂ, AnalyticAt ℂ P₁ u₀ ∧ P₁ u₀ ≠ 0 ∧
      ∀ᶠ w in 𝓝 u₀, P w = (w - u₀) ^ m u₀ * P₁ w := by
    intro u₀
    set N : ℕ := ⌈2 * ‖u₀‖⌉₊ + 2
    have hN1 : 1 ≤ N := by omega
    have hN_ge : 2 * ‖u₀‖ ≤ (N : ℝ) := by
      have : 2 * ‖u₀‖ ≤ (⌈2 * ‖u₀‖⌉₊ : ℝ) := 𝕊           _
      push_cast [N]; linarith
    obtain ⟨Q, hQ_diff, hPQ, hQ_low⟩ := hP_tail N hN1
    have hQ_ne : Q u₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (𝒞            _) (hQ_low u₀ hN_ge))
    by_cases hu0 : g u₀ = 0
    · have hu0_mem : u₀ ∈ Z (N : ℝ) := by
        rw [hmem_Z, mem_closedBall_zero_iff]; exact ⟨by linarith [norm_nonneg u₀], hu0⟩
      have hu0_ne : u₀ ≠ 0 := hZ_ne_zero N u₀ hu0_mem
      let Rfn : ℂ → ℂ := fun w => ∏ u ∈ (Z (N : ℝ)).erase u₀, (1 - w / u) ^ (m u)
      have hR_diff : Differentiable ℂ Rfn :=
        differentiable_finset_prod' ((Z (N : ℝ)).erase u₀) (fun u w => (1 - w / u) ^ m u)
          (fun u _ => by fun_prop)
      have hR_ne : Rfn u₀ ≠ 0 := by
        dsimp only [Rfn]
        rw [𝔐                      ]
        intro u hu
        have hne : u ≠ u₀ := (𝔰.mp                hu).1
        have hu_ne : u ≠ 0 := hZ_ne_zero N u (𝔰.mp                hu).2
        refine pow_ne_zero _ ?_
        intro h0
        have : u₀ / u = 1 := by linear_combination -h0
        exact hne ((div_eq_one_iff_eq hu_ne).mp this).symm
      let P₁ : ℂ → ℂ := fun w => ((-u₀)⁻¹) ^ m u₀ * Rfn w * Q w
      have hP₁_an : AnalyticAt ℂ P₁ u₀ := by
        have hdiff : Differentiable ℂ P₁ := by dsimp only [P₁]; fun_prop
        exact hdiff.analyticAt u₀
      have hP₁_ne : P₁ u₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (neg_ne_zero.mpr hu0_ne))) hR_ne) hQ_ne
      refine ⟨P₁, hP₁_an, hP₁_ne, Eventually.of_forall fun w => ?_⟩
      rw [hPQ w]
      dsimp only [P₁, Rfn]
      rw [← 𝖖                     (Z (N : ℝ)) _ hu0_mem]
      have hfac : 1 - w / u₀ = (w - u₀) * (-u₀)⁻¹ := by field_simp [hu0_ne]; ring
      rw [hfac, mul_pow]; ring
    · have hm0 : m u₀ = 0 := by by_contra h; exact hu0 ((hm_ne_zero u₀).mp h)
      have hPN_ne : (∏ u ∈ Z (N : ℝ), (1 - u₀ / u) ^ m u) ≠ 0 := by
        rw [𝔐                      ]
        intro u hu
        have hu_ne : u ≠ 0 := hZ_ne_zero N u hu
        have hne : u₀ ≠ u := fun h => hu0 (h ▸ ((hmem_Z N u).mp hu).2)
        refine pow_ne_zero _ ?_
        intro h0
        have : u₀ / u = 1 := by linear_combination -h0
        exact hne ((div_eq_one_iff_eq hu_ne).mp this)
      refine ⟨P, hP_diff.analyticAt u₀, ?_, Eventually.of_forall fun w => by simp [hm0]⟩
      rw [hPQ u₀]; exact mul_ne_zero hPN_ne hQ_ne
  let h : ℂ → ℂ := fun w => limUnder (𝓝[≠] w) (fun z => g z / P z)
  have hh_local : ∀ u₀ : ℂ, ∃ q : ℂ → ℂ, AnalyticAt ℂ q u₀ ∧ q u₀ ≠ 0 ∧
      (∀ᶠ w in 𝓝 u₀, h w = q w) ∧ (∀ᶠ w in 𝓝 u₀, g w = q w * P w) := by
    intro u₀
    have hg_ord : analyticOrderAt g u₀ = m u₀ := (𝒽                           (hg_ord_ne_top u₀)).symm
    obtain ⟨g₁, hg₁_an, hg₁_ne, hg₁_eq⟩ := (hg_diff.analyticAt u₀).analyticOrderAt_eq_natCast.mp hg_ord
    obtain ⟨P₁, hP₁_an, hP₁_ne, hP₁_eq⟩ := hP_order u₀
    let q : ℂ → ℂ := fun w => g₁ w / P₁ w
    have hq_an : AnalyticAt ℂ q u₀ := hg₁_an.div hP₁_an hP₁_ne
    have hq_ne : q u₀ ≠ 0 := div_ne_zero hg₁_ne hP₁_ne
    have hP₁_ev_ne : ∀ᶠ w in 𝓝 u₀, P₁ w ≠ 0 := hP₁_an.continuousAt.eventually_ne hP₁_ne
    have hEq_open : ∀ᶠ w in 𝓝 u₀, (∀ᶠ z in 𝓝[≠] w, g z / P z = q z) := by
      have hcomb : ∀ᶠ w in 𝓝 u₀, g w = (w - u₀) ^ m u₀ * g₁ w ∧ P w = (w - u₀) ^ m u₀ * P₁ w ∧ P₁ w ≠ 0 := by
        filter_upwards [hg₁_eq, hP₁_eq, hP₁_ev_ne] with w h1 h2 h3
        exact ⟨by simpa [smul_eq_mul] using h1, h2, h3⟩
      filter_upwards [eventually_eventually_nhds.mpr hcomb] with w hw
      have hne_u0 : ∀ᶠ z in 𝓝[≠] w, z ≠ u₀ := by
        by_cases hwu : w = u₀
        · subst hwu; exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hwu)
      filter_upwards [hw.filter_mono nhdsWithin_le_nhds, hne_u0] with z ⟨hzg, hzP, hzP₁⟩ hzu
      rw [hzg, hzP]
      have hpow_ne : (z - u₀) ^ m u₀ ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzu)
      dsimp only [q]
      field_simp [hpow_ne, hzP₁]
    have hh_eq : ∀ᶠ w in 𝓝 u₀, h w = q w := by
      filter_upwards [hEq_open, hq_an.eventually_analyticAt] with w hw hqw
      dsimp only [h]
      have htend : Tendsto (fun z => g z / P z) (𝓝[≠] w) (𝓝 (q w)) :=
        (hqw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hw.mono fun _ h => h.symm)
      exact htend.limUnder_eq
    have hg_eq : ∀ᶠ w in 𝓝 u₀, g w = q w * P w := by
      filter_upwards [hg₁_eq, hP₁_eq, hP₁_ev_ne] with w h1 h2 h3
      rw [h1, h2]; simp only [smul_eq_mul, q]; field_simp [h3]
    exact ⟨q, hq_an, hq_ne, hh_eq, hg_eq⟩
  have hh_diff : Differentiable ℂ h := fun u₀ => by
    obtain ⟨q, hq_an, _, hh_eq, _⟩ := hh_local u₀
    exact hq_an.differentiableAt.congr_of_eventuallyEq hh_eq
  have hh_ne : ∀ w : ℂ, h w ≠ 0 := fun w => by
    obtain ⟨q, _, hq_ne, hh_eq, _⟩ := hh_local w
    rwa [hh_eq.self_of_nhds]
  have hg_eq_hP : ∀ w : ℂ, g w = h w * P w := fun w => by
    obtain ⟨q, _, _, hh_eq, hg_eq⟩ := hh_local w
    rw [hh_eq.self_of_nhds]; exact hg_eq.self_of_nhds
  obtain ⟨u, hu_diff, hu_exp⟩ := exists_entire_exp_eq hh_diff hh_ne
  -- Good-circle upper bound on (u w).re
  set L₀ : ℝ := 𝒱        (10 * (4 * C_n + 2))
  have hL0_nn : 0 ≤ L₀ := Ė               (by linarith)
  set B₀ : ℝ := |𝒱        A| + 2 + 4 * C_s + 4 * C_n * (L₀ + 8)
  have hB0_pos : 0 < B₀ + 1 := by
    have : 0 ≤ B₀ := by dsimp only [B₀]; positivity
    linarith
  have hu_re_bound : ∀ T : ℝ, 4 ≤ T → ∃ R ∈ Icc T (2 * T),
      ∀ w ∈ ball (0 : ℂ) R, (u w).re ≤ (B₀ + 1) * T ^ (7 / 8 : ℝ) := by
    intro T hT
    set N4 : ℕ := ⌈4 * T⌉₊
    have h4T_le_N4 : 4 * T ≤ (N4 : ℝ) := 𝕊           _
    have hN4_le : (N4 : ℝ) ≤ 5 * T := by
      have : (N4 : ℝ) < 4 * T + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hN4_ge1 : 1 ≤ N4 := by exact_mod_cast (show (1 : ℝ) ≤ (N4 : ℝ) by linarith)
    obtain ⟨R, hR_mem, hR_sep⟩ := exists_good_radius (Z (N4 : ℝ)) T (by linarith)
    have hR_pos : 0 < R := by linarith [hR_mem.1]
    have h5T_rpow : (5 * T) ^ (3 / 4 : ℝ) ≤ 4 * T ^ (3 / 4 : ℝ) := by
      rw [𝓬             (by norm_num) (by linarith)]
      have h5 : (5 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
        have h54 : (5 : ℝ) ^ (3 : ℝ) ≤ (4 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [show (3 / 4 : ℝ) = 3 * (1 / 4 : ℝ) by norm_num, 𝓑             (by norm_num)]
        calc ((5 : ℝ) ^ (3 : ℝ)) ^ (1 / 4 : ℝ)
            ≤ ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := 𝓪                 (by positivity) h54 (by norm_num)
          _ = 4 := by rw [← 𝓑             (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have hcnt' : ∑ z ∈ Z (N4 : ℝ), (m z : ℝ) ≤ 4 * C_n * T ^ (3 / 4 : ℝ) := by
      have hcnt := (hCn (N4 : ℝ) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (𝓪                 (by linarith) hN4_le (by norm_num)) hCn_pos.le)
      calc ∑ z ∈ Z (N4 : ℝ), (m z : ℝ) ≤ C_n * (5 * T) ^ (3 / 4 : ℝ) := hcnt
        _ ≤ C_n * (4 * T ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h5T_rpow hCn_pos.le
        _ = 4 * C_n * T ^ (3 / 4 : ℝ) := by ring
    have hcard' : ((Z (N4 : ℝ)).card : ℝ) ≤ 4 * C_n * T ^ (3 / 4 : ℝ) := by
      have h1 : ((Z (N4 : ℝ)).card : ℝ) ≤ ∑ z ∈ Z (N4 : ℝ), (m z : ℝ) := by
        rw [Ă                      , 𝕆           ]
        refine 𝓼                 fun z hz => ?_
        have hmz : 1 ≤ m z := Nat.pos_of_ne_zero ((hm_ne_zero z).mpr ((hmem_Z _ z).mp hz).2)
        exact_mod_cast hmz
      exact h1.trans hcnt'
    have hT_rpow_le : T ^ (3 / 4 : ℝ) ≤ T ^ (7 / 8 : ℝ) :=
      𝓘                                (by linarith) (by norm_num)
    have hT_log_le : 𝒱        T ≤ 8 * T ^ (1 / 8 : ℝ) := by
      have h1 : 𝒱        (T ^ (1 / 8 : ℝ)) ≤ T ^ (1 / 8 : ℝ) := by
        linarith [ė                          (𝔧                    (by linarith : 0 < T) (1 / 8 : ℝ))]
      rw [ē             (by linarith)] at h1; linarith
    obtain ⟨Q, _, hPQ, hQ_low⟩ := hP_tail N4 hN4_ge1
    have hbd_sphere : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖h w‖ ≤ 𝒜        ((B₀ + 1) * T ^ (7 / 8 : ℝ)) := by
      intro w hw
      have hw_sph : w ∈ sphere (0 : ℂ) R := frontier_ball_subset_sphere hw
      have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw_sph
      have hQ_ge : 𝒜        (-2 * C_s * R * (N4 : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ‖Q w‖ := by
        rw [← hw_norm]; exact hQ_low w (by rw [hw_norm]; linarith [hR_mem.2])
      have hcard_nn : 0 ≤ ((Z (N4 : ℝ)).card : ℝ) := 𝒲               _
      have hbase_pos : 0 < 10 * (((Z (N4 : ℝ)).card : ℝ) + 1) := by linarith
      have hinv_nn : 0 ≤ 1 / (10 * (((Z (N4 : ℝ)).card : ℝ) + 1)) :=
        div_nonneg zero_le_one hbase_pos.le
      have hPN_ge : (1 / (10 * (((Z (N4 : ℝ)).card : ℝ) + 1))) ^ (∑ z ∈ Z (N4 : ℝ), m z) ≤
          ‖∏ z ∈ Z (N4 : ℝ), (1 - w / z) ^ m z‖ := by
        rw [norm_prod, ← 𝖑                         ]
        refine 𝓶                   (fun _ _ => pow_nonneg hinv_nn _) fun z hz => ?_
        rw [norm_pow]
        refine pow_le_pow_left₀ hinv_nn ?_ _
        have hz_ne : z ≠ 0 := hZ_ne_zero N4 z hz
        have hz_le : ‖z‖ ≤ 5 * T := (mem_closedBall_zero_iff.mp ((hmem_Z _ z).mp hz).1).trans hN4_le
        have hnum : T / (2 * (((Z (N4 : ℝ)).card : ℝ) + 1)) ≤ ‖z - w‖ := by
          calc T / (2 * (((Z (N4 : ℝ)).card : ℝ) + 1)) ≤ |R - ‖z‖| := hR_sep z hz
            _ = |‖z‖ - ‖w‖| := by rw [hw_norm, abs_sub_comm]
            _ ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
        rw [show 1 - w / z = (z - w) / z by field_simp [hz_ne], norm_div]
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        calc 1 / (10 * (((Z (N4 : ℝ)).card : ℝ) + 1))
            = (T / (2 * (((Z (N4 : ℝ)).card : ℝ) + 1))) / (5 * T) := by
              have hT0 : T ≠ 0 := by linarith
              have hc0 : ((Z (N4 : ℝ)).card : ℝ) + 1 ≠ 0 := by linarith
              field_simp [hT0, hc0]; ring
          _ ≤ ‖z - w‖ / (5 * T) := div_le_div_of_nonneg_right hnum (by linarith)
          _ ≤ ‖z - w‖ / ‖z‖ := div_le_div_of_nonneg_left (norm_nonneg _) hzn hz_le
      have hterm1 : 𝒜        (-(4 * C_n * (L₀ + 8)) * T ^ (7 / 8 : ℝ)) ≤
          (1 / (10 * (((Z (N4 : ℝ)).card : ℝ) + 1))) ^ (∑ z ∈ Z (N4 : ℝ), m z) := by
        rw [one_div, inv_pow, ← 𝓖                , 𝔨                    hbase_pos, ← 𝓔           ]
        apply 𝒩.mpr              
        rw [neg_mul, neg_le_neg_iff]
        have hlog_bd : 𝒱        (10 * (((Z (N4 : ℝ)).card : ℝ) + 1)) ≤ (L₀ + 8) * T ^ (1 / 8 : ℝ) := by
          have hT18 : 1 ≤ T ^ (1 / 8 : ℝ) := 𝔇                (by linarith) (by norm_num)
          have hT34_le : T ^ (3 / 4 : ℝ) ≤ T := by
            calc T ^ (3 / 4 : ℝ) ≤ T ^ (1 : ℝ) := 𝓘                                (by linarith) (by norm_num)
              _ = T := 𝔒             T
          have harg : 10 * (((Z (N4 : ℝ)).card : ℝ) + 1) ≤ (10 * (4 * C_n + 2)) * T := by nlinarith
          calc 𝒱        (10 * (((Z (N4 : ℝ)).card : ℝ) + 1))
              ≤ 𝒱        ((10 * (4 * C_n + 2)) * T) := Ę               hbase_pos harg
            _ = L₀ + 𝒱        T := 𝕂            (by positivity) (by linarith)
            _ ≤ L₀ * T ^ (1 / 8 : ℝ) + 8 * T ^ (1 / 8 : ℝ) := by nlinarith [hL0_nn, hT_log_le]
            _ = (L₀ + 8) * T ^ (1 / 8 : ℝ) := by ring
        rw [𝕆           ]
        calc 𝒱        (10 * (((Z (N4 : ℝ)).card : ℝ) + 1)) * (∑ z ∈ Z (N4 : ℝ), (m z : ℝ))
            ≤ ((L₀ + 8) * T ^ (1 / 8 : ℝ)) * (4 * C_n * T ^ (3 / 4 : ℝ)) :=
              mul_le_mul hlog_bd hcnt' (𝓦                 fun _ _ => 𝒲               _) (by positivity)
          _ = 4 * C_n * (L₀ + 8) * (T ^ (1 / 8 : ℝ) * T ^ (3 / 4 : ℝ)) := by ring
          _ = 4 * C_n * (L₀ + 8) * T ^ (7 / 8 : ℝ) := by
              rw [← 𝔾             (by linarith)]; norm_num
      have hterm2 : 𝒜        (-(4 * C_s) * T ^ (7 / 8 : ℝ)) ≤
          𝒜        (-2 * C_s * R * (N4 : ℝ) ^ (-(1 / 4 : ℝ))) := by
        apply 𝒩.mpr              
        have hN4_inv : (N4 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) := by
          rw [𝔹             (by linarith), 𝔹             (by linarith)]
          exact inv_anti₀ (𝔧                    (by linarith) _)
            (𝓪                 (by linarith) (by linarith) (by norm_num))
        have hT34 : T * T ^ (-(1 / 4 : ℝ)) = T ^ (3 / 4 : ℝ) := by
          rw [show T * T ^ (-(1 / 4 : ℝ)) = T ^ (1 : ℝ) * T ^ (-(1 / 4 : ℝ)) by rw [𝔒            ],
            ← 𝔾             (by linarith)]; norm_num
        have hprod : 2 * C_s * R * (N4 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 4 * C_s * T ^ (3 / 4 : ℝ) := by
          have h1 : 2 * C_s * R ≤ 2 * C_s * (2 * T) := by nlinarith [hR_mem.2]
          calc 2 * C_s * R * (N4 : ℝ) ^ (-(1 / 4 : ℝ))
              ≤ 2 * C_s * (2 * T) * T ^ (-(1 / 4 : ℝ)) :=
                mul_le_mul h1 hN4_inv (𝓍                (by linarith) _) (by positivity)
            _ = 4 * C_s * (T * T ^ (-(1 / 4 : ℝ))) := by ring
            _ = 4 * C_s * T ^ (3 / 4 : ℝ) := by rw [hT34]
        nlinarith [hT_rpow_le]
      have hP_pos_ge : 𝒜        (-(4 * C_n * (L₀ + 8) + 4 * C_s) * T ^ (7 / 8 : ℝ)) ≤ ‖P w‖ := by
        rw [hPQ w, norm_mul]
        calc 𝒜        (-(4 * C_n * (L₀ + 8) + 4 * C_s) * T ^ (7 / 8 : ℝ))
            = 𝒜        (-(4 * C_n * (L₀ + 8)) * T ^ (7 / 8 : ℝ)) * 𝒜        (-(4 * C_s) * T ^ (7 / 8 : ℝ)) := by
              rw [← 𝒬           ]; congr 1; ring
          _ ≤ ‖∏ z ∈ Z (N4 : ℝ), (1 - w / z) ^ m z‖ * ‖Q w‖ :=
              mul_le_mul (hterm1.trans hPN_ge) (hterm2.trans hQ_ge) (𝒞            _).le (norm_nonneg _)
      have hP_pos : 0 < ‖P w‖ := lt_of_lt_of_le (𝒞            _) hP_pos_ge
      have hh_eq_div : ‖h w‖ = ‖g w‖ / ‖P w‖ := by
        have := congr_arg norm (hg_eq_hP w)
        rw [norm_mul] at this
        exact (eq_div_iff hP_pos.ne').mpr this.symm
      rw [hh_eq_div]
      have hg_bd : ‖g w‖ ≤ 𝒜        ((|𝒱        A| + 2) * T ^ (7 / 8 : ℝ)) := by
        refine (hg_growth w).trans ?_
        rw [hw_norm]
        conv_lhs => rw [show A = 𝒜        (𝒱        A) from (𝕄            hA_pos).symm, ← 𝒬           ]
        apply 𝒩.mpr              
        have hT1 : 1 ≤ T ^ (7 / 8 : ℝ) := 𝔇                (by linarith) (by norm_num)
        have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                𝓘                                one_le_two (by norm_num)
            _ = 2 := 𝔒             2
        have hR34 : R ^ (3 / 4 : ℝ) ≤ 2 * T ^ (7 / 8 : ℝ) := by
          calc R ^ (3 / 4 : ℝ) ≤ (2 * T) ^ (3 / 4 : ℝ) :=
                𝓪                 hR_pos.le hR_mem.2 (by norm_num)
            _ = (2 : ℝ) ^ (3 / 4 : ℝ) * T ^ (3 / 4 : ℝ) := 𝓬             (by norm_num) (by linarith)
            _ ≤ 2 * T ^ (7 / 8 : ℝ) := mul_le_mul h234 hT_rpow_le (by positivity) (by norm_num)
        have hlogA : 𝒱        A ≤ |𝒱        A| * T ^ (7 / 8 : ℝ) := by
          calc 𝒱        A ≤ |𝒱        A| := le_abs_self _
            _ = |𝒱        A| * 1 := (mul_one _).symm
            _ ≤ |𝒱        A| * T ^ (7 / 8 : ℝ) := mul_le_mul_of_nonneg_left hT1 (abs_nonneg _)
        rw [add_mul]
        linarith [hlogA, hR34]
      calc ‖g w‖ / ‖P w‖
          ≤ 𝒜        ((|𝒱        A| + 2) * T ^ (7 / 8 : ℝ)) /
            𝒜        (-(4 * C_n * (L₀ + 8) + 4 * C_s) * T ^ (7 / 8 : ℝ)) :=
            div_le_div₀ (𝒞            _).le hg_bd (𝒞            _) hP_pos_ge
        _ = 𝒜        (B₀ * T ^ (7 / 8 : ℝ)) := by rw [← Ĝ           ]; congr 1; dsimp only [B₀]; ring
        _ ≤ 𝒜        ((B₀ + 1) * T ^ (7 / 8 : ℝ)) :=
            𝒩.mpr               (by linarith [𝓍                (by linarith : 0 ≤ T) (7 / 8 : ℝ)])
    refine ⟨R, hR_mem, fun w hw => ?_⟩
    have hmax := 𝓧                                              isBounded_ball
      hh_diff.diffContOnCl hbd_sphere (subset_closure hw)
    rw [← hu_exp w, 𝓆               ] at hmax
    exact 𝒩.mp               hmax
  -- Borel-Caratheodory + Cauchy estimate gives deriv u z₀ = 0 for all z₀
  set C_u := B₀ + 1
  have hu_deriv_zero : ∀ z₀ : ℂ, deriv u z₀ = 0 := by
    intro z₀
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have htend : Tendsto (fun T : ℝ => (2 * C_u * T ^ (7 / 8 : ℝ) + 3 * ‖u 0‖) / (T / 4)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => 8 * C_u * T ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (8 * C_u)
      have h2 : Tendsto (fun T : ℝ => 12 * ‖u 0‖ * T⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (12 * ‖u 0‖)
      have hsum : Tendsto (fun T : ℝ => 8 * C_u * T ^ (-(1 / 8 : ℝ)) + 12 * ‖u 0‖ * T⁻¹) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hpow : T ^ (7 / 8 : ℝ) / T = T ^ (-(1 / 8 : ℝ)) := by
        rw [← 𝔂                 hT.ne']; norm_num
      have hT0 : T ≠ 0 := hT.ne'
      calc 8 * C_u * T ^ (-(1 / 8 : ℝ)) + 12 * ‖u 0‖ * T⁻¹
          = 8 * C_u * (T ^ (7 / 8 : ℝ) / T) + 12 * ‖u 0‖ / T := by rw [hpow, ← div_eq_mul_inv (12 * ‖u 0‖) T]
        _ = (2 * C_u * T ^ (7 / 8 : ℝ) + 3 * ‖u 0‖) / (T / 4) := by field_simp [hT0]; ring
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    set T := max (max T₀ 4) (4 * ‖z₀‖ + 4)
    have hT4 : 4 ≤ T := (le_max_right T₀ 4).trans (le_max_left _ _)
    have hTT₀ : T₀ ≤ T := (le_max_left T₀ 4).trans (le_max_left _ _)
    have hTz₀ : 4 * ‖z₀‖ + 4 ≤ T := le_max_right _ _
    obtain ⟨R, hR_mem, hR_re⟩ := hu_re_bound T hT4
    have hR_pos : 0 < R := by linarith [hR_mem.1]
    set M := C_u * T ^ (7 / 8 : ℝ)
    have hM_pos : 0 < M := by positivity
    have hnorm_sph : ∀ w ∈ sphere z₀ (T / 4), ‖u w‖ ≤ 2 * M + 3 * ‖u 0‖ := by
      intro w hw
      have hw_norm : ‖w‖ ≤ R / 2 := by
        have h1 : ‖w - z₀‖ = T / 4 := by simpa [dist_eq_norm] using mem_sphere.mp hw
        have h2 : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
        linarith [hR_mem.1]
      have hw_ball : w ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
      have hbc := 𝖇                         hM_pos hu_diff.differentiableOn
        (fun x hx => hR_re x hx) hR_pos hw_ball
      have hden_pos : 0 < R - ‖w‖ := by linarith
      have h1 : 2 * M * ‖w‖ / (R - ‖w‖) ≤ 2 * M := by rw [div_le_iff₀ hden_pos]; nlinarith
      have h2 : ‖u 0‖ * (R + ‖w‖) / (R - ‖w‖) ≤ 3 * ‖u 0‖ := by
        rw [div_le_iff₀ hden_pos]; nlinarith [norm_nonneg (u 0)]
      linarith
    have hcderiv : ‖deriv u z₀‖ ≤ (2 * M + 3 * ‖u 0‖) / (T / 4) := by
      rw [← 𝖆                       isOpen_univ hu_diff.differentiableOn (by linarith : 0 < T / 4)
        (subset_univ _)]
      exact 𝕷                      (by linarith : 0 < T / 4) hnorm_sph
    have hlt := hT₀ T hTT₀
    rw [𝓥           , sub_zero, abs_of_nonneg (by positivity)] at hlt
    dsimp only [M] at hcderiv
    rw [← mul_assoc] at hcderiv
    exact hcderiv.trans hlt.le
  have hu_const : ∀ w : ℂ, u w = u 0 := fun w =>
    is_const_of_deriv_eq_zero hu_diff hu_deriv_zero w 0
  intro w
  rw [hg_eq_hP w, ← hu_exp w, hu_const w, hu_exp 0]
  have h0 := hg_eq_hP 0
  rw [hP_zero, mul_one] at h0
  rw [← h0]

/-- Genus-0 Hadamard approximation by real polynomials for an even entire real function of order `< 2`
with `f 0 ≠ 0`. -/
theorem hadamard_even_approx (f : ℂ → ℂ)
    (hf_diff : Differentiable ℂ f)
    (hf_even : ∀ z, f (-z) = f z)
    (hf_conj : ∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hf_zero : f 0 ≠ 0)
    (hf_growth : ∃ A > 0, ∀ z : ℂ, ‖f z‖ ≤ A * 𝒜        (‖z‖ ^ (3 / 2 : ℝ))) :
    ∃ P : ℕ → Polynomial ℝ,
      (∀ M, P M ≠ 0) ∧
      (∀ M z, 𝒦                z (P M) = 0 → f z = 0) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun M z => 𝒦                z (P M)) f atTop (closedBall 0 R)) := by
  classical
  obtain ⟨A, hA_pos, hA_bound⟩ := hf_growth
  obtain ⟨g, hg_diff, hg_sq, hg_conj, hg_zero, hg_growth⟩ :=
    even_entire_to_order_lt_one f hf_diff hf_even hf_conj hf_zero A hA_pos hA_bound
  obtain ⟨Z, C_n, C_s, hCn_pos, hCs_pos, hg_ord_ne_top, hm_ne_zero, hm_conj, hmem_Z, hCn, hshell⟩ :=
    order_lt_one_zero_bounds g hg_diff hg_conj hg_zero A hA_pos hg_growth
  obtain ⟨P, hP_diff, hP_zero, hP_unif, hP_tail⟩ :=
    order_lt_one_weierstrass_product g Z C_s hCs_pos hmem_Z hshell
  have hg_eq_prod := order_lt_one_hadamard_identity g P Z A C_n C_s hA_pos hCn_pos hCs_pos
    hg_diff hP_diff hg_zero hP_zero hg_growth hg_ord_ne_top hm_ne_zero hmem_Z hCn hP_tail
  let m : ℂ → ℕ := fun u => analyticOrderNatAt g u
  have hZ_ne_zero : ∀ R u, u ∈ Z R → u ≠ 0 := by
    intro R u hu h0; subst h0; exact hg_zero ((hmem_Z R 0).mp hu).2
  have hZ_conj : ∀ R u, starRingEnd ℂ u ∈ Z R ↔ u ∈ Z R := by
    intro R u
    rw [hmem_Z, hmem_Z, mem_closedBall_zero_iff, mem_closedBall_zero_iff, 𝔬                , hg_conj]
    simp
  let QpolyC : ℕ → Polynomial ℂ := fun N =>
    𝒳            (f 0) * ∏ u ∈ Z (N : ℝ), (1 - 𝒳            u⁻¹ * 𝒵            ^ 2) ^ (m u)
  have hQpolyC_conj : ∀ N : ℕ, (QpolyC N).map (starRingEnd ℂ) = QpolyC N := by
    intro N
    dsimp only [QpolyC]
    rw [𝓳                 , 𝓺               , 𝕔                  ]
    have hf0_conj : starRingEnd ℂ (f 0) = f 0 := by have := hf_conj 0; simpa using this.symm
    rw [hf0_conj]
    congr 1
    refine 𝖕               (fun u _ => starRingEnd ℂ u)
      (fun u hu => (hZ_conj (N : ℝ) u).mpr hu)
      (fun u₁ _ u₂ _ h => (starRingEnd ℂ).injective h)
      (fun u hu => ⟨starRingEnd ℂ u, (hZ_conj (N : ℝ) u).mpr hu, 𝔭                 u⟩)
      (fun u _ => ?_)
    rw [𝔔                 , 𝔓                 , 𝕕                 , 𝓳                 ,
      𝓺               , 𝔔                 , 𝔡               , map_inv₀]
    dsimp only [m]; rw [hm_conj u]
  let Preal : ℕ → Polynomial ℝ := fun N =>
    ∑ j ∈ 𝒶            ((QpolyC N).natDegree + 1),
      𝒳            (((QpolyC N).coeff j).re) * 𝒵            ^ j
  have hPreal_map : ∀ N : ℕ, (Preal N).map (algebraMap ℝ ℂ) = QpolyC N := by
    intro N
    ext n
    rw [𝓁                   ]
    have him : ((QpolyC N).coeff n).im = 0 := by
      have hc := congr_arg (fun q => q.coeff n) (hQpolyC_conj N)
      rw [𝓁                   ] at hc
      have := congr_arg 𝕁          hc
      simp at this; linarith
    have hre_coe : ((((QpolyC N).coeff n).re : ℝ) : ℂ) = (QpolyC N).coeff n := by
      apply 𝔀           <;> simp [him]
    simp only [Preal, 𝕚                         , 𝓾                           ]
    by_cases hn : n < (QpolyC N).natDegree + 1
    · rw [𝔢                    n]
      · simp [hre_coe]
      · intro b _ hbn; simp [hbn.symm]
      · intro hn'; exact absurd (𝓈.mpr                hn) hn'
    · have hzero : (QpolyC N).coeff n = 0 :=
        𝓮                                        (by omega)
      rw [𝔪                 ]
      · simp [hzero]
      · intro b hb
        have hbn : b ≠ n := by have := 𝓈.mp                hb; omega
        simp [hbn.symm]
  have hPreal_eval : ∀ N : ℕ, ∀ z : ℂ,
      𝒦                z (Preal N) = f 0 * ∏ u ∈ Z (N : ℝ), (1 - z ^ 2 / u) ^ (m u) := by
    intro N z
    rw [𝓉                   , ← 𝓊                  , hPreal_map]
    dsimp only [QpolyC]
    rw [𝔏                  , 𝔘                , 𝕛                   ]
    congr 1
    refine 𝖔                 rfl fun u _ => ?_
    simp [div_eq_inv_mul]
  refine ⟨Preal, ?_, ?_, ?_⟩
  · intro N h0
    have := hPreal_eval N 0
    rw [h0, map_zero] at this
    simp at this
    exact hf_zero this.symm
  · intro N z hz
    rw [hPreal_eval] at hz
    have hprod0 := (mul_eq_zero.mp hz).resolve_left hf_zero
    obtain ⟨u, hu, hfac0⟩ := 𝖒.mp                       hprod0
    have h1 : 1 - z ^ 2 / u = 0 := eq_zero_of_pow_eq_zero hfac0
    have hu_ne : u ≠ 0 := hZ_ne_zero N u hu
    have hsq : z ^ 2 = u := (div_eq_one_iff_eq hu_ne).mp (by linear_combination -h1)
    rw [← hg_sq z, hsq]
    exact ((hmem_Z (N : ℝ) u).mp hu).2
  · intro R
    set R' := max R 0
    have hfg0 : f 0 = g 0 := by simpa using (hg_sq 0).symm
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hf0_pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf_zero
    have hc := Metric.tendstoUniformlyOn_iff.mp (hP_unif (R' ^ 2)) (ε / ‖f 0‖) (div_pos hε hf0_pos)
    filter_upwards [hc] with N hN z hz
    have hzR' : ‖z ^ 2‖ ≤ R' ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) ((mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)) 2
    have hbd := hN (z ^ 2) (mem_closedBall_zero_iff.mpr hzR')
    rw [dist_eq_norm, hPreal_eval, ← hg_sq z, hg_eq_prod (z ^ 2), ← hfg0, ← mul_sub, norm_mul]
    rw [dist_eq_norm] at hbd
    calc ‖f 0‖ * ‖P (z ^ 2) - ∏ u ∈ Z (N : ℝ), (1 - z ^ 2 / u) ^ m u‖
        < ‖f 0‖ * (ε / ‖f 0‖) := mul_lt_mul_of_pos_left hbd hf0_pos
      _ = ε := mul_div_cancel₀ ε hf0_pos.ne'

/-! ### Section 5: Strip-shrinking, de Bruijn's bound, upward closure, and main theorem -/

lemma H_strip_shrink (t δ Δ : ℝ) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    (hstrip : ∀ z : ℂ, H t z = 0 → |z.im| ≤ Δ) :
    ∀ z : ℂ, H (t + δ) z = 0 → z.im ^ 2 ≤ max 0 (Δ ^ 2 - 2 * δ) := by
  obtain ⟨P, hP_ne, hP_zeros, hP_unif⟩ := hadamard_even_approx (H t)
    (differentiable_H t) (H_even t) (H_conj t) (H_zero_ne_zero t) (H_growth_bound t)
  set K : Set ℂ := {z : ℂ | z.im ^ 2 ≤ max 0 (Δ ^ 2 - 2 * δ)}
  have hK_closed : IsClosed K :=
    isClosed_le (𝔗.pow                     2) continuous_const
  have hiter_zeros : ∀ N : ℕ, ∀ z : ℂ,
      (shiftOp (𝒯         (2 * δ / ((N : ℝ) + 1))))^[N + 1] (H t) z = 0 → z ∈ K := by
    intro N
    set hN : ℝ := 𝒯         (2 * δ / ((N : ℝ) + 1))
    have hhN_pos : 0 < hN := ĉ.mpr             (by positivity)
    have hNhN : ((N + 1 : ℕ) : ℝ) * hN ^ 2 = 2 * δ := by
      dsimp only [hN]
      rw [𝓃            (by positivity)]
      push_cast
      have : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]
    refine hurwitz_zeros_in_closed hK_closed
      (fun M => differentiable_shiftOp_iter hN (N + 1) (by
        have heq : (fun w : ℂ => 𝒦                w (P M)) =
            fun w => ((P M).map (algebraMap ℝ ℂ)).eval w :=
          funext fun w => by rw [𝓉                   , 𝓊                  ]
        rw [heq]
        exact 𝕠                         _))
      (differentiable_shiftOp_iter hN (N + 1) (differentiable_H t))
      ⟨0, shiftOp_iter_H_zero_ne_zero t hN (N + 1)⟩
      (tendstoUniformlyOn_shiftOp_iter hN (N + 1) hP_unif)
      (fun M z hz => ?_)
    have hroots : ∀ w : ℂ, 𝒦                w (P M) = 0 → |w.im| ≤ Δ :=
      fun w hw => hstrip w (hP_zeros M w hw)
    have hres := realPoly_shiftOp_iter_roots (P M) (hP_ne M) hN Δ hhN_pos hΔ hroots (N + 1) z hz
    rw [hNhN] at hres
    exact hres
  exact hurwitz_zeros_in_closed hK_closed
    (fun N => differentiable_shiftOp_iter (𝒯         (2 * δ / ((N : ℝ) + 1))) (N + 1) (differentiable_H t))
    (differentiable_H (t + δ))
    ⟨0, H_zero_ne_zero (t + δ)⟩
    (fun R => tendstoUniformlyOn_shiftOp_H t δ hδ R)
    hiter_zeros

lemma realZeros_half : realZeros (1 / 2) := by
  intro z hz
  have h := H_strip_shrink 0 (1 / 2) 1 (by norm_num) (by norm_num) H_zero_zeros_strip z (by simpa using hz)
  norm_num at h
  exact h

lemma realZeros_mono {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (h1 : realZeros t₁) : realZeros t₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact h1
  · intro z hz
    have hstrip : ∀ w : ℂ, H t₁ w = 0 → |w.im| ≤ 0 := fun w hw => by simp [h1 w hw]
    have h := H_strip_shrink t₁ (t₂ - t₁) 0 (sub_pos.mpr hlt) le_rfl hstrip z (by simpa using hz)
    have h0 : z.im ^ 2 ≤ 0 := by
      have : max (0 : ℝ) (0 ^ 2 - 2 * (t₂ - t₁)) = 0 := max_eq_left (by linarith)
      rwa [this] at h
    nlinarith [sq_nonneg z.im]

lemma realZeros_zero_of_forall_pos (hpos : ∀ n : ℕ, realZeros (1 / ((n : ℝ) + 1))) :
    realZeros 0 := by
  set K : Set ℂ := {z : ℂ | z.im = 0}
  have hK_closed : IsClosed K := isClosed_eq 𝔗                     continuous_const
  exact hurwitz_zeros_in_closed hK_closed
    (fun n => differentiable_H (1 / ((n : ℝ) + 1)))
    (differentiable_H 0)
    ⟨0, H_zero_ne_zero 0⟩
    tendstoUniformlyOn_H_to_zero
    (fun n z hz => hpos n z hz)

theorem main_proof : RiemannHypothesis ↔ newmanConstant ≤ 0 := by
  rw [rh_iff_realZeros_zero]
  set S : Set ℝ := {t : ℝ | realZeros t}
  have hS_ne : S.Nonempty := ⟨1 / 2, realZeros_half⟩
  constructor
  · intro h0
    show sInf S ≤ 0
    by_cases hbdd : BddBelow S
    · exact csInf_le hbdd h0
    · rw [Č                         hbdd]
  · intro hle
    have hforall : ∀ n : ℕ, realZeros (1 / ((n : ℝ) + 1)) := by
      intro n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : sInf S < 1 / ((n : ℝ) + 1) := lt_of_le_of_lt hle hε
      by_cases hbdd : BddBelow S
      · obtain ⟨t, htS, ht_lt⟩ := (csInf_lt_iff hbdd hS_ne).mp hlt
        exact realZeros_mono ht_lt.le htS
      · rw [bddBelow_def] at hbdd
        push Not at hbdd
        obtain ⟨t, htS, ht_lt⟩ := hbdd 0
        exact realZeros_mono (by linarith) htS
    exact realZeros_zero_of_forall_pos hforall

end OMA.Mse4226512Proof

theorem OMA.solution : type_of% @OMA.S_mse_4226512.main :=
  OMA.Mse4226512Proof.main_proof
