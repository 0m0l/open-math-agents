import OMAStatements.S_mo_252312
open Algebra renaming norm → 𝓫,norm_eq_zero_iff → 𝕪,isIntegral_norm → 𝕫
open Complex renaming exp → 𝒪,norm_natCast → 𝒱,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝒹,norm_intCast → 𝓀,norm_real → 𝓆,norm_ofNat → 𝓩,norm_I → 𝓵,arg → 𝔂,exp_nat_mul → 𝔊,ofReal_re → 𝔎,ofReal_im → 𝔏,exp_add → 𝔔,I_re → 𝔞,I_im → 𝔟,sub_re → 𝕒,sub_im → 𝕓,re_le_norm → 𝕔,one_re → 𝕕,one_im → 𝕖,ofReal_sin → 𝕗,ofReal_one → 𝕘,ofReal_cos → 𝕙,norm_mul_exp_arg_mul_I → 𝕚,norm_le_of_forall_mem_frontier_norm_le → 𝕛,norm_exp → 𝕜,norm_def → 𝕝,normSq_apply → 𝕞,neg_pi_lt_arg → 𝕟,mul_re → 𝕠,mul_im → 𝕡,exp_nat_mul_two_pi_mul_I → 𝕢,exp_mul_I → 𝕣,exp_int_mul_two_pi_mul_I → 𝕤,differentiableOn_dslope → 𝕥,arg_le_pi → 𝕦,add_re → 𝕧,add_im → 𝕨
open Filter renaming eventually_atTop → 𝓿,univ_mem → 𝕺,eventually_all → 𝕻
open Finset renaming range → 𝒞,mem_range → 𝒩,sum_le_sum → 𝒲,mem_univ → 𝒳,sum_congr → 𝒴,sum_eq_single → 𝒵,univ → 𝒷,sum_const → 𝒾,mem_erase → 𝒿,mul_sum → 𝓃,card_range → 𝓎,sum_comm → 𝓒,prod_le_prod → 𝓔,sum_eq_zero → 𝓘,abs_sum_le_sum_abs → 𝓙,prod_const → 𝓚,sum_sub_distrib → 𝓠,sum_mul → 𝓣,card_erase_of_mem → 𝓼,sum_erase_add → 𝔉,card_univ → 𝔓,sup_lt_iff → 𝕬,sum_range_succ → 𝕭,sum_neg_distrib → 𝕮,sum_bij → 𝕯,sum_add_distrib → 𝕰,single_le_sum → 𝕱,prod_range_succ → 𝕲,prod_ne_zero_iff → 𝕳,prod_eq_zero → 𝕴,mul_prod_erase → 𝕵,mem_of_mem_erase → 𝕶,mem_image → 𝕷,card_image_of_injective → 𝕸,card_fin → 𝕹
open Fintype renaming card_fin → 𝓮,card → 𝔜,sum_prod_type → 𝕎,exists_ne_map_eq_of_card_lt → 𝕏,card_fun → 𝕐
open Function renaming Injective → 𝓗,comp_def → 𝕍
open Int renaming castRingHom → 𝓇,cast_abs → 𝓐,cast → 𝓱,one_le_abs → 𝔣,toNat → 𝔩
open Multiset renaming mem_cons_of_mem → 𝓁,mem_map → 𝓈,map_cons → 𝓌,induction_on → 𝓏,prod_cons → 𝓖,mem_cons_self → 𝓜,prod_pos → 𝓪,one_le_prod → 𝔀,mem_toList → 𝔄,mem_filter → 𝔅,sum_cons → 𝔍,count → 𝔒,prod_map_pow → 𝕀,prod_eq_zero → 𝕁,one_le_count_iff_mem → 𝕂,nodup_iff_count_le_one → 𝕃,le_iff_count → 𝕄,count_eq_zero → 𝕆,cons_erase → 𝕊,card_le_card → 𝕌
open Nat renaming cast_nonneg → 𝒢,lt_succ_iff → 𝓂,ceil → 𝓊,pos_of_ne_zero → 𝓍,mul_le_mul_right → 𝓓,sub_pos_of_lt → 𝓛,sub_add_cancel → 𝓭,le_add_right → 𝓴,le_ceil → 𝓶,sub_le → 𝓽,cast_zero → 𝔁,mul_pos → 𝔐,pow_le_pow_right → 𝔑,factorial_pos → 𝔗,zero_lt_succ → 𝔚,cast_ne_zero → 𝔛,le_add_left → 𝔡,zero_le → 𝔨
open Polynomial renaming X → 𝒶,aeval → 𝒸,aeval_def → 𝒻,C → 𝒽,eval_X → 𝓦,eval_C → 𝓧,natDegree_mul_le → 𝓯,finsetSum_coeff → 𝓰,coeff_X_pow → 𝓸,coeff_C_mul → 𝓹,mem_roots → 𝓺,eval_prod → 𝓻,eval_sub → 𝓾,IsRoot → 𝔃,natDegree_sum_le_of_forall_le → 𝔪,natDegree_sum_le → 𝔫,natDegree_prod_le → 𝔬,natDegree_X_sub_C → 𝔭,natDegree_X_pow → 𝔮,natDegree_C → 𝔯,map_ne_zero → 𝔰,eval_pow → 𝔱,eval_mul → 𝔲,eval_map_algebraMap → 𝔳,eval_finsetSum → 𝔴,eval_eq_sum_range' → 𝔵,coeff_zero → 𝔶,card_roots' → 𝔷,aeval_map_algebraMap → 𝔸,aeval_eq_zero_of_dvd_aeval_eq_zero → 𝔹,aeval_X → 𝔾
open Real renaming log → 𝒜,log_mul → 𝒥,log_pow → 𝒬,exp → 𝒯,log_le_log → 𝒰,norm_eq_abs → 𝓅,sin → 𝓉,add_one_le_exp → 𝓋,pi_pos → 𝓑,log_le_iff_le_exp → 𝓢,cos → 𝓥,tendsto_pow_log_div_mul_add_atTop → 𝓨,sin_nonneg_of_nonneg_of_le_pi → 𝓬,pi_gt_three → 𝓲,exp_nat_mul → 𝓳,log_nonneg → 𝓷,log_exp → 𝔇,exp_pos → 𝔈,exp_lt_exp → 𝔙,pi_lt_d2 → 𝔢,log_div → 𝔤,exp_neg → 𝔥,exp_log → 𝔦,tendsto_log_atTop → 𝕼,sqrt_sq → 𝕽,sin_two_mul → 𝕾,sin_sq_add_cos_sq → 𝕿,sin_neg → 𝖀,mul_le_sin → 𝖁,log_one → 𝖂,le_log_iff_exp_le → 𝖃,exp_one_lt_d9 → 𝖄,exp_le_exp → 𝖅,dist_eq → 𝖆,cos_two_mul → 𝖇,continuousAt_log → 𝖈


open OMA.S_mo_252312
open Filter Topology Complex Polynomial
open scoped Real

namespace OMA.P_mo_252312

/-! Section 1: Basic properties of conjugates, mahler, normAbs, ratio -/

lemma minpoly_ne_zero_of_isIntegral {α : ℂ} (hα : IsIntegral ℤ α) :
    minpoly ℚ α ≠ 0 :=
  minpoly.ne_zero (hα.tower_top)

lemma minpoly_map_ne_zero {α : ℂ} (hα : IsIntegral ℤ α) :
    (minpoly ℚ α).map (algebraMap ℚ ℂ) ≠ 0 :=
  𝔰                      (minpoly_ne_zero_of_isIntegral hα)

lemma mem_conjugates_iff {α z : ℂ} (hα : IsIntegral ℤ α) :
    z ∈ conjugates α ↔ 𝒸                z (minpoly ℚ α) = 0 := by
  unfold conjugates
  rw [𝓺                    (minpoly_map_ne_zero hα), 𝔃                ,
    𝔳                             ]

lemma self_mem_conjugates {α : ℂ} (hα : IsIntegral ℤ α) :
    α ∈ conjugates α := by
  rw [mem_conjugates_iff hα]
  exact minpoly.aeval ℚ α

lemma minpoly_eq_of_mem_conjugates {α z : ℂ} (hα : IsIntegral ℤ α) (hz : z ∈ conjugates α) :
    minpoly ℚ z = minpoly ℚ α := by
  have hroot : 𝒸                z (minpoly ℚ α) = 0 := (mem_conjugates_iff hα).mp hz
  have hirr : Irreducible (minpoly ℚ α) := minpoly.irreducible hα.tower_top
  have hmon : (minpoly ℚ α).Monic := minpoly.monic hα.tower_top
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm

lemma isIntegral_of_mem_conjugates {α z : ℂ} (hα : IsIntegral ℤ α) (hz : z ∈ conjugates α) :
    IsIntegral ℤ z := by
  have h1 : (minpoly ℤ α).map (algebraMap ℤ ℚ) = minpoly ℚ α :=
    (minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hα).symm
  have hroot : 𝒸                z (minpoly ℚ α) = 0 := (mem_conjugates_iff hα).mp hz
  rw [← h1, 𝔸                              ] at hroot
  exact ⟨minpoly ℤ α, minpoly.monic hα, hroot⟩

lemma pow_ne_one_of_mem_conjugates {α z : ℂ} (hα : IsIntegral ℤ α)
    (hnru : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) (hz : z ∈ conjugates α)
    (n : ℕ) (hn : 0 < n) : z ^ n ≠ 1 := by
  intro hzn
  have hdiv : minpoly ℚ z ∣ (𝒶            ^ n - 1 : ℚ[X]) := by
    apply minpoly.dvd
    simp [hzn]
  rw [minpoly_eq_of_mem_conjugates hα hz] at hdiv
  have hαn : 𝒸                α (𝒶            ^ n - 1 : ℚ[X]) = 0 :=
    𝔹                                             hdiv (minpoly.aeval ℚ α)
  simp only [map_sub, map_pow, 𝔾                 , map_one, sub_eq_zero] at hαn
  exact hnru n hn hαn

lemma one_le_mahler (α : ℂ) : 1 ≤ S_mo_252312.mahler α := by
  unfold S_mo_252312.mahler
  apply 𝔀                   
  intro x hx
  rcases 𝓈.mp                hx with ⟨z, _, rfl⟩
  exact le_max_left 1 ‖z‖

lemma mahler_pos (α : ℂ) : 0 < mahler α :=
  lt_of_lt_of_le zero_lt_one (one_le_mahler α)

lemma normAbs_pos {α : ℂ} (hα : IsIntegral ℤ α)
    (hnru : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) (n : ℕ) (hn : 0 < n) :
    0 < normAbs α n := by
  unfold normAbs
  apply 𝓪                
  intro x hx
  rcases 𝓈.mp                hx with ⟨z, hz, rfl⟩
  have hne : z ^ n ≠ 1 := pow_ne_one_of_mem_conjugates hα hnru hz n hn
  exact norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)

lemma ratio_eq_prod (α : ℂ) (n : ℕ) :
    ratio α n = ((conjugates α).map (fun z => ‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n)).prod := by
  unfold ratio normAbs S_mo_252312.mahler
  have hpow : (((conjugates α).map (fun z => max 1 ‖z‖)).prod) ^ n =
      ((conjugates α).map (fun z => (max 1 ‖z‖) ^ n)).prod := by
    rw [← 𝕀                    ]
  rw [hpow]
  have hprod : ∀ (s : Multiset ℂ) (f g : ℂ → ℝ),
      (∀ z ∈ s, g z ≠ 0) →
      (s.map f).prod / (s.map g).prod = (s.map (fun z => f z / g z)).prod := by
    intro s f g hg
    induction s using 𝓏                     with
    | empty => simp
    | cons a s ih =>
      simp only [𝓌                , 𝓖                 ]
      rw [mul_div_mul_comm, ih (fun z hz => hg z (𝓁                        hz))]
  exact hprod (conjugates α) (fun z => ‖1 - z ^ n‖) (fun z => (max 1 ‖z‖) ^ n)
    (fun z _ => pow_ne_zero n (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖))))

lemma tendsto_factor_of_norm_gt_one {z : ℂ} (hz : 1 < ‖z‖) :
    Tendsto (fun n : ℕ => ‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n) atTop (𝓝 1) := by
  have hmax : max 1 ‖z‖ = ‖z‖ := max_eq_right hz.le
  simp_rw [hmax]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
  have heq : ∀ n : ℕ, ‖1 - z ^ n‖ / ‖z‖ ^ n = ‖z⁻¹ ^ n - 1‖ := by
    intro n
    rw [← norm_pow, ← norm_div, sub_div, div_self (pow_ne_zero n hz0), one_div, inv_pow]
  simp_rw [heq]
  have hinv : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hpow : Tendsto (fun n : ℕ => z⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hinv
  have hsub : Tendsto (fun n : ℕ => z⁻¹ ^ n - 1) atTop (𝓝 (0 - 1)) :=
    hpow.sub tendsto_const_nhds
  simpa using hsub.norm

lemma tendsto_factor_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => ‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n) atTop (𝓝 1) := by
  have hmax : max 1 ‖z‖ = 1 := max_eq_left hz.le
  simp_rw [hmax, one_pow, div_one]
  have hpow : Tendsto (fun n : ℕ => z ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz
  have hsub : Tendsto (fun n : ℕ => 1 - z ^ n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  simpa using hsub.norm

lemma factor_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n = ‖1 - z ^ n‖ := by
  simp [hz]

lemma factor_le_two_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖1 - z ^ n‖ ≤ 2 := by
  calc ‖1 - z ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ n‖ := norm_sub_le 1 (z ^ n)
    _ = 1 + ‖z‖ ^ n := by rw [norm_one, norm_pow]
    _ = 2 := by rw [hz, one_pow]; norm_num

/-! Section 2: Kronecker theorem for 1 < mahler α -/

lemma one_lt_mahler_of_hyp {α : ℂ} (hα : IsIntegral ℤ α) (hαn : ‖α‖ = 1)
    (hnru : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) : 1 < mahler α := by
  have hex : ∃ z ∈ conjugates α, 1 < ‖z‖ := by
    by_contra! hall
    let K := IntermediateField.adjoin ℚ ({α} : Set ℂ)
    haveI : FiniteDimensional ℚ K :=
      IntermediateField.adjoin.finiteDimensional hα.tower_top
    haveI : NumberField K := NumberField.mk
    let a : K := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
    have ha_int : IsIntegral ℤ a := by
      rcases hα with ⟨p, hpm, hpe⟩
      refine ⟨p, hpm, ?_⟩
      apply Subtype.ext
      simpa [a, 𝒻                   , Polynomial.eval₂_eq_sum_range] using hpe
    have ha_norm : ∀ φ : K →+* ℂ, ‖φ a‖ ≤ 1 := by
      intro φ
      have hroot : 𝒸                (φ a) (minpoly ℚ α) = 0 := by
        have h0 : 𝒸                a (minpoly ℚ α) = 0 := by
          apply Subtype.ext
          rw [𝒻                   , Polynomial.eval₂_eq_sum_range]
          have h0' := minpoly.aeval ℚ α
          rw [𝒻                   , Polynomial.eval₂_eq_sum_range] at h0'
          simpa [a] using h0'
        have hφ : 𝒸                (φ a) (minpoly ℚ α) = φ (𝒸                a (minpoly ℚ α)) := by
          rw [𝒻                   , 𝒻                   , Polynomial.hom_eval₂]
          congr 1
          ext q
          simp [map_ratCast]
        rw [hφ, h0, map_zero]
      exact hall (φ a) ((mem_conjugates_iff hα).mpr hroot)
    have hfin : ({x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 1}).Finite :=
      NumberField.Embeddings.finite_of_norm_le K ℂ 1
    have hpow_mem : ∀ k : ℕ, a ^ k ∈ {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 1} := by
      intro k
      refine ⟨ha_int.pow k, fun φ => ?_⟩
      rw [map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (ha_norm φ)
    have hrange : (Set.range (fun k : ℕ => a ^ k)).Finite :=
      hfin.subset (Set.range_subset_iff.mpr hpow_mem)
    obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i ≠ j ∧ a ^ i = a ^ j := by
      by_contra h_inj
      push Not at h_inj
      exact Set.infinite_range_of_injective (fun i j h => by_contra fun hne => h_inj i j hne h) hrange
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hαn
      norm_num at hαn
    have heqC : α ^ i = α ^ j := by
      have := congr_arg Subtype.val heq
      simpa [a] using this
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : α ^ (j - i) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero i hα_ne)
        rw [← pow_add, add_tsub_cancel_of_le hlt.le, mul_one, heqC]
      exact hnru (j - i) (𝓛                 hlt) h1
    · have h1 : α ^ (i - j) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero j hα_ne)
        rw [← pow_add, add_tsub_cancel_of_le hgt.le, mul_one, ← heqC]
      exact hnru (i - j) (𝓛                 hgt) h1
  rcases hex with ⟨z₀, hz₀, hz₀_gt⟩
  unfold S_mo_252312.mahler
  have hcons : conjugates α = z₀ ::ₘ (conjugates α).erase z₀ := (𝕊                   hz₀).symm
  rw [hcons, 𝓌                , 𝓖                 ]
  have hrest : 1 ≤ (((conjugates α).erase z₀).map (fun z => max 1 ‖z‖)).prod := by
    apply 𝔀                   
    intro x hx
    rcases 𝓈.mp                hx with ⟨z, _, rfl⟩
    exact le_max_left 1 ‖z‖
  have hmax : 1 < max 1 ‖z₀‖ := lt_of_lt_of_le hz₀_gt (le_max_right 1 ‖z₀‖)
  exact lt_of_lt_of_le hmax (le_mul_of_one_le_right (le_trans zero_le_one hmax.le) hrest)

/-! Section 3: Torus compactness for oscillation conjuncts 3 and 4 -/

lemma exists_strictMono_unit_tendsto_one {U : List ℂ} (hU : ∀ z ∈ U, ‖z‖ = 1) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ z ∈ U, Tendsto (fun k => z ^ (f k)) atTop (𝓝 1) := by
  let S : Set (Fin U.length → ℂ) := Set.univ.pi (fun _ => Metric.sphere (0 : ℂ) 1)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_sphere 0 1)
  let seq : ℕ → (Fin U.length → ℂ) := fun n i => (U.get i) ^ n
  have hmem : ∀ n, seq n ∈ S := by
    intro n i _
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [seq]
    rw [norm_pow, hU _ (List.get_mem U i), one_pow]
  obtain ⟨w, hwS, g, hg_mono, hg_tend⟩ := hS.tendsto_subseq hmem
  have hw_ne : ∀ i : Fin U.length, w i ≠ 0 := by
    intro i
    have h1 : ‖w i‖ = 1 := by simpa [S, Metric.mem_sphere] using hwS i (Set.mem_univ i)
    exact norm_pos_iff.mp (by linarith)
  have hdiff : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → a < b →
      ∀ i : Fin U.length, ‖(U.get i) ^ (g b - g a) - 1‖ < ε := by
    intro ε hε
    have hcoord : ∀ i : Fin U.length, Tendsto (fun k => (U.get i) ^ (g k)) atTop (𝓝 (w i)) := by
      intro i
      exact (continuous_apply i).continuousAt.tendsto.comp hg_tend
    have hball : ∀ i : Fin U.length, ∀ᶠ k in atTop, ‖(U.get i) ^ (g k) - w i‖ < ε / 2 := by
      intro i
      filter_upwards [(hcoord i).eventually (Metric.ball_mem_nhds (w i) (half_pos hε))] with k hk
      simpa [Metric.mem_ball, dist_eq_norm] using hk
    have hall : ∀ᶠ k in atTop, ∀ i : Fin U.length, ‖(U.get i) ^ (g k) - w i‖ < ε / 2 :=
      𝕻.mpr                     hball
    rw [𝓿                      ] at hall
    rcases hall with ⟨N, hN⟩
    refine ⟨N, fun a b ha hab i => ?_⟩
    have hga_lt : g a < g b := hg_mono hab
    have hnorm_a : ‖(U.get i) ^ (g a)‖ = 1 := by
      rw [norm_pow, hU _ (List.get_mem U i), one_pow]
    have hmul : (U.get i) ^ (g b - g a) * (U.get i) ^ (g a) = (U.get i) ^ (g b) := by
      rw [← pow_add, 𝓭                  hga_lt.le]
    have hsub : ‖(U.get i) ^ (g b - g a) - 1‖ = ‖(U.get i) ^ (g b) - (U.get i) ^ (g a)‖ := by
      calc ‖(U.get i) ^ (g b - g a) - 1‖
          = ‖((U.get i) ^ (g b - g a) - 1) * (U.get i) ^ (g a)‖ := by
              rw [norm_mul, hnorm_a, mul_one]
        _ = ‖(U.get i) ^ (g b) - (U.get i) ^ (g a)‖ := by
              rw [sub_mul, one_mul, hmul]
    rw [hsub]
    calc ‖(U.get i) ^ (g b) - (U.get i) ^ (g a)‖
        = ‖((U.get i) ^ (g b) - w i) - ((U.get i) ^ (g a) - w i)‖ := by ring_nf
      _ ≤ ‖(U.get i) ^ (g b) - w i‖ + ‖(U.get i) ^ (g a) - w i‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hN b (le_trans ha hab.le) i) (hN a ha i)
      _ = ε := add_halves ε
  have hstep : ∀ k prev : ℕ, ∃ m : ℕ, prev < m ∧
      ∀ i : Fin U.length, ‖(U.get i) ^ m - 1‖ < (1 : ℝ) / (k + 1) := by
    intro k prev
    obtain ⟨N, hN⟩ := hdiff ((1 : ℝ) / (k + 1)) (by positivity)
    let a := N
    have hgt : ∃ b : ℕ, a < b ∧ prev < g b - g a := by
      use a + prev + 1
      refine ⟨by omega, ?_⟩
      have hle : g a + (prev + 1) ≤ g (a + (prev + 1)) := by
        have hinc : ∀ d : ℕ, g a + d ≤ g (a + d) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have hlt : g (a + d) < g (a + (d + 1)) := hg_mono (by omega)
            omega
        exact hinc (prev + 1)
      have hadd : a + prev + 1 = a + (prev + 1) := by omega
      rw [hadd]
      omega
    rcases hgt with ⟨b, hab, hprev⟩
    exact ⟨g b - g a, hprev, hN a b le_rfl hab⟩
  let build : ℕ → ℕ :=
    Nat.rec (Classical.choose (hstep 0 0)) (fun k prev => Classical.choose (hstep (k + 1) prev))
  have hbuild_spec : ∀ k : ℕ,
      (∀ i : Fin U.length, ‖(U.get i) ^ (build k) - 1‖ < (1 : ℝ) / (k + 1)) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ k => exact (Classical.choose_spec (hstep (k + 1) (build k))).2
  have hbuild_mono : StrictMono build := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (Classical.choose_spec (hstep (k + 1) (build k))).1
  refine ⟨build, hbuild_mono, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hz
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm, ← hi]
  calc ‖(U.get i) ^ (build k) - 1‖ < (1 : ℝ) / (k + 1) := hbuild_spec k i
    _ ≤ (1 : ℝ) / (K + 1) := by
        gcongr
    _ < ε := hK

lemma multiset_prod_tendsto {s : Multiset ℂ} {f : ℂ → ℕ → ℝ} {L : ℂ → ℝ}
    (hf : ∀ z ∈ s, Tendsto (f z) atTop (𝓝 (L z))) :
    Tendsto (fun n => (s.map (fun z => f z n)).prod) atTop (𝓝 ((s.map L).prod)) := by
  induction s using 𝓏                     with
  | empty => simp [tendsto_const_nhds]
  | cons a s ih =>
    simp only [𝓌                , 𝓖                 ]
    exact (hf a (𝓜                      a s)).mul
      (ih (fun z hz => hf z (𝓁                        hz)))

lemma oscillation_conjuncts {α : ℂ} (hα : IsIntegral ℤ α) (hαn : ‖α‖ = 1)
    (hnru : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun n => ratio α (f n)) atTop (𝓝 0)) ∧
    ∃ v : ℝ, 0 < v ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun n => ratio α (f n)) atTop (𝓝 v) := by
  let Umult := (conjugates α).filter (fun z => ‖z‖ = 1)
  let Ulist := Umult.toList
  have hUlist : ∀ z ∈ Ulist, ‖z‖ = 1 := by
    intro z hz
    have : z ∈ Umult := 𝔄.mp                   hz
    exact (𝔅.mp                   this).2
  obtain ⟨f, hf_mono, hf_tend⟩ := exists_strictMono_unit_tendsto_one hUlist
  have hf_atTop : Tendsto f atTop atTop := hf_mono.tendsto_atTop
  have hunit_tend : ∀ z ∈ conjugates α, ‖z‖ = 1 →
      Tendsto (fun k => z ^ (f k)) atTop (𝓝 1) := by
    intro z hz hzn
    exact hf_tend z (𝔄.mpr                   (𝔅.mpr                   ⟨hz, hzn⟩))
  constructor
  · refine ⟨f, hf_mono, ?_⟩
    simp_rw [ratio_eq_prod]
    let L : ℂ → ℝ := fun z => if ‖z‖ = 1 then 0 else 1
    have hL : ∀ z ∈ conjugates α,
        Tendsto (fun k => ‖1 - z ^ (f k)‖ / (max 1 ‖z‖) ^ (f k)) atTop (𝓝 (L z)) := by
      intro z hz
      by_cases hzn : ‖z‖ = 1
      · simp only [L, if_pos hzn, factor_eq_of_norm_eq_one hzn]
        have h1 : Tendsto (fun k => 1 - z ^ (f k)) atTop (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub (hunit_tend z hz hzn)
        simpa using h1.norm
      · simp only [L, if_neg hzn]
        rcases lt_or_gt_of_ne hzn with hlt | hgt
        · exact (tendsto_factor_of_norm_lt_one hlt).comp hf_atTop
        · exact (tendsto_factor_of_norm_gt_one hgt).comp hf_atTop
    have hprod := multiset_prod_tendsto hL
    have hzero : ((conjugates α).map L).prod = 0 := by
      apply 𝕁                    
      rw [𝓈               ]
      exact ⟨α, self_mem_conjugates hα, by simp [L, hαn]⟩
    rwa [hzero] at hprod
  · let L : ℂ → ℝ := fun z => if ‖z‖ = 1 then ‖1 - z‖ else 1
    let v : ℝ := ((conjugates α).map L).prod
    have hv_pos : 0 < v := by
      apply 𝓪                
      intro x hx
      rcases 𝓈.mp                hx with ⟨z, hz, rfl⟩
      by_cases hzn : ‖z‖ = 1
      · simp only [L, if_pos hzn]
        have hne : z ^ 1 ≠ 1 := pow_ne_one_of_mem_conjugates hα hnru hz 1 one_pos
        rw [pow_one] at hne
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      · simp [L, if_neg hzn]
    refine ⟨v, hv_pos, fun k => f k + 1, fun a b hab => Nat.add_lt_add_right (hf_mono hab) 1, ?_⟩
    simp_rw [ratio_eq_prod]
    have hf1_atTop : Tendsto (fun k => f k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hf_atTop
    have hL : ∀ z ∈ conjugates α,
        Tendsto (fun k => ‖1 - z ^ (f k + 1)‖ / (max 1 ‖z‖) ^ (f k + 1)) atTop (𝓝 (L z)) := by
      intro z hz
      by_cases hzn : ‖z‖ = 1
      · simp only [L, if_pos hzn, factor_eq_of_norm_eq_one hzn]
        have h1 : Tendsto (fun k => z ^ (f k + 1)) atTop (𝓝 z) := by
          have : (fun k => z ^ (f k + 1)) = (fun k => z ^ (f k) * z) := by
            ext k; rw [pow_succ]
          rw [this]
          simpa using (hunit_tend z hz hzn).mul tendsto_const_nhds
        exact (tendsto_const_nhds.sub h1).norm
      · simp only [L, if_neg hzn]
        rcases lt_or_gt_of_ne hzn with hlt | hgt
        · exact (tendsto_factor_of_norm_lt_one hlt).comp hf1_atTop
        · exact (tendsto_factor_of_norm_gt_one hgt).comp hf1_atTop
    exact multiset_prod_tendsto hL

/-! Section 4: Siegel lemma, power basis coordinates, and Liouville bound -/

lemma siegel_lemma {m N : ℕ} (hmN : 2 * m ≤ N) (hN : 0 < N)
    (A : Fin m → Fin N → ℤ) (M : ℕ) (hA : ∀ i j, |A i j| ≤ M) :
    ∃ c : Fin N → ℤ, (∃ j, c j ≠ 0) ∧
      (∀ i, ∑ j : Fin N, A i j * c j = 0) ∧
      (∀ j, |c j| ≤ (2 * N * M + 1 : ℕ)) := by
  let B : ℕ := 2 * N * M + 1
  let K : ℕ := N * M * B
  let φ : (Fin N → Fin (B + 1)) → (Fin m → Fin (2 * K + 1)) := fun x i =>
    ⟨𝔩         ((∑ j : Fin N, A i j * (x j : ℤ)) + (K : ℤ)), by
      have hsum_le : |∑ j : Fin N, A i j * (x j : ℤ)| ≤ (K : ℤ) := by
        calc |∑ j : Fin N, A i j * (x j : ℤ)|
            ≤ ∑ j : Fin N, |A i j * (x j : ℤ)| := 𝓙                         _ _
          _ ≤ ∑ _j : Fin N, (M : ℤ) * (B : ℤ) := by
              apply 𝒲                
              intro j _
              rw [abs_mul]
              have hx1 : |(x j : ℤ)| = (x j : ℤ) := abs_of_nonneg (𝒢               _)
              have hx2 : (x j : ℤ) ≤ (B : ℤ) := by
                exact_mod_cast 𝓂.mp               (x j).isLt
              rw [hx1]
              exact mul_le_mul (hA i j) hx2 (𝒢               _) (𝒢               _)
          _ = (K : ℤ) := by simp [K, mul_assoc]
      have hge : 0 ≤ (∑ j : Fin N, A i j * (x j : ℤ)) + (K : ℤ) := by
        linarith [(abs_le.mp hsum_le).1]
      have hle : (∑ j : Fin N, A i j * (x j : ℤ)) + (K : ℤ) ≤ (2 * K : ℤ) := by
        linarith [(abs_le.mp hsum_le).2]
      have hlt : 𝔩         ((∑ j : Fin N, A i j * (x j : ℤ)) + (K : ℤ)) < 2 * K + 1 := by
        omega
      exact hlt⟩
  by_cases hm0 : m = 0
  · refine ⟨fun _ => 1, ⟨⟨0, hN⟩, one_ne_zero⟩, fun i => Fin.elim0 (hm0 ▸ i), fun _ => by
      simp; positivity⟩
  · have hcard' : 𝔜            (Fin m → Fin (2 * K + 1)) < 𝔜            (Fin N → Fin (B + 1)) := by
      simp only [𝕐               , 𝓮               ]
      have hlt1 : 2 * K + 1 < (B + 1) ^ 2 := by
        have h2K : 2 * K = (2 * N * M) * B := by dsimp [K]; ring
        have hB : B = 2 * N * M + 1 := rfl
        nlinarith
      calc (2 * K + 1) ^ m
          < ((B + 1) ^ 2) ^ m := Nat.pow_lt_pow_left hlt1 hm0
        _ = (B + 1) ^ (2 * m) := by rw [← pow_mul]
        _ ≤ (B + 1) ^ N := 𝔑                    (by omega) hmN
    obtain ⟨x, y, hxy, hφxy⟩ := 𝕏                                   φ hcard'
    refine ⟨fun j => (x j : ℤ) - (y j : ℤ), ?_, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      apply hxy
      ext j
      have hj := hall j
      omega
    · intro i
      have hi := congr_arg (fun f => (f i).val) hφxy
      simp only [φ] at hi
      have hsum_nonneg : ∀ z : Fin N → Fin (B + 1),
          0 ≤ (∑ j : Fin N, A i j * (z j : ℤ)) + (K : ℤ) := by
        intro z
        have hsum_le : |∑ j : Fin N, A i j * (z j : ℤ)| ≤ (K : ℤ) := by
          calc |∑ j : Fin N, A i j * (z j : ℤ)|
              ≤ ∑ j : Fin N, |A i j * (z j : ℤ)| := 𝓙                         _ _
            _ ≤ ∑ _j : Fin N, (M : ℤ) * (B : ℤ) := by
                apply 𝒲                
                intro j _
                have hz1 : |(z j : ℤ)| = (z j : ℤ) := abs_of_nonneg (𝒢               _)
                rw [abs_mul, hz1]
                have hz2 : (z j : ℤ) ≤ (B : ℤ) := by
                  exact_mod_cast 𝓂.mp               (z j).isLt
                exact mul_le_mul (hA i j) hz2 (𝒢               _) (𝒢               _)
            _ = (K : ℤ) := by simp [K, mul_assoc]
        linarith [(abs_le.mp hsum_le).1]
      have heq_sum : ∑ j : Fin N, A i j * (x j : ℤ) = ∑ j : Fin N, A i j * (y j : ℤ) := by
        have hx0 := hsum_nonneg x
        have hy0 := hsum_nonneg y
        omega
      simp_rw [mul_sub, 𝓠                     , heq_sum, sub_self]
    · intro j
      dsimp only
      have hx : (x j : ℤ) ≤ (2 * N * M + 1 : ℕ) := by
        exact_mod_cast 𝓂.mp               (x j).isLt
      have hy : (y j : ℤ) ≤ (2 * N * M + 1 : ℕ) := by
        exact_mod_cast 𝓂.mp               (y j).isLt
      rw [abs_le]
      constructor <;> linarith [𝒢               (α := ℤ) (x j : ℕ), 𝒢               (α := ℤ) (y j : ℕ)]

lemma power_basis_coords {z : ℂ} (hz : IsIntegral ℤ z) :
    ∃ (d : ℕ) (H₀ : ℕ) (v : ℕ → Fin d → ℤ),
      0 < d ∧ 1 ≤ H₀ ∧
      (∀ k, z ^ k = ∑ i : Fin d, (v k i : ℂ) * z ^ (i : ℕ)) ∧
      (∀ k i, |v k i| ≤ (H₀ : ℤ) ^ k) := by
  let p := minpoly ℤ z
  have hp_mon : p.Monic := minpoly.monic hz
  have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos hz
  let d := p.natDegree
  let H₀ : ℕ := 1 + ∑ i ∈ 𝒞            d, (p.coeff i).natAbs
  have hH₀ : 1 ≤ H₀ := 𝓴                1 _
  have hz_pow_d : z ^ d = ∑ i : Fin d, (-(p.coeff i) : ℂ) * z ^ (i : ℕ) := by
    have h0 : 𝒸                z p = 0 := minpoly.aeval ℤ z
    rw [𝒻                   , Polynomial.eval₂_eq_sum_range, 𝕭                    ,
      hp_mon.coeff_natDegree] at h0
    simp only [map_one, one_mul] at h0
    have hsum : ∑ i ∈ 𝒞            d, (p.coeff i : ℂ) * z ^ i =
        ∑ i : Fin d, (p.coeff i : ℂ) * z ^ (i : ℕ) := (Fin.sum_univ_eq_sum_range _ d).symm
    have h1 : z ^ d = -(∑ i : Fin d, (p.coeff i : ℂ) * z ^ (i : ℕ)) := by
      have : (∑ i : Fin d, (p.coeff i : ℂ) * z ^ (i : ℕ)) + z ^ d = 0 := by
        rw [← hsum]; simpa [d] using h0
      exact eq_neg_of_add_eq_zero_right this
    rw [h1, ← 𝕮                     ]
    congr 1; ext i; ring
  let v : ℕ → Fin d → ℤ :=
    Nat.rec (fun i => if i.val = 0 then 1 else 0)
      (fun _ prev i =>
        (if h : 0 < i.val then prev ⟨i.val - 1, by omega⟩ else 0) -
        prev ⟨d - 1, by omega⟩ * p.coeff i.val)
  have hv0 : ∀ i : Fin d, v 0 i = if i.val = 0 then 1 else 0 := fun _ => rfl
  have hvS : ∀ (k : ℕ) (i : Fin d), v (k + 1) i =
      (if h : 0 < i.val then v k ⟨i.val - 1, by omega⟩ else 0) -
      v k ⟨d - 1, by omega⟩ * p.coeff i.val := fun _ _ => rfl
  refine ⟨d, H₀, v, hp_deg, hH₀, ?_, ?_⟩
  · intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have h0 : (⟨0, hp_deg⟩ : Fin d) ∈ (𝒷           : Finset (Fin d)) := 𝒳               _
      rw [𝒵                    ⟨0, hp_deg⟩]
      · rw [hv0]; simp
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        rw [hv0]; simp [hne]
      · intro h; exact (h h0).elim
    | succ k ih =>
      rw [pow_succ, ih, 𝓣             ]
      have hsplit : ∑ i : Fin d, 𝓱        (v k i) * z ^ (i : ℕ) * z =
          (∑ i ∈ 𝒷.erase           ⟨d - 1, by omega⟩, 𝓱        (v k i) * z ^ (i.val + 1)) +
          𝓱        (v k ⟨d - 1, by omega⟩) * z ^ d := by
        rw [← 𝔉                    _ _ (𝒳               ⟨d - 1, by omega⟩)]
        congr 1
        · apply 𝒴                rfl
          intro i _
          rw [mul_assoc, ← pow_succ]
        · have hd1 : (d - 1) + 1 = d := 𝓭                  hp_deg
          rw [mul_assoc, ← pow_succ, hd1]
      rw [hsplit, hz_pow_d, 𝓃             ]
      have hshift : ∑ i ∈ 𝒷.erase           ⟨d - 1, by omega⟩, 𝓱        (v k i) * z ^ (i.val + 1) =
          ∑ i : Fin d, (if h : 0 < i.val then 𝓱        (v k ⟨i.val - 1, by omega⟩) else (0 : ℂ)) * z ^ (i : ℕ) := by
        symm
        rw [← 𝔉                    _ _ (𝒳               ⟨0, hp_deg⟩)]
        have hzero : (if h : 0 < (0 : ℕ) then 𝓱        (v k ⟨0 - 1, by omega⟩) else (0 : ℂ)) * z ^ (0 : ℕ) = 0 := by
          simp
        rw [hzero, add_zero]
        apply 𝕯              (fun i hi => ⟨i.val - 1, by omega⟩)
        · intro i hi
          simp only [𝒿               , 𝒳              , and_true, ne_eq] at hi ⊢
          intro h
          have : i.val - 1 = d - 1 := congr_arg Fin.val h
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [𝒿               , 𝒳              , and_true, ne_eq] at hi₁ hi₂
          have h1 : i₁.val ≠ 0 := fun h => hi₁ (Fin.ext h)
          have h2 : i₂.val ≠ 0 := fun h => hi₂ (Fin.ext h)
          have hval : i₁.val - 1 = i₂.val - 1 := congr_arg Fin.val heq
          exact Fin.ext (by omega)
        · intro j hj
          simp only [𝒿               , 𝒳              , and_true, ne_eq] at hj
          have hne : j.val ≠ d - 1 := fun h => hj (Fin.ext h)
          refine ⟨⟨j.val + 1, by omega⟩, ?_, by ext; simp⟩
          simp [Fin.ext_iff]
        · intro i hi
          simp only [𝒿               , 𝒳              , and_true, ne_eq] at hi
          have hpos : 0 < i.val := 𝓍                  (fun h => hi (Fin.ext h))
          rw [dif_pos hpos, 𝓭                  hpos]
      rw [hshift, ← 𝕰                     ]
      apply 𝒴                rfl
      intro i _
      rw [hvS]
      simp only [Int.cast_sub, Int.cast_mul]
      split_ifs <;> ring
  · intro k
    induction k with
    | zero =>
      intro i
      rw [hv0, pow_zero]
      split_ifs <;> simp
    | succ k ih =>
      intro i
      rw [hvS]
      have h1 : |if h : 0 < i.val then v k ⟨i.val - 1, by omega⟩ else 0| ≤ (H₀ : ℤ) ^ k := by
        split_ifs
        · exact ih _
        · rw [abs_zero]; positivity
      have h2 : |v k ⟨d - 1, by omega⟩ * p.coeff i.val| ≤
          (H₀ : ℤ) ^ k * ((p.coeff i.val).natAbs : ℤ) := by
        rw [abs_mul, Int.abs_eq_natAbs (p.coeff i.val)]
        exact mul_le_mul_of_nonneg_right (ih _) (𝒢               _)
      have hcoeff : ((p.coeff i.val).natAbs : ℤ) ≤ (H₀ : ℤ) - 1 := by
        have hmem : i.val ∈ 𝒞            d := 𝒩.mpr                i.isLt
        have hle : (p.coeff i.val).natAbs ≤ ∑ j ∈ 𝒞            d, (p.coeff j).natAbs :=
          𝕱                    (f := fun j => (p.coeff j).natAbs) (fun _ _ => 𝔨           _) hmem
        have : (H₀ : ℤ) = 1 + (∑ j ∈ 𝒞            d, (p.coeff j).natAbs : ℕ) := by
          simp [H₀]
        omega
      calc |(if h : 0 < i.val then v k ⟨i.val - 1, by omega⟩ else 0) -
              v k ⟨d - 1, by omega⟩ * p.coeff i.val|
          ≤ |if h : 0 < i.val then v k ⟨i.val - 1, by omega⟩ else 0| +
              |v k ⟨d - 1, by omega⟩ * p.coeff i.val| := abs_sub _ _
        _ ≤ (H₀ : ℤ) ^ k + (H₀ : ℤ) ^ k * ((p.coeff i.val).natAbs : ℤ) := add_le_add h1 h2
        _ ≤ (H₀ : ℤ) ^ k + (H₀ : ℤ) ^ k * ((H₀ : ℤ) - 1) := by
            gcongr
        _ = (H₀ : ℤ) ^ (k + 1) := by ring

lemma liouville_bound {z : ℂ} (hz : IsIntegral ℤ z) :
    ∃ (D : ℕ) (H : ℝ), 1 ≤ D ∧ 1 ≤ H ∧
      ∀ (P : ℤ[X]),
        Polynomial.eval₂ (𝓇               ℂ) z P ≠ 0 →
        ∀ (B : ℝ), 0 ≤ B →
          (∀ i, ‖(P.coeff i : ℂ)‖ ≤ B) →
          1 ≤ ‖Polynomial.eval₂ (𝓇               ℂ) z P‖ *
            ((P.natDegree + 1 : ℝ) * B * H ^ P.natDegree) ^ (D - 1) := by
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  haveI : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional hz.tower_top
  haveI : NumberField K := NumberField.mk
  let zK : K := ⟨z, IntermediateField.subset_adjoin ℚ {z} rfl⟩
  have hzK_int : IsIntegral ℤ zK := by
    rcases hz with ⟨q, hqm, hqe⟩
    refine ⟨q, hqm, ?_⟩
    apply Subtype.ext
    simpa [zK, 𝒻                   , Polynomial.eval₂_eq_sum_range] using hqe
  let D := Module.finrank ℚ K
  have hD : 1 ≤ D := Module.finrank_pos.nat_succ_le
  let H := max 1 (NumberField.house zK)
  have hH : 1 ≤ H := le_max_left 1 _
  have hHz : NumberField.house zK ≤ H := le_max_right 1 _
  refine ⟨D, H, hD, hH, fun P hPne B hB hPB => ?_⟩
  let x : K := Polynomial.eval₂ (𝓇               K) zK P
  have hx_val : (x : ℂ) = Polynomial.eval₂ (𝓇               ℂ) z P := by
    simp only [x, Polynomial.eval₂_eq_sum_range]
    push_cast
    rfl
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hPne
    rw [← hx_val, h0]; rfl
  have hx_int : IsIntegral ℤ x := by
    rw [show x = ∑ i ∈ 𝒞            (P.natDegree + 1), (P.coeff i : K) * zK ^ i from
      Polynomial.eval₂_eq_sum_range _ _]
    apply IsIntegral.sum
    intro i _
    exact (isIntegral_intCast (R := ℤ) (P.coeff i)).mul (hzK_int.pow i)
  have hnorm_int : IsIntegral ℤ (𝓫            ℚ x) :=
    𝕫                       ℚ hx_int
  have hnorm_ne : 𝓫            ℚ x ≠ 0 := by
    intro h0
    exact hx_ne (𝕪.mp                        h0)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hm_ne : m ≠ 0 := by
    intro h0
    apply hnorm_ne
    rw [← hm, h0, map_zero]
  have hnorm_ge : (1 : ℝ) ≤ ‖𝓫            ℚ x‖ := by
    rw [← hm, ← Rat.norm_cast_real, eq_intCast, Rat.cast_intCast, 𝓅               , ← 𝓐           ]
    have : (1 : ℤ) ≤ |m| := 𝔣              hm_ne
    exact_mod_cast this
  have hhouse_x : NumberField.house x ≤ (P.natDegree + 1 : ℝ) * B * H ^ P.natDegree := by
    rw [show x = ∑ i ∈ 𝒞            (P.natDegree + 1), (P.coeff i : K) * zK ^ i from
      Polynomial.eval₂_eq_sum_range _ _]
    calc NumberField.house (∑ i ∈ 𝒞            (P.natDegree + 1), (P.coeff i : K) * zK ^ i)
        ≤ ∑ i ∈ 𝒞            (P.natDegree + 1), NumberField.house ((P.coeff i : K) * zK ^ i) :=
          NumberField.house_sum_le_sum_house _ _
      _ ≤ ∑ _i ∈ 𝒞            (P.natDegree + 1), B * H ^ P.natDegree := by
          apply 𝒲                
          intro i hi
          have hi_le : i ≤ P.natDegree := 𝓂.mp               (𝒩.mp                hi)
          calc NumberField.house ((P.coeff i : K) * zK ^ i)
              ≤ NumberField.house (P.coeff i : K) * NumberField.house (zK ^ i) :=
                NumberField.house_mul_le _ _
            _ ≤ B * H ^ i := by
                rw [NumberField.house_intCast]
                have hBi : ((|P.coeff i| : ℤ) : ℝ) ≤ B := by
                  simpa [𝓀                   , 𝓐           ] using hPB i
                have hHi : NumberField.house (zK ^ i) ≤ H ^ i :=
                  (NumberField.house_pow_le zK i).trans (pow_le_pow_left₀ (NumberField.house_nonneg _) hHz i)
                exact mul_le_mul hBi hHi (NumberField.house_nonneg _) hB
            _ ≤ B * H ^ P.natDegree := by
                gcongr
      _ = (P.natDegree + 1 : ℝ) * B * H ^ P.natDegree := by
          simp [mul_assoc]
  have hmain := NumberField.norm_norm_le_norm_mul_house_pow x K.val.toRingHom
  calc (1 : ℝ) ≤ ‖𝓫            ℚ x‖ := hnorm_ge
    _ ≤ ‖(K.val.toRingHom x)‖ * NumberField.house x ^ (D - 1) := hmain
    _ = ‖Polynomial.eval₂ (𝓇               ℂ) z P‖ * NumberField.house x ^ (D - 1) := by
        rw [← hx_val]; rfl
    _ ≤ ‖Polynomial.eval₂ (𝓇               ℂ) z P‖ *
          ((P.natDegree + 1 : ℝ) * B * H ^ P.natDegree) ^ (D - 1) := by
        gcongr
        exact NumberField.house_nonneg x

/-! Section 5: Complex analysis lemmas for Hermite extrapolation -/

lemma iteratedDeriv_sub_const_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) (t : ℕ) :
    iteratedDeriv (t + 1) (fun w => (w - c) * f w) c =
      (t + 1 : ℂ) * iteratedDeriv t f c := by
  have h1 : ContDiffAt ℂ (t + 1) (fun w : ℂ => w - c) c :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have h2 : ContDiffAt ℂ (t + 1) f c := (hf.contDiff (n := ⊤)).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul h1 h2]
  rw [𝒵                    1]
  · have hd1 : iteratedDeriv 1 (fun w : ℂ => w - c) c = 1 := by
      rw [iteratedDeriv_one, deriv_sub_const, deriv_id'']
    simp [hd1]
  · intro i hi hi1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · have hgt : 1 < i := Nat.lt_of_le_of_ne hpos (Ne.symm hi1)
      have hd0 : iteratedDeriv i (fun w : ℂ => w - c) c = 0 := by
        have h1' : (fun w : ℂ => w - c) = (fun w : ℂ => (w - c) ^ 1) := by ext w; simp
        rw [h1']
        have htr := congr_fun (iteratedDeriv_comp_sub_const i (fun w : ℂ => w ^ 1) c) c
        rw [htr, sub_self, iteratedDeriv_fun_pow_zero, if_neg hi1, 𝔁            ]
      simp [hd0]
  · intro h
    exfalso
    exact h (𝒩.mpr                (Nat.lt_succ_of_le (𝔡               1 t)))

lemma iteratedDeriv_mul_zero_of_all_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (c : ℂ) (T : ℕ)
    (h0 : ∀ t < T, iteratedDeriv t f c = 0) :
    ∀ t < T, iteratedDeriv t (fun w => f w * g w) c = 0 := by
  intro t ht
  have hf' : ContDiffAt ℂ t f c := (hf.contDiff (n := ⊤)).contDiffAt.of_le le_top
  have hg' : ContDiffAt ℂ t g c := (hg.contDiff (n := ⊤)).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul hf' hg']
  apply 𝓘                 
  intro i hi
  have hilt : i < T := lt_of_le_of_lt (𝓂.mp               (𝒩.mp                hi)) ht
  rw [h0 i hilt]
  simp

lemma iteratedDeriv_pow_sub_eq_zero {c : ℂ} {T t : ℕ} (ht : t < T) :
    iteratedDeriv t (fun w : ℂ => (w - c) ^ T) c = 0 := by
  have htrans : iteratedDeriv t (fun w : ℂ => (w - c) ^ T) c =
      iteratedDeriv t (fun w : ℂ => w ^ T) (c - c) := by
    have := iteratedDeriv_comp_sub_const t (fun w : ℂ => w ^ T) c
    exact congr_fun this c
  rw [htrans, sub_self, iteratedDeriv_fun_pow_zero, if_neg (ne_of_lt ht), 𝔁            ]

lemma div_single_linear_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ)
    (h0 : f c = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ w, f w = (w - c) * q w) := by
  refine ⟨dslope f c, ?_, fun w => ?_⟩
  · rw [← differentiableOn_univ]
    exact (𝕥                               𝕺              ).mpr hf.differentiableOn
  · have h := sub_smul_dslope f c w
    rw [h0, sub_zero, smul_eq_mul] at h
    exact h.symm

lemma div_pow_linear_single {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) (T : ℕ)
    (h0 : ∀ t < T, iteratedDeriv t f c = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ w, f w = (w - c) ^ T * q w) := by
  induction T generalizing f with
  | zero => exact ⟨f, hf, fun w => by simp⟩
  | succ T ih =>
    have hf0 : f c = 0 := by
      simpa using h0 0 (𝔚                T)
    obtain ⟨q₁, hq₁, hfq₁⟩ := div_single_linear_entire hf c hf0
    have hq₁_zero : ∀ t < T, iteratedDeriv t q₁ c = 0 := by
      intro t ht
      have hderiv : iteratedDeriv (t + 1) f c = (t + 1 : ℂ) * iteratedDeriv t q₁ c := by
        rw [show f = (fun w => (w - c) * q₁ w) from funext hfq₁]
        exact iteratedDeriv_sub_const_mul hq₁ c t
      have hzero : iteratedDeriv (t + 1) f c = 0 := h0 (t + 1) (Nat.succ_lt_succ ht)
      rw [hzero] at hderiv
      have hne : ((t + 1 : ℕ) : ℂ) ≠ 0 := 𝔛.mpr                (Nat.succ_ne_zero t)
      push_cast at hne
      exact (mul_eq_zero.mp hderiv.symm).resolve_left hne
    obtain ⟨q, hq, hq₁q⟩ := ih hq₁ hq₁_zero
    refine ⟨q, hq, fun w => ?_⟩
    rw [hfq₁ w, hq₁q w, pow_succ', mul_assoc]

lemma iteratedDeriv_zero_of_mul_nonzero {p q : ℂ → ℂ} (hp : Differentiable ℂ p)
    (hq : Differentiable ℂ q) (a : ℂ) (hpa : p a ≠ 0) (T : ℕ)
    (h0 : ∀ t < T, iteratedDeriv t (fun w => p w * q w) a = 0) :
    ∀ t < T, iteratedDeriv t q a = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have h1 := h0 t ht
    have hp' : ContDiffAt ℂ t p a := (hp.contDiff (n := ⊤)).contDiffAt.of_le le_top
    have hq' : ContDiffAt ℂ t q a := (hq.contDiff (n := ⊤)).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_mul hp' hq'] at h1
    rw [𝒵                    0] at h1
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, tsub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hpa
    · intro i hi hi0
      have hilt : t - i < t := Nat.sub_lt (𝓍                  (by
        intro ht0; subst ht0
        have := 𝒩.mp                hi; omega)) (𝓍                  hi0)
      rw [ih (t - i) hilt (lt_trans hilt ht)]
      simp
    · intro h; exact (h (𝒩.mpr                (𝔚                t))).elim

lemma div_prod_linear_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (r T : ℕ)
    (h0 : ∀ j < r, ∀ t < T, iteratedDeriv t f (j : ℂ) = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      ∀ w, f w = (∏ j ∈ 𝒞            r, (w - (j : ℂ)) ^ T) * Q w := by
  induction r generalizing f with
  | zero => exact ⟨f, hf, fun w => by simp⟩
  | succ r ih =>
    obtain ⟨q₁, hq₁, hfq₁⟩ := div_pow_linear_single hf (r : ℂ) T (h0 r (Nat.lt_succ_self r))
    have hq₁_zero : ∀ j < r, ∀ t < T, iteratedDeriv t q₁ (j : ℂ) = 0 := by
      intro j hj
      have hne : ((j : ℂ) - (r : ℂ)) ^ T ≠ 0 := by
        apply pow_ne_zero
        rw [sub_ne_zero]
        exact_mod_cast (ne_of_lt hj)
      apply iteratedDeriv_zero_of_mul_nonzero
        ((differentiable_id.sub_const (r : ℂ)).pow T) hq₁ (j : ℂ) hne T
      intro t ht
      change iteratedDeriv t (fun w => (w - (r : ℂ)) ^ T * q₁ w) (j : ℂ) = 0
      rw [show (fun w => (w - (r : ℂ)) ^ T * q₁ w) = f from (funext hfq₁).symm]
      exact h0 j (Nat.lt_succ_of_lt hj) t ht
    obtain ⟨Q, hQ, hq₁Q⟩ := ih hq₁ hq₁_zero
    refine ⟨Q, hQ, fun w => ?_⟩
    rw [𝕲                     , hfq₁ w, hq₁Q w]
    ring

lemma hermite_poly_exists {F : ℂ → ℂ} (hF : Differentiable ℂ F) (r T : ℕ) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (Merr : ℝ) (hMerr0 : 0 ≤ Merr)
    (hMerr : ∀ j < r, ∀ t < T, ‖iteratedDeriv t F (j : ℂ)‖ ≤ Merr) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      (∀ j < r, ∀ t < T, iteratedDeriv t P (j : ℂ) = iteratedDeriv t F (j : ℂ)) ∧
      (∀ B : ℝ, 1 ≤ B → ∀ w : ℂ, ‖w‖ ≤ B →
        ‖P w‖ ≤ (r : ℝ) * (T : ℝ) ^ 2 * (B + (r : ℝ)) ^ (r * T + T) *
          (2 : ℝ) ^ (r * T + T) * Merr) := by
  let G : ℕ → ℂ → ℂ := fun j w => ∏ i ∈ (𝒞            r).erase j, (w - (i : ℂ)) ^ T
  have hG_diff : ∀ j, Differentiable ℂ (G j) := by
    intro j
    apply Differentiable.fun_finsetProd
    intro i _
    exact (differentiable_id.sub_const (i : ℂ)).pow T
  have hG_ne_ball : ∀ j < r, ∀ w ∈ Metric.closedBall (j : ℂ) (1 / 2 : ℝ),
      ((1 / 2 : ℝ) ^ (r * T)) ≤ ‖G j w‖ := by
    intro j hj w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hprod_ge : ∏ _i ∈ (𝒞            r).erase j, ((1 / 2 : ℝ) ^ T) ≤
        ∏ i ∈ (𝒞            r).erase j, ‖(w - (i : ℂ)) ^ T‖ := by
      apply 𝓔                  
      · intro _ _; positivity
      · intro i hi
        have hij : i ≠ j := (𝒿.mp                hi).1
        have hdist : (1 : ℝ) ≤ ‖(j : ℂ) - (i : ℂ)‖ := by
          have h1 : (j : ℂ) - (i : ℂ) = (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) := by push_cast; rfl
          rw [h1, 𝓀                   , ← 𝓐           ]
          have hne : (j : ℤ) - (i : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij.symm)
          have : (1 : ℤ) ≤ |(j : ℤ) - (i : ℤ)| := 𝔣              hne
          exact_mod_cast this
        have hwi : (1 / 2 : ℝ) ≤ ‖w - (i : ℂ)‖ := by
          have htri : ‖(j : ℂ) - (i : ℂ)‖ ≤ ‖(j : ℂ) - w‖ + ‖w - (i : ℂ)‖ := by
            simpa using norm_add_le ((j : ℂ) - w) (w - (i : ℂ))
          rw [norm_sub_rev (j : ℂ) w] at htri
          linarith
        rw [norm_pow]
        exact pow_le_pow_left₀ (by norm_num) hwi T
    calc (1 / 2 : ℝ) ^ (r * T)
        ≤ (1 / 2 : ℝ) ^ (((𝒞            r).erase j).card * T) := by
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
          have hcard : ((𝒞            r).erase j).card ≤ r := by
            rw [𝓼                        (𝒩.mpr                hj), 𝓎                ]
            omega
          exact 𝓓                    T hcard
      _ = ∏ _i ∈ (𝒞            r).erase j, ((1 / 2 : ℝ) ^ T) := by
          rw [𝓚                , ← pow_mul, mul_comm T]
      _ ≤ ∏ i ∈ (𝒞            r).erase j, ‖(w - (i : ℂ)) ^ T‖ := hprod_ge
      _ = ‖G j w‖ := (norm_prod _ _).symm
  have hG_inv_diff : ∀ j < r, DiffContOnCl ℂ (fun w => (G j w)⁻¹) (Metric.ball (j : ℂ) (1 / 2)) := by
    intro j hj
    have hdiff_on : DifferentiableOn ℂ (fun w => (G j w)⁻¹) (Metric.closedBall (j : ℂ) (1 / 2)) := by
      intro w hw
      apply ((hG_diff j w).inv _).differentiableWithinAt
      have hpos : 0 < ‖G j w‖ := lt_of_lt_of_le (by positivity) (hG_ne_ball j hj w hw)
      exact norm_pos_iff.mp hpos
    exact ⟨hdiff_on.mono Metric.ball_subset_closedBall,
      hdiff_on.continuousOn.mono (by rw [closure_ball (j : ℂ) (by norm_num)])⟩
  have hG_inv_contDiff : ∀ j < r, ∀ n : ℕ, ContDiffAt ℂ n (fun w => (G j w)⁻¹) (j : ℂ) := by
    intro j hj n
    have hopen : IsOpen (Metric.ball (j : ℂ) (1 / 2)) := Metric.isOpen_ball
    have hmem : (j : ℂ) ∈ Metric.ball (j : ℂ) (1 / 2) := Metric.mem_ball_self (by norm_num)
    have hcd : ContDiffOn ℂ ⊤ (fun w => (G j w)⁻¹) (Metric.ball (j : ℂ) (1 / 2)) :=
      (hG_inv_diff j hj).differentiableOn.contDiffOn hopen
    exact (hcd.contDiffAt (hopen.mem_nhds hmem)).of_le le_top
  let Q : ℕ → ℂ → ℂ := fun j w =>
    ∑ m ∈ 𝒞            T,
      (iteratedDeriv m (fun u => F u * (G j u)⁻¹) (j : ℂ) / (m.factorial : ℂ)) * (w - (j : ℂ)) ^ m
  let P : ℂ → ℂ := fun w => ∑ j ∈ 𝒞            r, G j w * Q j w
  have hQ_diff : ∀ j, Differentiable ℂ (Q j) := by
    intro j
    apply Differentiable.fun_sum
    intro m _
    exact (differentiable_const _).mul ((differentiable_id.sub_const (j : ℂ)).pow m)
  have hP_diff : Differentiable ℂ P := by
    apply Differentiable.fun_sum
    intro j _
    exact (hG_diff j).mul (hQ_diff j)
  refine ⟨P, hP_diff, ?_, ?_⟩
  · intro i hi t ht
    have hsum_deriv : iteratedDeriv t P (i : ℂ) =
        ∑ j ∈ 𝒞            r, iteratedDeriv t (fun w => G j w * Q j w) (i : ℂ) := by
      have hcd : ∀ j ∈ 𝒞            r, ContDiffAt ℂ t (fun w => G j w * Q j w) (i : ℂ) := by
        intro j _
        exact (((hG_diff j).mul (hQ_diff j)).contDiff (n := ⊤)).contDiffAt.of_le le_top
      exact iteratedDeriv_fun_sum hcd
    rw [hsum_deriv, 𝒵                    i]
    · have hQ_deriv : ∀ m < T, iteratedDeriv m (Q i) (i : ℂ) =
          iteratedDeriv m (fun u => F u * (G i u)⁻¹) (i : ℂ) := by
        intro m hm
        have hcdQ : ∀ k ∈ 𝒞            T,
            ContDiffAt ℂ m (fun w => (iteratedDeriv k (fun u => F u * (G i u)⁻¹) (i : ℂ) /
              (k.factorial : ℂ)) * (w - (i : ℂ)) ^ k) (i : ℂ) := by
          intro k _
          exact (((differentiable_const _).mul ((differentiable_id.sub_const (i : ℂ)).pow k)).contDiff
            (n := ⊤)).contDiffAt.of_le le_top
        rw [iteratedDeriv_fun_sum hcdQ, 𝒵                    m]
        · rw [iteratedDeriv_const_mul_field]
          have hpow : iteratedDeriv m (fun w : ℂ => (w - (i : ℂ)) ^ m) (i : ℂ) = (m.factorial : ℂ) := by
            have htr := congr_fun (iteratedDeriv_comp_sub_const m (fun w : ℂ => w ^ m) (i : ℂ)) (i : ℂ)
            rw [htr, sub_self, iteratedDeriv_fun_pow_zero, if_pos rfl]
          rw [hpow, div_mul_cancel₀ _ (𝔛.mpr                (Nat.factorial_ne_zero m))]
        · intro k _ hkm
          rw [iteratedDeriv_const_mul_field]
          have hpow : iteratedDeriv m (fun w : ℂ => (w - (i : ℂ)) ^ k) (i : ℂ) = 0 := by
            have htr := congr_fun (iteratedDeriv_comp_sub_const m (fun w : ℂ => w ^ k) (i : ℂ)) (i : ℂ)
            rw [htr, sub_self, iteratedDeriv_fun_pow_zero, if_neg (Ne.symm hkm), 𝔁            ]
          rw [hpow, mul_zero]
        · intro h; exact (h (𝒩.mpr                hm)).elim
      have hcdG : ContDiffAt ℂ t (G i) (i : ℂ) := ((hG_diff i).contDiff (n := ⊤)).contDiffAt.of_le le_top
      have hcdQ : ContDiffAt ℂ t (Q i) (i : ℂ) := ((hQ_diff i).contDiff (n := ⊤)).contDiffAt.of_le le_top
      have hcdFG : ContDiffAt ℂ t (fun u => F u * (G i u)⁻¹) (i : ℂ) :=
        ((hF.contDiff (n := ⊤)).contDiffAt.of_le le_top).mul (hG_inv_contDiff i hi t)
      rw [iteratedDeriv_fun_mul hcdG hcdQ]
      have hcongr : ∑ k ∈ 𝒞            (t + 1),
          (t.choose k : ℂ) * iteratedDeriv k (G i) (i : ℂ) * iteratedDeriv (t - k) (Q i) (i : ℂ) =
          ∑ k ∈ 𝒞            (t + 1),
          (t.choose k : ℂ) * iteratedDeriv k (G i) (i : ℂ) *
            iteratedDeriv (t - k) (fun u => F u * (G i u)⁻¹) (i : ℂ) := by
        apply 𝒴                rfl
        intro k _
        rw [hQ_deriv (t - k) (lt_of_le_of_lt (𝓽          t k) ht)]
      rw [hcongr, ← iteratedDeriv_fun_mul hcdG hcdFG]
      apply Filter.EventuallyEq.iteratedDeriv_eq
      filter_upwards [Metric.ball_mem_nhds (i : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      have hGu_ne : G i u ≠ 0 := by
        have hpos : 0 < ‖G i u‖ :=
          lt_of_lt_of_le (by positivity) (hG_ne_ball i hi u (Metric.ball_subset_closedBall hu))
        exact norm_pos_iff.mp hpos
      simp [mul_left_comm, mul_inv_cancel₀ hGu_ne]
    · intro j hj hji
      have hmem : i ∈ (𝒞            r).erase j :=
        𝒿.mpr                ⟨hji.symm, 𝒩.mpr                hi⟩
      let rest : ℂ → ℂ := fun w => ∏ k ∈ ((𝒞            r).erase j).erase i, (w - (k : ℂ)) ^ T
      have hrest_diff : Differentiable ℂ rest := by
        apply Differentiable.fun_finsetProd
        intro k _
        exact (differentiable_id.sub_const (k : ℂ)).pow T
      have hfactor : (fun w => G j w * Q j w) =
          (fun w => (w - (i : ℂ)) ^ T * (rest w * Q j w)) := by
        ext w
        simp only [G, rest]
        rw [← 𝕵                     _ _ hmem, mul_assoc]
      rw [hfactor]
      exact iteratedDeriv_mul_zero_of_all_zero ((differentiable_id.sub_const (i : ℂ)).pow T)
        (hrest_diff.mul (hQ_diff j)) (i : ℂ) T (fun s hs => iteratedDeriv_pow_sub_eq_zero hs) t ht
    · intro h; exact (h (𝒩.mpr                hi)).elim
  · intro B hB w hw
    have hcoeff_bound : ∀ j < r, ∀ m < T,
        ‖iteratedDeriv m (fun u => F u * (G j u)⁻¹) (j : ℂ) / (m.factorial : ℂ)‖ ≤
          (T : ℝ) * (2 : ℝ) ^ (r * T + T) * Merr := by
      intro j hj m hm
      have hcdF : ContDiffAt ℂ m F (j : ℂ) := (hF.contDiff (n := ⊤)).contDiffAt.of_le le_top
      have hcdGi : ContDiffAt ℂ m (fun u => (G j u)⁻¹) (j : ℂ) := hG_inv_contDiff j hj m
      rw [iteratedDeriv_fun_mul hcdF hcdGi, norm_div, 𝒱                   ]
      have hsum_le : ‖∑ k ∈ 𝒞            (m + 1),
          (m.choose k : ℂ) * iteratedDeriv k F (j : ℂ) *
            iteratedDeriv (m - k) (fun u => (G j u)⁻¹) (j : ℂ)‖ ≤
          (m.factorial : ℝ) * ((T : ℝ) * (2 : ℝ) ^ (r * T + T) * Merr) := by
        calc ‖∑ k ∈ 𝒞            (m + 1),
              (m.choose k : ℂ) * iteratedDeriv k F (j : ℂ) *
                iteratedDeriv (m - k) (fun u => (G j u)⁻¹) (j : ℂ)‖
            ≤ ∑ k ∈ 𝒞            (m + 1),
              ‖(m.choose k : ℂ) * iteratedDeriv k F (j : ℂ) *
                iteratedDeriv (m - k) (fun u => (G j u)⁻¹) (j : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ 𝒞            (m + 1),
              (m.factorial : ℝ) * (2 : ℝ) ^ (r * T + T) * Merr := by
              apply 𝒲                
              intro k hk
              have hkm : k ≤ m := 𝓂.mp               (𝒩.mp                hk)
              have hkT : k < T := lt_of_le_of_lt hkm hm
              have hGi_le : ‖iteratedDeriv (m - k) (fun u => (G j u)⁻¹) (j : ℂ)‖ ≤
                  ((m - k).factorial : ℝ) * (2 : ℝ) ^ (r * T) / (1 / 2 : ℝ) ^ (m - k) := by
                apply 𝒹                                                          (m - k) (by norm_num)
                  (hG_inv_diff j hj)
                intro u hu
                rw [norm_inv]
                have hGu := hG_ne_ball j hj u (Metric.sphere_subset_closedBall hu)
                have hinv : (‖G j u‖)⁻¹ ≤ ((1 / 2 : ℝ) ^ (r * T))⁻¹ :=
                  inv_anti₀ (by positivity) hGu
                simpa [one_div] using hinv
              have hGi_le2 : ‖iteratedDeriv (m - k) (fun u => (G j u)⁻¹) (j : ℂ)‖ ≤
                  ((m - k).factorial : ℝ) * (2 : ℝ) ^ (r * T + T) := by
                calc ‖iteratedDeriv (m - k) (fun u => (G j u)⁻¹) (j : ℂ)‖
                    ≤ ((m - k).factorial : ℝ) * (2 : ℝ) ^ (r * T) / (1 / 2 : ℝ) ^ (m - k) := hGi_le
                  _ = ((m - k).factorial : ℝ) * (2 : ℝ) ^ (r * T + (m - k)) := by
                      rw [one_div, inv_pow, div_inv_eq_mul, mul_assoc, ← pow_add]
                  _ ≤ ((m - k).factorial : ℝ) * (2 : ℝ) ^ (r * T + T) := by
                      gcongr
                      · norm_num
                      · omega
              have hchoose_fac : (m.choose k : ℝ) * ((m - k).factorial : ℝ) ≤ (m.factorial : ℝ) := by
                have h1 : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
                  Nat.choose_mul_factorial_mul_factorial hkm
                have h2 : m.choose k * (m - k).factorial ≤ m.factorial := by
                  calc m.choose k * (m - k).factorial
                      ≤ m.choose k * (m - k).factorial * k.factorial :=
                        Nat.le_mul_of_pos_right _ (𝔗                 k)
                    _ = m.factorial := by linarith
                exact_mod_cast h2
              rw [norm_mul, norm_mul, 𝒱                   ]
              calc (m.choose k : ℝ) * ‖iteratedDeriv k F (j : ℂ)‖ *
                    ‖iteratedDeriv (m - k) (fun u => (G j u)⁻¹) (j : ℂ)‖
                  ≤ (m.choose k : ℝ) * Merr * (((m - k).factorial : ℝ) * (2 : ℝ) ^ (r * T + T)) := by
                    gcongr
                    exact hMerr j hj k hkT
                _ = ((m.choose k : ℝ) * ((m - k).factorial : ℝ)) * (2 : ℝ) ^ (r * T + T) * Merr := by ring
                _ ≤ (m.factorial : ℝ) * (2 : ℝ) ^ (r * T + T) * Merr := by gcongr
          _ = ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (2 : ℝ) ^ (r * T + T) * Merr) := by
              simp [𝒾               , nsmul_eq_mul]
          _ ≤ (T : ℝ) * ((m.factorial : ℝ) * (2 : ℝ) ^ (r * T + T) * Merr) := by
              gcongr
              exact_mod_cast hm
          _ = (m.factorial : ℝ) * ((T : ℝ) * (2 : ℝ) ^ (r * T + T) * Merr) := by ring
      rw [div_le_iff₀ (Nat.cast_pos.mpr (𝔗                 m))]
      linarith
    have hBr : 1 ≤ B + (r : ℝ) := by linarith
    have hGj_le : ∀ j < r, ‖G j w‖ ≤ (B + (r : ℝ)) ^ (r * T) := by
      intro j hj
      calc ‖G j w‖ = ∏ i ∈ (𝒞            r).erase j, ‖(w - (i : ℂ)) ^ T‖ := norm_prod _ _
        _ ≤ ∏ _i ∈ (𝒞            r).erase j, (B + (r : ℝ)) ^ T := by
            apply 𝓔                  
            · intro _ _; positivity
            · intro i hi
              have hir : i < r := 𝒩.mp                (𝕶                       hi)
              rw [norm_pow]
              apply pow_le_pow_left₀ (norm_nonneg _)
              calc ‖w - (i : ℂ)‖ ≤ ‖w‖ + ‖(i : ℂ)‖ := norm_sub_le _ _
                _ ≤ B + (r : ℝ) := by
                    rw [𝒱                   ]
                    have : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hir.le
                    linarith
        _ = (B + (r : ℝ)) ^ (((𝒞            r).erase j).card * T) := by
            rw [𝓚                , ← pow_mul, mul_comm T]
        _ ≤ (B + (r : ℝ)) ^ (r * T) := by
            apply pow_le_pow_right₀ hBr
            have hcard : ((𝒞            r).erase j).card ≤ r := by
              rw [𝓼                        (𝒩.mpr                hj), 𝓎                ]
              omega
            exact 𝓓                    T hcard
    have hQj_le : ∀ j < r, ‖Q j w‖ ≤
        (T : ℝ) ^ 2 * (B + (r : ℝ)) ^ T * (2 : ℝ) ^ (r * T + T) * Merr := by
      intro j hj
      calc ‖Q j w‖
          ≤ ∑ m ∈ 𝒞            T,
              ‖(iteratedDeriv m (fun u => F u * (G j u)⁻¹) (j : ℂ) / (m.factorial : ℂ)) *
                (w - (j : ℂ)) ^ m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ 𝒞            T,
              ((T : ℝ) * (2 : ℝ) ^ (r * T + T) * Merr) * (B + (r : ℝ)) ^ T := by
            apply 𝒲                
            intro m hm
            have hmT : m < T := 𝒩.mp                hm
            rw [norm_mul, norm_pow]
            apply mul_le_mul (hcoeff_bound j hj m hmT)
            · calc ‖w - (j : ℂ)‖ ^ m ≤ (B + (r : ℝ)) ^ m := by
                    apply pow_le_pow_left₀ (norm_nonneg _)
                    calc ‖w - (j : ℂ)‖ ≤ ‖w‖ + ‖(j : ℂ)‖ := norm_sub_le _ _
                      _ ≤ B + (r : ℝ) := by
                          rw [𝒱                   ]
                          have : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj.le
                          linarith
                _ ≤ (B + (r : ℝ)) ^ T := pow_le_pow_right₀ hBr hmT.le
            · positivity
            · positivity
        _ = (T : ℝ) ^ 2 * (B + (r : ℝ)) ^ T * (2 : ℝ) ^ (r * T + T) * Merr := by
            simp [𝒾               , nsmul_eq_mul]; ring
    calc ‖P w‖ ≤ ∑ j ∈ 𝒞            r, ‖G j w * Q j w‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ 𝒞            r,
            (B + (r : ℝ)) ^ (r * T) *
              ((T : ℝ) ^ 2 * (B + (r : ℝ)) ^ T * (2 : ℝ) ^ (r * T + T) * Merr) := by
          apply 𝒲                
          intro j hj
          have hjr : j < r := 𝒩.mp                hj
          rw [norm_mul]
          exact mul_le_mul (hGj_le j hjr) (hQj_le j hjr) (norm_nonneg _) (by positivity)
      _ = (r : ℝ) * (T : ℝ) ^ 2 * (B + (r : ℝ)) ^ (r * T + T) *
            (2 : ℝ) ^ (r * T + T) * Merr := by
          simp only [𝒾               , 𝓎                , nsmul_eq_mul]
          rw [pow_add]
          ring

lemma extrapolation_deriv_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) (r T t₀ : ℕ)
    (hr : 1 ≤ r) (hT : 1 ≤ T) (Merr MF : ℝ) (hMerr0 : 0 ≤ Merr) (hMF0 : 0 ≤ MF)
    (hMerr : ∀ j < r, ∀ t < T, ‖iteratedDeriv t F (j : ℂ)‖ ≤ Merr)
    (hMF : ∀ w : ℂ, ‖w‖ = 9 * (r : ℝ) → ‖F w‖ ≤ MF) :
    ‖iteratedDeriv t₀ F (r : ℂ)‖ ≤
      (t₀.factorial : ℝ) *
        (MF / (4 : ℝ) ^ (r * T) +
          2 * ((r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) *
            (2 : ℝ) ^ (r * T + T) * Merr)) := by
  obtain ⟨P, hP_diff, hP_eq, hP_le⟩ := hermite_poly_exists hF r T hr hT Merr hMerr0 hMerr
  let MP : ℝ := (r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) *
    (2 : ℝ) ^ (r * T + T) * Merr
  have hMP0 : 0 ≤ MP := by positivity
  have hP_ball : ∀ w : ℂ, ‖w‖ ≤ 9 * (r : ℝ) → ‖P w‖ ≤ MP := by
    intro w hw
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h9r : 1 ≤ 9 * (r : ℝ) := by linarith
    have h := hP_le (9 * (r : ℝ)) h9r w hw
    have h10 : 9 * (r : ℝ) + (r : ℝ) = 10 * (r : ℝ) := by ring
    rwa [h10] at h
  let H : ℂ → ℂ := fun w => F w - P w
  have hH_diff : Differentiable ℂ H := hF.sub hP_diff
  have hH_zero : ∀ j < r, ∀ t < T, iteratedDeriv t H (j : ℂ) = 0 := by
    intro j hj t ht
    have hcdF : ContDiffAt ℂ t F (j : ℂ) := (hF.contDiff (n := ⊤)).contDiffAt.of_le le_top
    have hcdP : ContDiffAt ℂ t P (j : ℂ) := (hP_diff.contDiff (n := ⊤)).contDiffAt.of_le le_top
    rw [show H = F - P from rfl, iteratedDeriv_sub hcdF hcdP, hP_eq j hj t ht, sub_self]
  obtain ⟨Q, hQ_diff, hHQ⟩ := div_prod_linear_entire hH_diff r T hH_zero
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hQ_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) (9 * (r : ℝ)),
      ‖Q w‖ ≤ (MF + MP) / (8 * (r : ℝ)) ^ (r * T) := by
    intro w hw
    have hU : Bornology.IsBounded (Metric.ball (0 : ℂ) (9 * (r : ℝ))) := Metric.isBounded_ball
    have hcl : w ∈ closure (Metric.ball (0 : ℂ) (9 * (r : ℝ))) := by
      rwa [closure_ball (0 : ℂ) (by positivity)]
    apply 𝕛                                              hU hQ_diff.diffContOnCl _ hcl
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) (by positivity), Metric.mem_sphere, dist_zero_right] at hζ
    have hprod_ge : (8 * (r : ℝ)) ^ (r * T) ≤ ‖∏ j ∈ 𝒞            r, (ζ - (j : ℂ)) ^ T‖ := by
      rw [norm_prod]
      calc (8 * (r : ℝ)) ^ (r * T)
          = ∏ _j ∈ 𝒞            r, (8 * (r : ℝ)) ^ T := by
              rw [𝓚                , 𝓎                , ← pow_mul, mul_comm T r]
        _ ≤ ∏ j ∈ 𝒞            r, ‖(ζ - (j : ℂ)) ^ T‖ := by
              apply 𝓔                  
              · intro _ _; positivity
              · intro j hj
                rw [norm_pow]
                apply pow_le_pow_left₀ (by positivity)
                have hjr : (j : ℝ) ≤ (r : ℝ) := by
                  exact_mod_cast (𝒩.mp                hj).le
                have htri : ‖ζ‖ - ‖(j : ℂ)‖ ≤ ‖ζ - (j : ℂ)‖ := norm_sub_norm_le _ _
                rw [hζ, 𝒱                   ] at htri
                linarith
    have hHζ : ‖H ζ‖ ≤ MF + MP := by
      calc ‖F ζ - P ζ‖ ≤ ‖F ζ‖ + ‖P ζ‖ := norm_sub_le _ _
        _ ≤ MF + MP := add_le_add (hMF ζ hζ) (hP_ball ζ hζ.le)
    have hprod_mul : ‖∏ j ∈ 𝒞            r, (ζ - (j : ℂ)) ^ T‖ * ‖Q ζ‖ = ‖H ζ‖ := by
      rw [← norm_mul, ← hHQ ζ]
    rw [le_div_iff₀ (by positivity)]
    calc ‖Q ζ‖ * (8 * (r : ℝ)) ^ (r * T)
        = (8 * (r : ℝ)) ^ (r * T) * ‖Q ζ‖ := mul_comm _ _
      _ ≤ ‖∏ j ∈ 𝒞            r, (ζ - (j : ℂ)) ^ T‖ * ‖Q ζ‖ :=
          mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)
      _ = ‖H ζ‖ := hprod_mul
      _ ≤ MF + MP := hHζ
  have hH_sphere : ∀ w ∈ Metric.sphere (r : ℂ) 1, ‖H w‖ ≤ (MF + MP) / (4 : ℝ) ^ (r * T) := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hw_norm : ‖w‖ ≤ 9 * (r : ℝ) := by
      have h1 : ‖w‖ ≤ ‖w - (r : ℂ)‖ + ‖(r : ℂ)‖ := by
        simpa using norm_add_le (w - (r : ℂ)) (r : ℂ)
      rw [hw, 𝒱                   ] at h1
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hw_mem : w ∈ Metric.closedBall (0 : ℂ) (9 * (r : ℝ)) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm
    have hprod_le : ‖∏ j ∈ 𝒞            r, (w - (j : ℂ)) ^ T‖ ≤ (2 * (r : ℝ)) ^ (r * T) := by
      rw [norm_prod]
      calc ∏ j ∈ 𝒞            r, ‖(w - (j : ℂ)) ^ T‖
          ≤ ∏ _j ∈ 𝒞            r, (2 * (r : ℝ)) ^ T := by
            apply 𝓔                  
            · intro _ _; positivity
            · intro j hj
              rw [norm_pow]
              apply pow_le_pow_left₀ (norm_nonneg _)
              have h1 : ‖w - (j : ℂ)‖ ≤ ‖w - (r : ℂ)‖ + ‖(r : ℂ) - (j : ℂ)‖ := by
                simpa using norm_add_le (w - (r : ℂ)) ((r : ℂ) - (j : ℂ))
              have h2 : ‖(r : ℂ) - (j : ℂ)‖ ≤ (r : ℝ) := by
                have hjr : j ≤ r := (𝒩.mp                hj).le
                have : (r : ℂ) - (j : ℂ) = ((r - j : ℕ) : ℂ) := by
                  rw [Nat.cast_sub hjr]
                rw [this, 𝒱                   ]
                exact_mod_cast 𝓽          r j
              have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              linarith
        _ = (2 * (r : ℝ)) ^ (r * T) := by
            rw [𝓚                , 𝓎                , ← pow_mul, mul_comm T r]
    rw [hHQ w, norm_mul]
    calc ‖∏ j ∈ 𝒞            r, (w - (j : ℂ)) ^ T‖ * ‖Q w‖
        ≤ (2 * (r : ℝ)) ^ (r * T) * ((MF + MP) / (8 * (r : ℝ)) ^ (r * T)) :=
          mul_le_mul hprod_le (hQ_bound w hw_mem) (norm_nonneg _) (by positivity)
      _ = (MF + MP) / (4 : ℝ) ^ (r * T) := by
          have h8 : (8 * (r : ℝ)) ^ (r * T) = (4 : ℝ) ^ (r * T) * (2 * (r : ℝ)) ^ (r * T) := by
            rw [← mul_pow]; ring
          rw [h8]
          have hne : (2 * (r : ℝ)) ^ (r * T) ≠ 0 := by positivity
          field_simp [hne]
  have hH_deriv : ‖iteratedDeriv t₀ H (r : ℂ)‖ ≤
      (t₀.factorial : ℝ) * ((MF + MP) / (4 : ℝ) ^ (r * T)) := by
    have h := 𝒹                                                          t₀ zero_lt_one
      hH_diff.diffContOnCl hH_sphere
    simpa using h
  have hP_deriv : ‖iteratedDeriv t₀ P (r : ℂ)‖ ≤ (t₀.factorial : ℝ) * MP := by
    have h := 𝒹                                                          t₀ zero_lt_one
      hP_diff.diffContOnCl (fun w hw => by
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        apply hP_ball w
        have h1 : ‖w‖ ≤ ‖w - (r : ℂ)‖ + ‖(r : ℂ)‖ := by
          simpa using norm_add_le (w - (r : ℂ)) (r : ℂ)
        rw [hw, 𝒱                   ] at h1
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith)
    simpa using h
  have hF_eq : F = H + P := by ext w; simp [H]
  have hcdH : ContDiffAt ℂ t₀ H (r : ℂ) := (hH_diff.contDiff (n := ⊤)).contDiffAt.of_le le_top
  have hcdP : ContDiffAt ℂ t₀ P (r : ℂ) := (hP_diff.contDiff (n := ⊤)).contDiffAt.of_le le_top
  rw [hF_eq, iteratedDeriv_add hcdH hcdP]
  have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ (r * T) := one_le_pow₀ (by norm_num)
  have hMP_div : MP / (4 : ℝ) ^ (r * T) ≤ MP := div_le_self hMP0 h4ge
  calc ‖iteratedDeriv t₀ H (r : ℂ) + iteratedDeriv t₀ P (r : ℂ)‖
      ≤ ‖iteratedDeriv t₀ H (r : ℂ)‖ + ‖iteratedDeriv t₀ P (r : ℂ)‖ := norm_add_le _ _
    _ ≤ (t₀.factorial : ℝ) * ((MF + MP) / (4 : ℝ) ^ (r * T)) + (t₀.factorial : ℝ) * MP :=
        add_le_add hH_deriv hP_deriv
    _ = (t₀.factorial : ℝ) * (MF / (4 : ℝ) ^ (r * T) + MP / (4 : ℝ) ^ (r * T) + MP) := by ring
    _ ≤ (t₀.factorial : ℝ) * (MF / (4 : ℝ) ^ (r * T) + 2 * MP) :=
        mul_le_mul_of_nonneg_left (by linarith) (𝒢               _)

/-! Section 6: Vandermonde zero-forcing lemma -/

lemma poly_eval_zero_imp_coeff_zero {M : ℕ} (x : Fin M → ℂ) (hx : 𝓗                  x)
    (u : Fin M → ℂ) (h0 : ∀ j : Fin M, ∑ b : Fin M, u b * (x j) ^ (b : ℕ) = 0) :
    ∀ b : Fin M, u b = 0 := by
  let P : ℂ[X] := ∑ b : Fin M, 𝒽            (u b) * 𝒶            ^ (b : ℕ)
  have hcoeff : ∀ b : Fin M, P.coeff (b : ℕ) = u b := by
    intro b
    simp only [P, 𝓰                         , 𝓹                     , 𝓸                     ]
    rw [𝒵                    b]
    · simp
    · intro b' _ hb'
      have hne : (b : ℕ) ≠ (b' : ℕ) := fun h => hb' (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (𝒳               b)).elim
  have hP0 : P = 0 := by
    by_contra hPne
    have hdeg : P.natDegree < M := by
      have hle : P.natDegree ≤ 𝒷.sup           (fun b : Fin M => (𝒽            (u b) * 𝒶            ^ (b : ℕ)).natDegree) :=
        𝔫                           _ _
      by_cases hM0 : M = 0
      · subst hM0; exact absurd (by simp [P]) hPne
      · have hsup : 𝒷.sup           (fun b : Fin M => (𝒽            (u b) * 𝒶            ^ (b : ℕ)).natDegree) < M := by
          rw [𝕬                 (𝓍                  hM0)]
          intro b _
          calc (𝒽            (u b) * 𝒶            ^ (b : ℕ)).natDegree
              ≤ (𝒽            (u b)).natDegree + (𝒶            ^ (b : ℕ)).natDegree :=
                𝓯                          
            _ = 0 + (b : ℕ) := by simp
            _ < M := by simpa using b.isLt
        exact lt_of_le_of_lt hle hsup
    let S : Finset ℂ := 𝒷.image           x
    have hScard : S.card = M := by
      rw [𝕸                              _ hx, 𝕹              ]
    have hSsub : S.val ≤ P.roots := by
      rw [𝕄                    ]
      intro a
      by_cases ha : a ∈ S
      · have hcnt : 𝔒              a S.val ≤ 1 := 𝕃.mp                               S.nodup a
        obtain ⟨j, _, rfl⟩ := 𝕷.mp                ha
        have hroot : P.IsRoot (x j) := by
          simp only [𝔃                , P, 𝔴                        , 𝔲                  ,
            𝓧                , 𝔱                  , 𝓦                ]
          exact h0 j
        exact le_trans hcnt (𝕂.mpr                             ((𝓺                    hPne).mpr hroot))
      · have hcnt : 𝔒              a S.val = 0 := by
          rw [𝕆                     ]
          exact ha
        rw [hcnt]
        exact 𝔨           _
    have hle_card : S.card ≤ P.roots.card := 𝕌                     hSsub
    have hroots_le : P.roots.card ≤ P.natDegree := 𝔷                      P
    omega
  intro b
  rw [← hcoeff b, hP0, 𝔶                    ]

lemma transpose_vandermonde_zero {L : ℕ} (x : Fin L → ℂ) (hx : 𝓗                  x)
    (u : Fin L → ℂ) (h0 : ∀ t < L, ∑ a : Fin L, u a * (x a) ^ t = 0) :
    ∀ a : Fin L, u a = 0 := by
  intro a₀
  let Q : ℂ[X] := ∏ a ∈ 𝒷.erase           a₀, (𝒶            - 𝒽            (x a))
  have hQdeg : Q.natDegree < L := by
    have hle : Q.natDegree ≤ ∑ a ∈ 𝒷.erase           a₀, (𝒶            - 𝒽            (x a)).natDegree :=
      𝔬                            _ _
    have hsum : ∑ a ∈ 𝒷.erase           a₀, (𝒶            - 𝒽            (x a)).natDegree = L - 1 := by
      simp [𝔭                           ]
    have hLpos : 0 < L := 𝓍                  (Fin.pos a₀).ne' |> fun _ => by exact a₀.pos
    omega
  have hQeval : ∑ a : Fin L, u a * Q.eval (x a) = 0 := by
    have hQeq : ∀ w : ℂ, Q.eval w = ∑ t ∈ 𝒞            L, Q.coeff t * w ^ t := by
      intro w
      rw [𝔵                             hQdeg]
    simp_rw [hQeq, 𝓃             ]
    rw [𝓒              ]
    apply 𝓘                 
    intro t ht
    have hmul : ∑ a : Fin L, u a * (Q.coeff t * (x a) ^ t) =
        Q.coeff t * ∑ a : Fin L, u a * (x a) ^ t := by
      rw [𝓃             ]
      apply 𝒴                rfl
      intro a _; ring
    rw [hmul, h0 t (𝒩.mp                ht), mul_zero]
  rw [𝒵                    a₀] at hQeval
  · have hQne : Q.eval (x a₀) ≠ 0 := by
      simp only [Q, 𝓻                   , 𝓾                  , 𝓦                , 𝓧                ]
      rw [𝕳                      ]
      intro a ha
      have hne : a ≠ a₀ := (𝒿.mp                ha).1
      exact sub_ne_zero.mpr (fun h => hne (hx h.symm))
    exact (mul_eq_zero.mp hQeval).resolve_right hQne
  · intro a _ ha
    have hmem : a ∈ 𝒷.erase           a₀ := 𝒿.mpr                ⟨ha, 𝒳               a⟩
    have hQa : Q.eval (x a) = 0 := by
      simp only [Q, 𝓻                   , 𝓾                  , 𝓦                , 𝓧                ]
      exact 𝕴                   hmem (sub_self (x a))
    rw [hQa, mul_zero]
  · intro h; exact (h (𝒳               a₀)).elim

lemma coeffs_zero_of_all_eval_zero {L M T : ℕ} (hLT : L ≤ T) {n : ℕ} (hn : 0 < n) (k : ℤ)
    {z : ℂ} (hz0 : z ≠ 0) (hz_nru : ∀ m : ℕ, 0 < m → z ^ m ≠ 1)
    (c : Fin L → Fin M → ℤ)
    (h0 : ∀ j < M, ∀ t < T,
      ∑ a : Fin L, ∑ b : Fin M, (c a b : ℂ) * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) ^ t *
        z ^ ((b : ℕ) * j) = 0) :
    ∀ a b, c a b = 0 := by
  have hz_inj : 𝓗                  (fun j : Fin M => z ^ (j : ℕ)) := by
    intro j₁ j₂ heq
    dsimp only at heq
    by_contra hne
    have hval : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h1 : z ^ ((j₂ : ℕ) - (j₁ : ℕ)) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (j₁ : ℕ) hz0)
        rw [← pow_add, add_tsub_cancel_of_le hlt.le, mul_one, heq]
      exact hz_nru ((j₂ : ℕ) - (j₁ : ℕ)) (𝓛                 hlt) h1
    · have h1 : z ^ ((j₁ : ℕ) - (j₂ : ℕ)) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (j₂ : ℕ) hz0)
        rw [← pow_add, add_tsub_cancel_of_le hgt.le, mul_one, ← heq]
      exact hz_nru ((j₁ : ℕ) - (j₂ : ℕ)) (𝓛                 hgt) h1
  have hstep1 : ∀ t < T, ∀ b : Fin M,
      ∑ a : Fin L, (c a b : ℂ) * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) ^ t = 0 := by
    intro t ht
    apply poly_eval_zero_imp_coeff_zero (fun j : Fin M => z ^ (j : ℕ)) hz_inj
    intro j
    have h := h0 j.val j.isLt t ht
    rw [𝓒              ] at h
    convert h using 1
    apply 𝒴                rfl
    intro b _
    rw [𝓣             ]
    apply 𝒴                rfl
    intro a _
    rw [← pow_mul, mul_comm (j : ℕ) (b : ℕ)]
  intro a b
  have hx_inj : 𝓗                  (fun a' : Fin L => ((a' : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ)) := by
    intro a₁ a₂ heq
    dsimp only at heq
    have hint : ((a₁ : ℤ) * (n : ℤ) + (b : ℤ) * k) = ((a₂ : ℤ) * (n : ℤ) + (b : ℤ) * k) := by
      exact_mod_cast heq
    have hmul : (a₁ : ℤ) * (n : ℤ) = (a₂ : ℤ) * (n : ℤ) := by linarith
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    have ha : (a₁ : ℤ) = (a₂ : ℤ) := mul_right_cancel₀ hn0 hmul
    exact Fin.ext (by exact_mod_cast ha)
  have hc0 : (c a b : ℂ) = 0 :=
    transpose_vandermonde_zero (fun a' : Fin L => ((a' : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ)) hx_inj
      (fun a' => (c a' b : ℂ)) (fun t ht => hstep1 t (lt_of_lt_of_le ht hLT) b) a
  exact_mod_cast hc0

/-! Section 7: Gelfond lower bound for ‖1 - z^n‖ -/

lemma norm_pow_sub_pow_le {u v : ℂ} {M : ℝ} (hM : 1 ≤ M) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (t : ℕ) :
    ‖u ^ t - v ^ t‖ ≤ (t : ℝ) * M ^ t * ‖u - v‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : u ^ (t + 1) - v ^ (t + 1) = (u - v) * u ^ t + v * (u ^ t - v ^ t) := by ring
    rw [hsplit]
    calc ‖(u - v) * u ^ t + v * (u ^ t - v ^ t)‖
        ≤ ‖(u - v) * u ^ t‖ + ‖v * (u ^ t - v ^ t)‖ := norm_add_le _ _
      _ = ‖u - v‖ * ‖u‖ ^ t + ‖v‖ * ‖u ^ t - v ^ t‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖u - v‖ * M ^ t + M * ((t : ℝ) * M ^ t * ‖u - v‖) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu t) (norm_nonneg _)
          · exact mul_le_mul hv ih (norm_nonneg _) (by linarith)
      _ ≤ M ^ (t + 1) * ‖u - v‖ + (t : ℝ) * M ^ (t + 1) * ‖u - v‖ := by
          have h1 : M ^ t ≤ M ^ (t + 1) := by
            rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hM
          have h2 : M * ((t : ℝ) * M ^ t * ‖u - v‖) = (t : ℝ) * M ^ (t + 1) * ‖u - v‖ := by
            rw [pow_succ]; ring
          rw [h2, mul_comm (‖u - v‖) (M ^ t)]
          gcongr
      _ = ((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * ‖u - v‖ := by push_cast; ring

lemma iteratedDeriv_exp_mul (α : ℂ) (t : ℕ) (w : ℂ) :
    iteratedDeriv t (fun u : ℂ => 𝒪           (α * u)) w = α ^ t * 𝒪           (α * w) := by
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv t (fun u : ℂ => 𝒪           (α * u)) =
        fun u => α ^ t * 𝒪           (α * u) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun u : ℂ => α ^ t * 𝒪           (α * u))
        (α ^ t * (𝒪           (α * w) * α)) w := by
      have h1 : HasDerivAt (fun u : ℂ => α * u) α w := by
        simpa using (hasDerivAt_id w).const_mul α
      exact (h1.cexp).const_mul (α ^ t)
    rw [hd.deriv]
    rw [pow_succ]
    ring

lemma dist_int_le_of_norm_one_sub_exp {γ : ℝ} (n : ℕ) :
    let k : ℤ := round ((n : ℝ) * γ)
    |(n : ℝ) * γ - (k : ℝ)| ≤ ‖1 - 𝒪           (2 * π * I * ((n : ℝ) * γ))‖ / 4 := by
  intro k
  set δ : ℝ := (n : ℝ) * γ - (k : ℝ)
  have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round ((n : ℝ) * γ)
  have hexp : 𝒪           (2 * π * I * ((n : ℝ) * γ)) = 𝒪           (2 * π * I * (δ : ℂ)) := by
    have h1 : (2 * π * I * ((n : ℝ) * γ : ℂ)) =
        (2 * π * I * (δ : ℂ)) + (k : ℂ) * (2 * π * I) := by
      have : ((n : ℝ) * γ : ℂ) = (δ : ℂ) + (k : ℂ) := by
        dsimp [δ]; push_cast; ring
      rw [this]; ring
    rw [h1, 𝔔              , 𝕤                               , mul_one]
  rw [hexp]
  have hnorm_sin : ‖1 - 𝒪           (2 * π * I * (δ : ℂ))‖ = 2 * |𝓉        (π * δ)| := by
    have hcos : 𝒪           (2 * π * I * (δ : ℂ)) =
        (𝓥        (2 * π * δ) : ℂ) + (𝓉        (2 * π * δ) : ℂ) * I := by
      have harg : (2 * π * I * (δ : ℂ)) = ((2 * π * δ : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, 𝕣                ]
      simp [𝕙                 , 𝕗                 ]
    rw [hcos, 𝕝               ]
    have hre : (1 - ((𝓥        (2 * π * δ) : ℂ) + (𝓉        (2 * π * δ) : ℂ) * I)).re =
        1 - 𝓥        (2 * π * δ) := by
      simp only [𝕒             , 𝕕             , 𝕧             , 𝔎                ,
        𝕠             , 𝔞           , 𝔟           , 𝔏                ]
      ring
    have him : (1 - ((𝓥        (2 * π * δ) : ℂ) + (𝓉        (2 * π * δ) : ℂ) * I)).im =
        -𝓉        (2 * π * δ) := by
      simp only [𝕓             , 𝕖             , 𝕨             , 𝔏                ,
        𝕡             , 𝔞           , 𝔟           , 𝔎                , mul_zero, mul_one,
        zero_add, add_zero, zero_sub]
    rw [𝕞                   , hre, him]
    have htrig : (1 - 𝓥        (2 * π * δ)) * (1 - 𝓥        (2 * π * δ)) +
        (-𝓉        (2 * π * δ)) * (-𝓉        (2 * π * δ)) =
        (2 * |𝓉        (π * δ)|) ^ 2 := by
      have h2 : 2 * π * δ = 2 * (π * δ) := by ring
      rw [h2, 𝖇               , 𝕾               ]
      have hsc : 𝓉        (π * δ) ^ 2 + 𝓥        (π * δ) ^ 2 = 1 := 𝕿                      _
      rw [mul_pow, sq_abs]
      nlinarith
    rw [htrig, 𝕽            (by positivity)]
  rw [hnorm_sin]
  have hsin_ge : 2 * |δ| ≤ |𝓉        (π * δ)| := by
    have habs : |𝓉        (π * δ)| = 𝓉        (π * |δ|) := by
      by_cases h0 : 0 ≤ δ
      · rw [abs_of_nonneg h0, abs_of_nonneg]
        apply 𝓬                                 
        · positivity
        · have : δ ≤ 1 / 2 := by rwa [abs_of_nonneg h0] at hδ_le
          nlinarith [𝓑          ]
      · push Not at h0
        have hsin_nn : 0 ≤ 𝓉        (π * (-δ)) := by
          apply 𝓬                                 
          · nlinarith [𝓑          ]
          · have : -δ ≤ 1 / 2 := by rwa [abs_of_neg h0] at hδ_le
            nlinarith [𝓑          ]
        rw [abs_of_neg h0, ← abs_neg, ← 𝖀           , ← mul_neg, abs_of_nonneg hsin_nn]
    rw [habs]
    have hmul := 𝖁               (x := π * |δ|) (by positivity) (by nlinarith [𝓑          ])
    have hpi : (2 / π) * (π * |δ|) = 2 * |δ| := by
      field_simp [Real.pi_ne_zero]
    linarith
  linarith

set_option maxHeartbeats 1600000 in
lemma gelfond_arith_contradiction
    {D A₁ A₂ Klog R M L T r n C H₀ : ℕ} {H ε : ℝ}
    (hD_ge : 1 ≤ D) (hA₁_pos : 1 ≤ A₁) (hA₁_le_A₂ : A₁ ≤ A₂)
    (hA₂_ge : D * A₁ * A₁ * Klog + 10 ≤ A₂)
    (hH₀_ge : 1 ≤ H₀) (hH_ge : 1 ≤ H)
    (hlog_H0 : 𝒜        (H₀ : ℝ) ≤ (Klog : ℝ)) (hlog_H : 𝒜        H ≤ (Klog : ℝ))
    (hn100 : 100 ≤ n) (hnlog10 : (10 : ℝ) ≤ 𝒜        (n : ℝ))
    (hR_ge : 2 ≤ R)
    (hR_ge_log : (25 * (D : ℝ) + 25) * 𝒜        (n : ℝ) ≤ (R : ℝ))
    (hR_le_log : (R : ℝ) ≤ (25 * (D : ℝ) + 28) * 𝒜        (n : ℝ))
    (hM_def : M = A₁ * R) (hL_def : L = A₂ * R) (hT_def : T = 300 * L)
    (hr_ge : R ≤ r) (hr_lt : r < M)
    (hLMT_le_n : ((L + M + T : ℕ) : ℝ) ≤ (n : ℝ))
    (hnCpoly : (5000 : ℝ) * ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) *
      ((Klog : ℝ) + 10) * (25 * (D : ℝ) + 28) ^ 2 * (𝒜        (n : ℝ)) ^ 3 + 100 ≤ ε * (n : ℝ))
    (hC_pos_nat : 0 < C)
    (hC_le : (C : ℝ) ≤ 3 * (L : ℝ) * (M : ℝ) *
      (((n : ℝ) * ((L : ℝ) + (M : ℝ))) ^ T * (H₀ : ℝ) ^ (M * R)))
    (h1_le_3 :
      let Err : ℝ := (L * M : ℝ) * (C : ℝ) * (T : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T * (M : ℝ) *
        𝒯        (-ε * (n : ℝ))
      let Merr : ℝ := (2 * π) ^ T * Err
      let MF : ℝ := (L * M : ℝ) * (C : ℝ) * 𝒯        (114 * (L : ℝ) * (r : ℝ))
      let MP : ℝ := (r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) *
        (2 : ℝ) ^ (r * T + T) * Merr
      let Bpoly : ℝ := (L : ℝ) * (C : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T
      let LF : ℝ := (((M * r : ℕ) + 1 : ℝ) * Bpoly * H ^ (M * r)) ^ (D - 1)
      (1 : ℝ) ≤
        LF * Err +
        LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T))) +
        LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP))) :
    False := by
  dsimp only at h1_le_3
  set Err : ℝ := (L * M : ℝ) * (C : ℝ) * (T : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T * (M : ℝ) *
    𝒯        (-ε * (n : ℝ))
  set Merr : ℝ := (2 * π) ^ T * Err
  set MF : ℝ := (L * M : ℝ) * (C : ℝ) * 𝒯        (114 * (L : ℝ) * (r : ℝ))
  set MP : ℝ := (r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) *
    (2 : ℝ) ^ (r * T + T) * Merr
  set Bpoly : ℝ := (L : ℝ) * (C : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T
  set LF : ℝ := (((M * r : ℕ) + 1 : ℝ) * Bpoly * H ^ (M * r)) ^ (D - 1)
  have hn_pos : 0 < n := by omega
  have hM_pos : 1 ≤ M := by rw [hM_def]; nlinarith
  have hL_pos : 1 ≤ L := by rw [hL_def]; nlinarith
  have hT_pos : 1 ≤ T := by rw [hT_def]; omega
  have hr_pos : 1 ≤ r := by omega
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos_nat
  have hErr_nonneg : 0 ≤ Err := by positivity
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hLMT_split : (L : ℝ) + (M : ℝ) + (T : ℝ) ≤ (n : ℝ) := by
    have hcast : ((L + M + T : ℕ) : ℝ) = (L : ℝ) + (M : ℝ) + (T : ℝ) := by push_cast; ring
    linarith
  have hL_le : (L : ℝ) ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity, show (0 : ℝ) ≤ (T : ℝ) by positivity]
  have hM_le : (M : ℝ) ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity, show (0 : ℝ) ≤ (T : ℝ) by positivity]
  have hT_le : (T : ℝ) ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity, show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have hr_le : (r : ℝ) ≤ (n : ℝ) := le_trans (by exact_mod_cast hr_lt.le) hM_le
  have hC_log : 𝒜        (C : ℝ) ≤ 𝒜        (3 * (L : ℝ) * (M : ℝ)) +
      (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) +
      (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) := by
    have hsplit : 𝒜        (3 * (L : ℝ) * (M : ℝ) *
        (((n : ℝ) * ((L : ℝ) + (M : ℝ))) ^ T * (H₀ : ℝ) ^ (M * R))) =
        𝒜        (3 * (L : ℝ) * (M : ℝ)) +
        (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) +
        (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) := by
      have h1 : 𝒜        ((3 * (L : ℝ) * (M : ℝ)) *
          (((n : ℝ) * ((L : ℝ) + (M : ℝ))) ^ T * (H₀ : ℝ) ^ (M * R))) =
          𝒜        (3 * (L : ℝ) * (M : ℝ)) +
          𝒜        (((n : ℝ) * ((L : ℝ) + (M : ℝ))) ^ T * (H₀ : ℝ) ^ (M * R)) :=
        𝒥            (by positivity) (by positivity)
      have h2 : 𝒜        (((n : ℝ) * ((L : ℝ) + (M : ℝ))) ^ T * (H₀ : ℝ) ^ (M * R)) =
          (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) +
          (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) := by
        rw [𝒥            (by positivity) (by positivity), 𝒬           , 𝒬           ]
        push_cast; ring
      linarith
    rw [← hsplit]
    exact 𝒰               hC_pos hC_le
  have hlog_nLM : 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) ≤ 2 * 𝒜        (n : ℝ) := by
    have h1 : (n : ℝ) * ((L : ℝ) + (M : ℝ)) ≤ (n : ℝ) ^ 2 := by
      have : (L : ℝ) + (M : ℝ) ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ (T : ℝ) by positivity]
      nlinarith
    calc 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ)))
        ≤ 𝒜        ((n : ℝ) ^ 2) := 𝒰               (by positivity) h1
      _ = 2 * 𝒜        (n : ℝ) := by rw [𝒬           ]; norm_num
  have hlog_nT : 𝒜        ((n : ℝ) * (T : ℝ)) ≤ 2 * 𝒜        (n : ℝ) := by
    have h1 : (n : ℝ) * (T : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc 𝒜        ((n : ℝ) * (T : ℝ))
        ≤ 𝒜        ((n : ℝ) ^ 2) := 𝒰               (by positivity) h1
      _ = 2 * 𝒜        (n : ℝ) := by rw [𝒬           ]; norm_num
  have hlog_small : 𝒜        (3 * (L : ℝ) * (M : ℝ)) ≤ 2 * 𝒜        (n : ℝ) + 2 := by
    have h1 : 3 * (L : ℝ) * (M : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
    calc 𝒜        (3 * (L : ℝ) * (M : ℝ))
        ≤ 𝒜        (3 * (n : ℝ) ^ 2) := 𝒰               (by positivity) h1
      _ = 𝒜        3 + 2 * 𝒜        (n : ℝ) := by
          rw [𝒥            (by norm_num) (by positivity), 𝒬           ]; norm_num
      _ ≤ 2 * 𝒜        (n : ℝ) + 2 := by
          have h3 : 𝒜        3 ≤ 2 := by
            rw [𝓢                      (by norm_num)]
            have he : (2 : ℝ) ≤ 𝒯        1 := by linarith [𝓋                   (1 : ℝ)]
            calc (3 : ℝ) ≤ 4 := by norm_num
              _ = 2 ^ 2 := by norm_num
              _ ≤ (𝒯        1) ^ 2 := by gcongr
              _ = 𝒯        2 := by rw [← 𝓳               ]; norm_num
          linarith
  have hlog_Mr : 𝒜        (((M * r : ℕ) + 1 : ℝ)) ≤ 2 * 𝒜        (n : ℝ) + 1 := by
    have h1 : ((M * r : ℕ) + 1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn_ge_1
      have hcast : ((M * r : ℕ) : ℝ) = (M : ℝ) * (r : ℝ) := by push_cast; rfl
      nlinarith
    calc 𝒜        (((M * r : ℕ) + 1 : ℝ))
        ≤ 𝒜        (2 * (n : ℝ) ^ 2) := 𝒰               (by positivity) h1
      _ = 𝒜        2 + 2 * 𝒜        (n : ℝ) := by
          rw [𝒥            (by norm_num) (by positivity), 𝒬           ]; norm_num
      _ ≤ 2 * 𝒜        (n : ℝ) + 1 := by
          have h2 : 𝒜        2 ≤ 1 := by
            rw [𝓢                      (by norm_num)]
            linarith [𝓋                   (1 : ℝ)]
          linarith
  have hLF_log : 𝒜        LF ≤ ((D - 1 : ℕ) : ℝ) *
      (5 * 𝒜        (n : ℝ) + 3 + 4 * (T : ℝ) * 𝒜        (n : ℝ) +
        (M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ)) := by
    dsimp [LF, Bpoly]
    rw [𝒬           , 𝒥            (by positivity) (by positivity),
      𝒥            (by positivity) (by positivity),
      𝒥            (by positivity) (by positivity),
      𝒥            (by positivity) (by positivity),
      𝒬           , 𝒬           ]
    have hL_log : 𝒜        (L : ℝ) ≤ 𝒜        (n : ℝ) := 𝒰               (by positivity) hL_le
    have hMr_cast : ((M * r : ℕ) : ℝ) = (M : ℝ) * (r : ℝ) := by push_cast; rfl
    have hnLM_cast : ((n * (L + M) : ℕ) : ℝ) = (n : ℝ) * ((L : ℝ) + (M : ℝ)) := by push_cast; ring
    rw [hMr_cast, hnLM_cast]
    rw [hMr_cast] at hlog_Mr
    apply mul_le_mul_of_nonneg_left _ (𝒢               _)
    have h1 : (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) ≤ (M : ℝ) * (R : ℝ) * (Klog : ℝ) := by gcongr
    have h2 : (M : ℝ) * (r : ℝ) * 𝒜        H ≤ (M : ℝ) * (r : ℝ) * (Klog : ℝ) := by gcongr
    have h3 : (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) ≤ (T : ℝ) * (2 * 𝒜        (n : ℝ)) := by gcongr
    linarith [hC_log, hlog_small, hlog_Mr, hL_log, h1, h2, h3]
  have hTerm2 : LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T))) < 1 / 3 := by
    have hpos2 : 0 < LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T))) := by
      dsimp [LF, Bpoly, MF]; positivity
    rw [← 𝔦            hpos2]
    have hlt_exp : 𝒜        (LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T)))) < -2 := by
      have h4_log : (1 : ℝ) ≤ 𝒜        4 := by
        rw [𝖃                      (by norm_num)]
        linarith [𝖄                 ]
      have hlog_expand :
          𝒜        (LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T)))) =
          𝒜        LF + (T : ℝ) * 𝒜        ((n : ℝ) * (T : ℝ)) +
            𝒜        ((L : ℝ) * (M : ℝ)) + 𝒜        (C : ℝ) +
            114 * (L : ℝ) * (r : ℝ) - ((r * T : ℕ) : ℝ) * 𝒜        4 := by
        have hMF_log : 𝒜        MF = 𝒜        ((L : ℝ) * (M : ℝ)) + 𝒜        (C : ℝ) + 114 * (L : ℝ) * (r : ℝ) := by
          dsimp [MF]
          rw [𝒥            (by positivity) (by positivity), 𝒥            (by positivity) (by positivity), 𝔇           ]
        have hnT_log : 𝒜        ((n : ℝ) ^ T * (T : ℝ) ^ T) = (T : ℝ) * 𝒜        ((n : ℝ) * (T : ℝ)) := by
          rw [← mul_pow, 𝒬           ]
        have h4pow : 𝒜        ((4 : ℝ) ^ (r * T)) = ((r * T : ℕ) : ℝ) * 𝒜        4 :=
          𝒬            4 (r * T)
        rw [𝒥            (by positivity) (by positivity),
          𝒥            (by positivity) (by positivity),
          𝔤            (by positivity) (by positivity),
          h4pow, hMF_log, hnT_log]
        ring
      rw [hlog_expand]
      have hLM_log : 𝒜        ((L : ℝ) * (M : ℝ)) ≤ 2 * 𝒜        (n : ℝ) := by
        calc 𝒜        ((L : ℝ) * (M : ℝ))
            ≤ 𝒜        ((n : ℝ) ^ 2) := 𝒰               (by positivity) (by nlinarith)
          _ = 2 * 𝒜        (n : ℝ) := by rw [𝒬           ]; norm_num
      have hD1 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast 𝓽          D 1
      have hrT_eq : ((r * T : ℕ) : ℝ) = (r : ℝ) * (T : ℝ) := by push_cast; rfl
      have hT_eq : (T : ℝ) = 300 * (L : ℝ) := by rw [hT_def]; push_cast; ring
      have hMr_le : (M : ℝ) * (r : ℝ) ≤ (M : ℝ) * (M : ℝ) := by gcongr
      have hMR_le : (M : ℝ) * (R : ℝ) ≤ (M : ℝ) * (M : ℝ) := by
        gcongr; exact_mod_cast (le_trans hr_ge hr_lt.le)
      have hM2_le : (D : ℝ) * (M : ℝ) * (M : ℝ) * (Klog : ℝ) ≤ (L : ℝ) * (R : ℝ) := by
        have h1 : D * A₁ * A₁ * Klog ≤ A₂ := by omega
        have h2 : (D : ℝ) * (A₁ : ℝ) * (A₁ : ℝ) * (Klog : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast h1
        have hM_eq : (M : ℝ) = (A₁ : ℝ) * (R : ℝ) := by rw [hM_def]; push_cast; ring
        have hL_eq : (L : ℝ) = (A₂ : ℝ) * (R : ℝ) := by rw [hL_def]; push_cast; ring
        calc (D : ℝ) * (M : ℝ) * (M : ℝ) * (Klog : ℝ)
            = ((D : ℝ) * (A₁ : ℝ) * (A₁ : ℝ) * (Klog : ℝ)) * ((R : ℝ) * (R : ℝ)) := by rw [hM_eq]; ring
          _ ≤ (A₂ : ℝ) * ((R : ℝ) * (R : ℝ)) := by gcongr
          _ = (L : ℝ) * (R : ℝ) := by rw [hL_eq]; ring
      have hR_le_r : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
      have hLR_le_Lr : (L : ℝ) * (R : ℝ) ≤ (L : ℝ) * (r : ℝ) := by gcongr
      have hT_ge_10 : (10 : ℝ) ≤ (T : ℝ) := by
        have : 10 ≤ T := by rw [hT_def]; omega
        exact_mod_cast this
      have hLr_nn : 0 ≤ (L : ℝ) * (r : ℝ) := by positivity
      have hstep_A : 114 * (L : ℝ) * (r : ℝ) ≤ 0.4 * ((r : ℝ) * (T : ℝ)) := by
        rw [hT_eq]; linarith
      have hstep_B : ((D - 1 : ℕ) : ℝ) * ((M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ)) +
          (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) ≤ 0.1 * ((r : ℝ) * (T : ℝ)) := by
        have h1 : ((D - 1 : ℕ) : ℝ) * ((M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ)) ≤
            2 * ((D : ℝ) * (M : ℝ) * (M : ℝ) * (Klog : ℝ)) := by
          have hnn : 0 ≤ (M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ) := by positivity
          calc ((D - 1 : ℕ) : ℝ) * ((M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ))
              ≤ (D : ℝ) * ((M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ)) :=
                mul_le_mul_of_nonneg_right hD1 hnn
            _ ≤ (D : ℝ) * ((M : ℝ) * (M : ℝ) * (Klog : ℝ) + (M : ℝ) * (M : ℝ) * (Klog : ℝ)) := by gcongr
            _ = 2 * ((D : ℝ) * (M : ℝ) * (M : ℝ) * (Klog : ℝ)) := by ring
        have h2 : (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) ≤ (D : ℝ) * (M : ℝ) * (M : ℝ) * (Klog : ℝ) := by
          have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
          calc (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ)
              ≤ (M : ℝ) * (M : ℝ) * (Klog : ℝ) := by gcongr
            _ ≤ (D : ℝ) * ((M : ℝ) * (M : ℝ) * (Klog : ℝ)) :=
                le_mul_of_one_le_left (by positivity) hD1'
            _ = (D : ℝ) * (M : ℝ) * (M : ℝ) * (Klog : ℝ) := by ring
        rw [hT_eq]
        linarith [h1, h2, hM2_le, hLR_le_Lr, hLr_nn]
      have hstep_C : ((D - 1 : ℕ) : ℝ) * (4 * (T : ℝ) * 𝒜        (n : ℝ)) +
          (T : ℝ) * (2 * 𝒜        (n : ℝ)) + (T : ℝ) * (2 * 𝒜        (n : ℝ)) ≤
          0.2 * ((r : ℝ) * (T : ℝ)) := by
        have h1 : ((D - 1 : ℕ) : ℝ) * (4 * (T : ℝ) * 𝒜        (n : ℝ)) ≤
            (D : ℝ) * (4 * (T : ℝ) * 𝒜        (n : ℝ)) := by gcongr
        have h2 : (4 * (D : ℝ) + 4) * 𝒜        (n : ℝ) ≤ 0.2 * (r : ℝ) := by
          have hDln : 0 ≤ (D : ℝ) * 𝒜        (n : ℝ) := by positivity
          linarith [hR_ge_log, hR_le_r, hnlog10, hDln]
        have h3 : ((4 * (D : ℝ) + 4) * 𝒜        (n : ℝ)) * (T : ℝ) ≤ (0.2 * (r : ℝ)) * (T : ℝ) := by gcongr
        linarith
      have hstep_D : ((D - 1 : ℕ) : ℝ) * (5 * 𝒜        (n : ℝ) + 3) +
          2 * 𝒜        (n : ℝ) + (2 * 𝒜        (n : ℝ) + 2) + 2 <
          0.3 * ((r : ℝ) * (T : ℝ)) := by
        have h1 : ((D - 1 : ℕ) : ℝ) * (5 * 𝒜        (n : ℝ) + 3) ≤
            (D : ℝ) * (5 * 𝒜        (n : ℝ) + 3) := by gcongr
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        have hDln : (D : ℝ) * 10 ≤ (D : ℝ) * 𝒜        (n : ℝ) := by gcongr
        have h2 : (5 * (D : ℝ) + 4) * 𝒜        (n : ℝ) + 3 * (D : ℝ) + 4 ≤ (r : ℝ) := by
          linarith [hR_ge_log, hR_le_r, hnlog10, hDln]
        have h3 : (r : ℝ) * 10 ≤ (r : ℝ) * (T : ℝ) := by gcongr
        linarith
      rw [hrT_eq]
      have h4rT : (r : ℝ) * (T : ℝ) ≤ (r : ℝ) * (T : ℝ) * 𝒜        4 :=
        le_mul_of_one_le_right (by positivity) h4_log
      have hTnT' : (T : ℝ) * 𝒜        ((n : ℝ) * (T : ℝ)) ≤ (T : ℝ) * (2 * 𝒜        (n : ℝ)) := by gcongr
      have hTnLM' : (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) ≤ (T : ℝ) * (2 * 𝒜        (n : ℝ)) := by gcongr
      linarith [hLF_log, hC_log, hTnT', hTnLM', hlog_small, hLM_log, hstep_A, hstep_B, hstep_C, hstep_D, h4rT]
    calc 𝒯        (𝒜        (LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T)))))
        < 𝒯        (-2) := 𝔙.mpr               hlt_exp
      _ < 1 / 3 := by
          rw [𝔥           , inv_lt_iff_one_lt_mul₀ (𝔈            2)]
          have he : (2 : ℝ) ≤ 𝒯        1 := by linarith [𝓋                   (1 : ℝ)]
          have he2 : (4 : ℝ) ≤ 𝒯        2 := by
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ (𝒯        1) ^ 2 := by gcongr
              _ = 𝒯        2 := by rw [← 𝓳               ]; norm_num
          linarith
  have hTerm1_le : LF * Err ≤ LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ T * (T : ℝ) ^ T := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ T := one_le_pow₀ hn_ge_1
      have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ T := one_le_pow₀ (by exact_mod_cast hT_pos)
      nlinarith
    have h2 : Err ≤ 2 * MP := by
      dsimp [MP, Merr]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT_pos)
      have h10r : (1 : ℝ) ≤ (10 * (r : ℝ)) ^ (r * T + T) := one_le_pow₀ (by linarith)
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (r * T + T) := one_le_pow₀ (by norm_num)
      have h2pi : (1 : ℝ) ≤ (2 * π) ^ T := one_le_pow₀ (by linarith [𝓲               ])
      have hfac : (1 : ℝ) ≤ 2 * ((r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) *
          (2 : ℝ) ^ (r * T + T) * (2 * π) ^ T) := by
        have m1 : (1 : ℝ) ≤ (r : ℝ) * (T : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hr1 hT1
        have m2 : (1 : ℝ) ≤ (r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) :=
          one_le_mul_of_one_le_of_one_le m1 h10r
        have m3 : (1 : ℝ) ≤ (r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) * (2 : ℝ) ^ (r * T + T) :=
          one_le_mul_of_one_le_of_one_le m2 h2pow
        have m4 : (1 : ℝ) ≤ (r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) *
            (2 : ℝ) ^ (r * T + T) * (2 * π) ^ T :=
          one_le_mul_of_one_le_of_one_le m3 h2pi
        linarith
      calc Err = 1 * Err := (one_mul Err).symm
        _ ≤ 2 * ((r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) *
            (2 : ℝ) ^ (r * T + T) * (2 * π) ^ T) * Err :=
            mul_le_mul_of_nonneg_right hfac hErr_nonneg
        _ = _ := by ring
    have hmul : Err ≤ (n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP) :=
      le_trans h2 (le_mul_of_one_le_left (by positivity) h1)
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have hTerm3 : LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP)) < 1 / 3 := by
    have hpos3 : 0 < LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP)) := by
      dsimp [LF, Bpoly, MP, Merr, Err]; positivity
    rw [← 𝔦            hpos3]
    have hlt_exp : 𝒜        (LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP))) < -2 := by
      have hlog_ex : 𝒜        (LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP))) =
          𝒜        LF + (T : ℝ) * 𝒜        ((n : ℝ) * (T : ℝ)) + 𝒜        2 +
          𝒜        (r : ℝ) + 2 * 𝒜        (T : ℝ) +
          ((r * T + T : ℕ) : ℝ) * 𝒜        (20 * (r : ℝ)) +
          (T : ℝ) * 𝒜        (2 * π) +
          𝒜        ((L : ℝ) * (M : ℝ)) + 𝒜        (C : ℝ) + 𝒜        (T : ℝ) +
          (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) + 𝒜        (M : ℝ) -
          ε * (n : ℝ) := by
        have hErr_log : 𝒜        Err = 𝒜        ((L : ℝ) * (M : ℝ)) + 𝒜        (C : ℝ) +
            𝒜        (T : ℝ) + (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) +
            𝒜        (M : ℝ) - ε * (n : ℝ) := by
          dsimp [Err]
          have hnLM_cast : ((n * (L + M) : ℕ) : ℝ) = (n : ℝ) * ((L : ℝ) + (M : ℝ)) := by push_cast; ring
          rw [hnLM_cast, 𝒥            (by positivity) (by positivity),
            𝒥            (by positivity) (by positivity),
            𝒥            (by positivity) (by positivity),
            𝒥            (by positivity) (by positivity),
            𝒥            (by positivity) (by positivity),
            𝒬           , 𝔇           ]
          ring
        have hMerr_log : 𝒜        Merr = (T : ℝ) * 𝒜        (2 * π) + 𝒜        Err := by
          dsimp [Merr]
          rw [𝒥            (by positivity) (by positivity), 𝒬           ]
        have hMP_log : 𝒜        MP = 𝒜        (r : ℝ) + 2 * 𝒜        (T : ℝ) +
            ((r * T + T : ℕ) : ℝ) * 𝒜        (20 * (r : ℝ)) + 𝒜        Merr := by
          dsimp [MP]
          have h20 : 𝒜        (20 * (r : ℝ)) = 𝒜        (10 * (r : ℝ)) + 𝒜        2 := by
            rw [← 𝒥            (by positivity) (by norm_num)]; ring_nf
          rw [𝒥            (by positivity) (by positivity),
            𝒥            (by positivity) (by positivity),
            𝒥            (by positivity) (by positivity),
            𝒥            (by positivity) (by positivity),
            𝒬           , 𝒬           , 𝒬           , h20]
          push_cast; ring
        have hnT_log : 𝒜        ((n : ℝ) ^ T * (T : ℝ) ^ T) = (T : ℝ) * 𝒜        ((n : ℝ) * (T : ℝ)) := by
          rw [← mul_pow, 𝒬           ]
        have h2MP : 𝒜        (2 * MP) = 𝒜        2 + 𝒜        MP :=
          𝒥            (by norm_num) (by positivity)
        rw [𝒥            (by positivity) (by positivity),
          𝒥            (by positivity) (by positivity),
          hnT_log, h2MP, hMP_log, hMerr_log, hErr_log]
        ring
      rw [hlog_ex]
      have hln : (10 : ℝ) ≤ 𝒜        (n : ℝ) := hnlog10
      have hlog_r : 𝒜        (r : ℝ) ≤ 𝒜        (n : ℝ) := 𝒰               (by positivity) hr_le
      have hlog_T : 𝒜        (T : ℝ) ≤ 𝒜        (n : ℝ) := 𝒰               (by positivity) hT_le
      have hlog_M : 𝒜        (M : ℝ) ≤ 𝒜        (n : ℝ) := 𝒰               (by positivity) hM_le
      have hlog_L : 𝒜        (L : ℝ) ≤ 𝒜        (n : ℝ) := 𝒰               (by positivity) hL_le
      have hlog_20r : 𝒜        (20 * (r : ℝ)) ≤ 2 * 𝒜        (n : ℝ) := by
        have h20 : 20 * (r : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
          nlinarith
        calc 𝒜        (20 * (r : ℝ)) ≤ 𝒜        ((n : ℝ) ^ 2) := 𝒰               (by positivity) h20
          _ = 2 * 𝒜        (n : ℝ) := by rw [𝒬           ]; norm_num
      have hlog_2pi : 𝒜        (2 * π) ≤ 𝒜        (n : ℝ) := by
        apply 𝒰               (by positivity)
        have hpi : π < 3.15 := 𝔢            
        have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        linarith
      have hlog_2 : 𝒜        2 ≤ 1 := by
        rw [𝓢                      (by norm_num)]
        linarith [𝓋                   (1 : ℝ)]
      have hM_bound : (M : ℝ) ≤ (A₁ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) := by
        have : (M : ℝ) = (A₁ : ℝ) * (R : ℝ) := by rw [hM_def]; push_cast; ring
        rw [this]; gcongr
      have hT_bound : (T : ℝ) ≤ 300 * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) := by
        have : (T : ℝ) = 300 * (A₂ : ℝ) * (R : ℝ) := by rw [hT_def, hL_def]; push_cast; ring
        rw [this]; gcongr
      have hrT_bound : ((r * T + T : ℕ) : ℝ) ≤
          600 * (A₁ : ℝ) * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by
        have hr_le_M : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr_lt.le
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        have hcast : ((r * T + T : ℕ) : ℝ) = ((r : ℝ) + 1) * (T : ℝ) := by push_cast; ring
        rw [hcast]
        have h1 : (r : ℝ) + 1 ≤ 2 * (M : ℝ) := by linarith
        calc ((r : ℝ) + 1) * (T : ℝ) ≤ (2 * (M : ℝ)) * (T : ℝ) := by gcongr
          _ ≤ (2 * ((A₁ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)))) *
              (300 * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ))) := by gcongr
          _ = 600 * (A₁ : ℝ) * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by ring
      have hD1 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast 𝓽          D 1
      have hMR_bound : (M : ℝ) * (R : ℝ) ≤ (A₁ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by
        have : (M : ℝ) * (R : ℝ) = (A₁ : ℝ) * (R : ℝ) ^ 2 := by rw [hM_def]; push_cast; ring
        rw [this]; gcongr
      have hMr_bound : (M : ℝ) * (r : ℝ) ≤ (A₁ : ℝ) ^ 2 * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by
        have hr_le_M : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr_lt.le
        calc (M : ℝ) * (r : ℝ) ≤ (M : ℝ) * (M : ℝ) := by gcongr
          _ ≤ ((A₁ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ))) ^ 2 := by
              rw [sq]; exact mul_le_mul hM_bound hM_bound (by positivity) (by positivity)
          _ = (A₁ : ℝ) ^ 2 * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by ring
      have hA1A2 : (A₁ : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast hA₁_le_A₂
      have hLM_log : 𝒜        ((L : ℝ) * (M : ℝ)) ≤ 2 * 𝒜        (n : ℝ) := by
        rw [𝒥            (by positivity) (by positivity)]; linarith
      set P := ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) *
        (25 * (D : ℝ) + 28) ^ 2 * (𝒜        (n : ℝ)) ^ 3
      have hD1_ge : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith
      have hA11_ge : (1 : ℝ) ≤ (A₁ : ℝ) + 1 := by linarith
      have hA21_ge : (1 : ℝ) ≤ (A₂ : ℝ) + 1 := by linarith
      have hK10_ge : (1 : ℝ) ≤ (Klog : ℝ) + 10 := by linarith
      have h25_ge : (1 : ℝ) ≤ 25 * (D : ℝ) + 28 := by linarith
      have h25sq_ge : (1 : ℝ) ≤ (25 * (D : ℝ) + 28) ^ 2 := one_le_pow₀ h25_ge
      have h25_le_sq : 25 * (D : ℝ) + 28 ≤ (25 * (D : ℝ) + 28) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right (by positivity) h25_ge
      have hP_ge_ln3 : (𝒜        (n : ℝ)) ^ 3 ≤ P := by
        have m1 : (1 : ℝ) ≤ ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hD1_ge hA11_ge
        have m2 : (1 : ℝ) ≤ ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) :=
          one_le_mul_of_one_le_of_one_le m1 hA21_ge
        have m3 : (1 : ℝ) ≤ ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) :=
          one_le_mul_of_one_le_of_one_le m2 hK10_ge
        have h1 : (1 : ℝ) ≤ ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) *
            ((Klog : ℝ) + 10) * (25 * (D : ℝ) + 28) ^ 2 :=
          one_le_mul_of_one_le_of_one_le m3 h25sq_ge
        dsimp [P]
        exact le_mul_of_one_le_left (by positivity) h1
      have hln_ge1 : (1 : ℝ) ≤ 𝒜        (n : ℝ) := by linarith
      have hln2_le : (𝒜        (n : ℝ)) ^ 2 ≤ (𝒜        (n : ℝ)) ^ 3 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hln_ge1
      have hln_le : 𝒜        (n : ℝ) ≤ (𝒜        (n : ℝ)) ^ 3 := by
        have h1 : 𝒜        (n : ℝ) ≤ (𝒜        (n : ℝ)) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by positivity) hln_ge1
        linarith
      have hP_term_rT : ((r * T + T : ℕ) : ℝ) * 𝒜        (20 * (r : ℝ)) ≤ 1200 * P := by
        have hlog20r_nn : 0 ≤ 𝒜        (20 * (r : ℝ)) := by
          apply 𝓷              
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
          exact le_trans hr1 (le_mul_of_one_le_left (by positivity) (by norm_num))
        calc ((r * T + T : ℕ) : ℝ) * 𝒜        (20 * (r : ℝ))
            ≤ (600 * (A₁ : ℝ) * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2) *
                (2 * 𝒜        (n : ℝ)) := by gcongr
          _ = 1200 * ((A₁ : ℝ) * (A₂ : ℝ) * (25 * (D : ℝ) + 28) ^ 2 * (𝒜        (n : ℝ)) ^ 3) := by ring
          _ ≤ 1200 * P := by
              dsimp [P]
              have h1 : (A₁ : ℝ) * (A₂ : ℝ) ≤ ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) := by
                have ha : (A₁ : ℝ) * (A₂ : ℝ) ≤ ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) := by gcongr <;> linarith
                have hb : (1 : ℝ) ≤ ((D : ℝ) + 1) * ((Klog : ℝ) + 10) :=
                  one_le_mul_of_one_le_of_one_le hD1_ge hK10_ge
                calc (A₁ : ℝ) * (A₂ : ℝ) ≤ ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) := ha
                  _ ≤ (((D : ℝ) + 1) * ((Klog : ℝ) + 10)) * (((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1)) :=
                      le_mul_of_one_le_left (by positivity) hb
                  _ = ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) := by ring
              gcongr
      have hP_term_T : (T : ℝ) * 𝒜        (n : ℝ) ≤ 300 * P := by
        calc (T : ℝ) * 𝒜        (n : ℝ)
            ≤ (300 * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ))) * 𝒜        (n : ℝ) := by gcongr
          _ = 300 * ((A₂ : ℝ) * (25 * (D : ℝ) + 28) * (𝒜        (n : ℝ)) ^ 2) := by ring
          _ ≤ 300 * P := by
              dsimp [P]
              have h1 : (A₂ : ℝ) * (25 * (D : ℝ) + 28) ≤
                  ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) *
                  (25 * (D : ℝ) + 28) ^ 2 := by
                have ha : (1 : ℝ) ≤ ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((Klog : ℝ) + 10) :=
                  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1_ge hA11_ge) hK10_ge
                calc (A₂ : ℝ) * (25 * (D : ℝ) + 28)
                    ≤ ((A₂ : ℝ) + 1) * (25 * (D : ℝ) + 28) ^ 2 := by gcongr; linarith
                  _ ≤ (((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((Klog : ℝ) + 10)) *
                        (((A₂ : ℝ) + 1) * (25 * (D : ℝ) + 28) ^ 2) :=
                      le_mul_of_one_le_left (by positivity) ha
                  _ = _ := by ring
              have h2 := mul_le_mul h1 hln2_le (by positivity) (by positivity)
              linarith
      have hP_term_DT : (D : ℝ) * (T : ℝ) * 𝒜        (n : ℝ) ≤ 300 * P := by
        calc (D : ℝ) * (T : ℝ) * 𝒜        (n : ℝ)
            ≤ (D : ℝ) * (300 * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ))) * 𝒜        (n : ℝ) := by gcongr
          _ = 300 * ((D : ℝ) * (A₂ : ℝ) * (25 * (D : ℝ) + 28) * (𝒜        (n : ℝ)) ^ 2) := by ring
          _ ≤ 300 * P := by
              dsimp [P]
              have h1 : (D : ℝ) * (A₂ : ℝ) * (25 * (D : ℝ) + 28) ≤
                  ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) *
                  (25 * (D : ℝ) + 28) ^ 2 := by
                have ha : (1 : ℝ) ≤ ((A₁ : ℝ) + 1) * ((Klog : ℝ) + 10) :=
                  one_le_mul_of_one_le_of_one_le hA11_ge hK10_ge
                calc (D : ℝ) * (A₂ : ℝ) * (25 * (D : ℝ) + 28)
                    ≤ ((D : ℝ) + 1) * ((A₂ : ℝ) + 1) * (25 * (D : ℝ) + 28) ^ 2 := by
                      gcongr <;> linarith
                  _ ≤ (((A₁ : ℝ) + 1) * ((Klog : ℝ) + 10)) *
                        (((D : ℝ) + 1) * ((A₂ : ℝ) + 1) * (25 * (D : ℝ) + 28) ^ 2) :=
                      le_mul_of_one_le_left (by positivity) ha
                  _ = _ := by ring
              have h2 := mul_le_mul h1 hln2_le (by positivity) (by positivity)
              linarith
      have hP_term_MR : (D : ℝ) * ((M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ)) ≤ 2 * P := by
        have h1 : (M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ) ≤
            2 * ((A₁ : ℝ) * (A₂ : ℝ) * (Klog : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2) := by
          have hMR' : (M : ℝ) * (R : ℝ) ≤ (A₁ : ℝ) * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by
            have hA2_1 : (1 : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast le_trans hA₁_pos hA₁_le_A₂
            calc (M : ℝ) * (R : ℝ) ≤ (A₁ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := hMR_bound
              _ ≤ (A₂ : ℝ) * ((A₁ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2) :=
                  le_mul_of_one_le_left (by positivity) hA2_1
              _ = (A₁ : ℝ) * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by ring
          have hMr' : (M : ℝ) * (r : ℝ) ≤ (A₁ : ℝ) * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by
            calc (M : ℝ) * (r : ℝ) ≤ (A₁ : ℝ) ^ 2 * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := hMr_bound
              _ ≤ (A₁ : ℝ) * (A₂ : ℝ) * ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2 := by
                  have : (A₁ : ℝ) ^ 2 ≤ (A₁ : ℝ) * (A₂ : ℝ) := by rw [sq]; gcongr
                  gcongr
          have hK_nn : (0 : ℝ) ≤ (Klog : ℝ) := by positivity
          have hMRK := mul_le_mul_of_nonneg_right hMR' hK_nn
          have hMrK := mul_le_mul_of_nonneg_right hMr' hK_nn
          linarith
        calc (D : ℝ) * ((M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ))
            ≤ (D : ℝ) * (2 * ((A₁ : ℝ) * (A₂ : ℝ) * (Klog : ℝ) *
                ((25 * (D : ℝ) + 28) * 𝒜        (n : ℝ)) ^ 2)) := by gcongr
          _ = 2 * ((D : ℝ) * (A₁ : ℝ) * (A₂ : ℝ) * (Klog : ℝ) *
                (25 * (D : ℝ) + 28) ^ 2 * (𝒜        (n : ℝ)) ^ 2) := by ring
          _ ≤ 2 * P := by
              dsimp [P]
              have h2 : (D : ℝ) * (A₁ : ℝ) * (A₂ : ℝ) * (Klog : ℝ) * (25 * (D : ℝ) + 28) ^ 2 ≤
                  ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) *
                  (25 * (D : ℝ) + 28) ^ 2 := by gcongr <;> linarith
              have h3 := mul_le_mul h2 hln2_le (by positivity) (by positivity)
              linarith
      have hP_term_Dln : (D : ℝ) * 𝒜        (n : ℝ) ≤ P := by
        dsimp [P]
        have h1 : (D : ℝ) ≤ ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) *
            ((Klog : ℝ) + 10) * (25 * (D : ℝ) + 28) ^ 2 := by
          have ha : (1 : ℝ) ≤ ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) * (25 * (D : ℝ) + 28) ^ 2 :=
            one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA11_ge hA21_ge) hK10_ge) h25sq_ge
          calc (D : ℝ) ≤ (D : ℝ) + 1 := by linarith
            _ ≤ ((D : ℝ) + 1) * (((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) * ((Klog : ℝ) + 10) * (25 * (D : ℝ) + 28) ^ 2) :=
                le_mul_of_one_le_right (by positivity) ha
            _ = _ := by ring
        exact mul_le_mul h1 hln_le (by positivity) (by positivity)
      have hP_term_D : (D : ℝ) ≤ P := by
        have : (D : ℝ) ≤ (D : ℝ) * 𝒜        (n : ℝ) := le_mul_of_one_le_right (by positivity) hln_ge1
        linarith
      have hLF_le_P : 𝒜        LF ≤ 1210 * P := by
        have h1 : ((D - 1 : ℕ) : ℝ) * (5 * 𝒜        (n : ℝ) + 3 + 4 * (T : ℝ) * 𝒜        (n : ℝ) +
            (M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ)) ≤
            (D : ℝ) * (5 * 𝒜        (n : ℝ) + 3 + 4 * (T : ℝ) * 𝒜        (n : ℝ) +
            (M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ)) := by gcongr
        linarith [hLF_log, h1, hP_term_Dln, hP_term_D, hP_term_DT, hP_term_MR]
      have hC_le_P : 𝒜        (C : ℝ) ≤ 610 * P + 2 := by
        have hMRH : (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) ≤ 2 * P := by
          have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
          have h1 : (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) ≤
              (D : ℝ) * ((M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ)) := by
            have h2 : (M : ℝ) * (R : ℝ) * 𝒜        (H₀ : ℝ) ≤ (M : ℝ) * (R : ℝ) * (Klog : ℝ) := by gcongr
            have h3 : (M : ℝ) * (R : ℝ) * (Klog : ℝ) ≤
                (M : ℝ) * (R : ℝ) * (Klog : ℝ) + (M : ℝ) * (r : ℝ) * (Klog : ℝ) := by
              linarith [show (0 : ℝ) ≤ (M : ℝ) * (r : ℝ) * (Klog : ℝ) by positivity]
            exact le_trans (le_trans h2 h3) (le_mul_of_one_le_left (by positivity) hD1')
          linarith [hP_term_MR]
        have hTlm : (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) ≤ 600 * P := by
          calc (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ)))
              ≤ (T : ℝ) * (2 * 𝒜        (n : ℝ)) := by gcongr
            _ = 2 * ((T : ℝ) * 𝒜        (n : ℝ)) := by ring
            _ ≤ 600 * P := by linarith [hP_term_T]
        linarith [hC_log, hlog_small, hTlm, hMRH, hP_ge_ln3, hln_le]
      have hTnT : (T : ℝ) * 𝒜        ((n : ℝ) * (T : ℝ)) ≤ 600 * P := by
        calc (T : ℝ) * 𝒜        ((n : ℝ) * (T : ℝ))
            ≤ (T : ℝ) * (2 * 𝒜        (n : ℝ)) := by gcongr
          _ = 2 * ((T : ℝ) * 𝒜        (n : ℝ)) := by ring
          _ ≤ 600 * P := by linarith [hP_term_T]
      have hTnLM : (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ))) ≤ 600 * P := by
        calc (T : ℝ) * 𝒜        ((n : ℝ) * ((L : ℝ) + (M : ℝ)))
            ≤ (T : ℝ) * (2 * 𝒜        (n : ℝ)) := by gcongr
          _ = 2 * ((T : ℝ) * 𝒜        (n : ℝ)) := by ring
          _ ≤ 600 * P := by linarith [hP_term_T]
      have hT2pi : (T : ℝ) * 𝒜        (2 * π) ≤ 300 * P := by
        calc (T : ℝ) * 𝒜        (2 * π) ≤ (T : ℝ) * 𝒜        (n : ℝ) := by gcongr
          _ ≤ 300 * P := hP_term_T
      have hP_eq : (5000 : ℝ) * ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) *
          ((Klog : ℝ) + 10) * (25 * (D : ℝ) + 28) ^ 2 * (𝒜        (n : ℝ)) ^ 3 = 5000 * P := by
        dsimp [P]; ring
      linarith [hLF_le_P, hC_le_P, hTnT, hTnLM, hT2pi, hP_term_rT, hlog_2, hlog_r,
        hlog_T, hlog_M, hLM_log, hP_ge_ln3, hln_le, hnCpoly, hP_eq]
    calc 𝒯        (𝒜        (LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP))))
        < 𝒯        (-2) := 𝔙.mpr               hlt_exp
      _ < 1 / 3 := by
          rw [𝔥           , inv_lt_iff_one_lt_mul₀ (𝔈            2)]
          have he : (2 : ℝ) ≤ 𝒯        1 := by linarith [𝓋                   (1 : ℝ)]
          have he2 : (4 : ℝ) ≤ 𝒯        2 := by
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ (𝒯        1) ^ 2 := by gcongr
              _ = 𝒯        2 := by rw [← 𝓳               ]; norm_num
          linarith
  linarith

set_option maxHeartbeats 1600000 in
lemma gelfond_lower_bound (z : ℂ) (hz_int : IsIntegral ℤ z) (hz_norm : ‖z‖ = 1)
    (hz_nru : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 𝒯        (-ε * (n : ℝ)) ≤ ‖1 - z ^ n‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨d, H₀, v, hd_pos, hH₀_ge, hv_eq, hv_le⟩ := power_basis_coords hz_int
  obtain ⟨D, H, hD_ge, hH_ge, hliouv⟩ := liouville_bound hz_int
  let γ : ℝ := 𝔂           z / (2 * π)
  have hγ_abs : |γ| ≤ 1 / 2 := by
    dsimp [γ]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
    have harg1 : -π < 𝔂           z := 𝕟                     z
    have harg2 : 𝔂           z ≤ π := 𝕦                 z
    rw [abs_le]
    constructor <;> linarith
  have hz_exp : z = 𝒪           (2 * π * I * (γ : ℂ)) := by
    have h1 := 𝕚                              z
    rw [hz_norm, 𝕘                 , one_mul] at h1
    rw [← h1]
    congr 1
    dsimp [γ]
    have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * π).ne'
    push_cast
    field_simp [hpi]
  let A₁ : ℕ := 600 * d
  let Klog : ℕ := 𝓊        (𝒜        (H₀ : ℝ)) + 𝓊        (𝒜        H) + 1
  let A₂ : ℕ := max A₁ (D * A₁ * A₁ * Klog + 10)
  have hA₁_pos : 1 ≤ A₁ := by dsimp [A₁]; omega
  have hA₁_le_A₂ : A₁ ≤ A₂ := le_max_left _ _
  have hA₂_ge : D * A₁ * A₁ * Klog + 10 ≤ A₂ := le_max_right _ _
  -- Asymptotic threshold N₀ for large n
  have hlog_sublin : Tendsto (fun n : ℕ => (𝒜        (n : ℝ)) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := 𝓨                                      1 0 3 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => (𝒜        x) ^ 3 / x) atTop (𝓝 0) := by
      simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun n : ℕ => 𝒜        (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := 𝓨                                      1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => 𝒜        x / x) atTop (𝓝 0) := by
      simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hlog_atTop : Tendsto (fun n : ℕ => 𝒜        (n : ℝ)) atTop atTop :=
    𝕼.comp                      tendsto_natCast_atTop_atTop
  let Cbig : ℝ := ((A₁ + A₂ + 300 * A₂ : ℕ) : ℝ) * (25 * (D : ℝ) + 25 + 3) + 100
  let Cpoly : ℝ := (5000 : ℝ) * ((D : ℝ) + 1) * ((A₁ : ℝ) + 1) * ((A₂ : ℝ) + 1) *
    ((Klog : ℝ) + 10) * (25 * (D : ℝ) + 28) ^ 2
  have hEv1 : ∀ᶠ n : ℕ in atTop, (100 : ℕ) ≤ n := eventually_ge_atTop 100
  have hEv2 : ∀ᶠ n : ℕ in atTop, Cbig * 𝒜        (n : ℝ) ≤ (n : ℝ) := by
    have h := (hlog_div.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (Cbig + 1))))
    filter_upwards [h, eventually_ge_atTop 2] with n hn h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_lt_iff₀ hn_pos] at hn
    have hlog_nn : 0 ≤ 𝒜        (n : ℝ) := 𝓷               (by exact_mod_cast (by omega : 1 ≤ n))
    have : Cbig * 𝒜        (n : ℝ) ≤ (Cbig + 1) * 𝒜        (n : ℝ) := by nlinarith
    have hcb : (1 / (Cbig + 1)) * (n : ℝ) * (Cbig + 1) = (n : ℝ) := by
      have : Cbig + 1 ≠ 0 := by positivity
      field_simp [this]
    nlinarith
  have hEv3 : ∀ᶠ n : ℕ in atTop, Cpoly * (𝒜        (n : ℝ)) ^ 3 + 100 ≤ ε * (n : ℝ) := by
    have h := hlog_sublin.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (2 * (Cpoly + 1))))
    have hlin : ∀ᶠ n : ℕ in atTop, (200 : ℝ) ≤ ε * (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (𝓊        (200 / ε) + 1)] with n hn
      have h1 : 200 / ε ≤ (n : ℝ) := le_trans (𝓶           _) (by exact_mod_cast (by omega : 𝓊        (200 / ε) ≤ n))
      rw [div_le_iff₀ hε] at h1
      linarith
    filter_upwards [h, hlin, eventually_ge_atTop 2] with n hn hlin_n h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_lt_iff₀ hn_pos] at hn
    have hcb : (ε / (2 * (Cpoly + 1))) * (n : ℝ) * (Cpoly + 1) = (ε / 2) * (n : ℝ) := by
      have : Cpoly + 1 ≠ 0 := by positivity
      field_simp [this]
    have h3nn : 0 ≤ (𝒜        (n : ℝ)) ^ 3 := by
      exact pow_nonneg (𝓷               (by exact_mod_cast (by omega : 1 ≤ n))) 3
    nlinarith
  have hEv4 : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ 𝒜        (n : ℝ) :=
    hlog_atTop.eventually (eventually_ge_atTop 10)
  filter_upwards [hEv1, hEv2, hEv3, hEv4] with n hn100 hnCbig hnCpoly hnlog10
  by_contra hlt
  push Not at hlt
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let k : ℤ := round ((n : ℝ) * γ)
  have hδ : |(n : ℝ) * γ - (k : ℝ)| ≤ 𝒯        (-ε * (n : ℝ)) := by
    have h1 := dist_int_le_of_norm_one_sub_exp (γ := γ) n
    have hzn : z ^ n = 𝒪           (2 * π * I * ((n : ℝ) * γ : ℂ)) := by
      rw [hz_exp, ← 𝔊                  ]
      congr 1; push_cast; ring
    rw [← hzn] at h1
    have hpos : 0 ≤ ‖1 - z ^ n‖ := norm_nonneg _
    linarith
  have hk_abs : |k| ≤ (n : ℤ) := by
    have h1 : |(n : ℝ) * γ - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have h2 : |(n : ℝ) * γ| ≤ (n : ℝ) / 2 := by
      rw [abs_mul, abs_of_pos hn_real_pos]
      nlinarith
    have h3 : |(k : ℝ)| ≤ (n : ℝ) / 2 + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ)) ((n : ℝ) * γ)
      rw [abs_sub_comm] at this
      linarith
    have h4 : |(k : ℝ)| ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    exact_mod_cast h4
  -- Parameters for this n
  let R : ℕ := 𝓊        ((25 * (D : ℝ) + 25) * 𝒜        (n : ℝ)) + 2
  let M : ℕ := A₁ * R
  let L : ℕ := A₂ * R
  let T : ℕ := 300 * L
  have hR_ge : 2 ≤ R := 𝔡               2 _
  have hR_ge_log : (25 * (D : ℝ) + 25) * 𝒜        (n : ℝ) ≤ (R : ℝ) := by
    have h1 : (25 * (D : ℝ) + 25) * 𝒜        (n : ℝ) ≤ (𝓊        ((25 * (D : ℝ) + 25) * 𝒜        (n : ℝ)) : ℝ) :=
      𝓶           _
    have h2 : (𝓊        ((25 * (D : ℝ) + 25) * 𝒜        (n : ℝ)) : ℝ) ≤ (R : ℝ) := by
      dsimp only [R]
      exact_mod_cast 𝓴                _ 2
    linarith
  have hR_le_log : (R : ℝ) ≤ (25 * (D : ℝ) + 28) * 𝒜        (n : ℝ) := by
    have h1 : (𝓊        ((25 * (D : ℝ) + 25) * 𝒜        (n : ℝ)) : ℝ) <
        (25 * (D : ℝ) + 25) * 𝒜        (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hRcast : (R : ℝ) = (𝓊        ((25 * (D : ℝ) + 25) * 𝒜        (n : ℝ)) : ℝ) + 2 := by
      simp [R]
    nlinarith
  have hM_pos : 1 ≤ M := by dsimp [M]; nlinarith
  have hL_pos : 1 ≤ L := by dsimp [L]; nlinarith
  have hT_pos : 1 ≤ T := by dsimp [T]; omega
  have hM_le_L : M ≤ L := 𝓓                    R hA₁_le_A₂
  have hL_le_T : L ≤ T := by dsimp [T]; omega
  have hLMT_le_n : ((L + M + T : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h1 : ((L + M + T : ℕ) : ℝ) = ((A₁ + A₂ + 300 * A₂ : ℕ) : ℝ) * (R : ℝ) := by
      dsimp [L, M, T]; push_cast; ring
    rw [h1]
    have h2 : ((A₁ + A₂ + 300 * A₂ : ℕ) : ℝ) * (R : ℝ) ≤ Cbig * 𝒜        (n : ℝ) := by
      dsimp [Cbig]
      nlinarith
    linarith
  -- Step 1: Siegel's Lemma
  let Mmax : ℕ := (n * (L + M)) ^ T * H₀ ^ (M * R)
  let eqIdx := Fin R × Fin T × Fin d
  let varIdx := Fin L × Fin M
  let eEq : eqIdx ≃ Fin (d * R * T) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      (((finProdFinEquiv.trans (Equiv.refl _)).prodCongr (Equiv.refl _)).trans
        (finProdFinEquiv.trans (finCongr (by ring))))
  let eVar : varIdx ≃ Fin (L * M) := finProdFinEquiv
  let A_mat : Fin (d * R * T) → Fin (L * M) → ℤ := fun i j =>
    let ⟨rIdx, tIdx, dIdx⟩ := eEq.symm i
    let ⟨aIdx, bIdx⟩ := eVar.symm j
    ((aIdx : ℤ) * (n : ℤ) + (bIdx : ℤ) * k) ^ (tIdx : ℕ) * v ((bIdx : ℕ) * (rIdx : ℕ)) dIdx
  have hA_bound : ∀ i j, |A_mat i j| ≤ (Mmax : ℤ) := by
    intro i j
    dsimp [A_mat]
    set rIdx := (eEq.symm i).1
    set tIdx := (eEq.symm i).2.1
    set dIdx := (eEq.symm i).2.2
    set aIdx := (eVar.symm j).1
    set bIdx := (eVar.symm j).2
    rw [abs_mul, abs_pow]
    have h1 : |(aIdx : ℤ) * (n : ℤ) + (bIdx : ℤ) * k| ≤ ((n * (L + M) : ℕ) : ℤ) := by
      calc |(aIdx : ℤ) * (n : ℤ) + (bIdx : ℤ) * k|
          ≤ |(aIdx : ℤ) * (n : ℤ)| + |(bIdx : ℤ) * k| := abs_add_le _ _
        _ = (aIdx : ℤ) * (n : ℤ) + (bIdx : ℤ) * |k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (𝒢               _),
              abs_of_nonneg (𝒢               _), abs_of_nonneg (𝒢               _)]
        _ ≤ (L : ℤ) * (n : ℤ) + (M : ℤ) * (n : ℤ) := by
            have ha : (aIdx : ℤ) ≤ (L : ℤ) := by exact_mod_cast aIdx.isLt.le
            have hb : (bIdx : ℤ) ≤ (M : ℤ) := by exact_mod_cast bIdx.isLt.le
            have h1' : (aIdx : ℤ) * (n : ℤ) ≤ (L : ℤ) * (n : ℤ) :=
              mul_le_mul_of_nonneg_right ha (𝒢               _)
            have h2' : (bIdx : ℤ) * |k| ≤ (M : ℤ) * (n : ℤ) :=
              mul_le_mul hb hk_abs (abs_nonneg _) (𝒢               _)
            linarith
        _ = ((n * (L + M) : ℕ) : ℤ) := by push_cast; ring
    have hpow1 : |(aIdx : ℤ) * (n : ℤ) + (bIdx : ℤ) * k| ^ (tIdx : ℕ) ≤
        ((n * (L + M) : ℕ) : ℤ) ^ T := by
      calc |(aIdx : ℤ) * (n : ℤ) + (bIdx : ℤ) * k| ^ (tIdx : ℕ)
          ≤ ((n * (L + M) : ℕ) : ℤ) ^ (tIdx : ℕ) := pow_le_pow_left₀ (abs_nonneg _) h1 _
        _ ≤ ((n * (L + M) : ℕ) : ℤ) ^ T :=
            pow_le_pow_right₀ (by exact_mod_cast (by nlinarith : 1 ≤ n * (L + M))) tIdx.isLt.le
    have hpow2 : |v ((bIdx : ℕ) * (rIdx : ℕ)) dIdx| ≤ (H₀ : ℤ) ^ (M * R) := by
      calc |v ((bIdx : ℕ) * (rIdx : ℕ)) dIdx|
          ≤ (H₀ : ℤ) ^ ((bIdx : ℕ) * (rIdx : ℕ)) := hv_le _ _
        _ ≤ (H₀ : ℤ) ^ (M * R) :=
            pow_le_pow_right₀ (by exact_mod_cast hH₀_ge) (Nat.mul_le_mul bIdx.isLt.le rIdx.isLt.le)
    have hMmax : (Mmax : ℤ) = ((n * (L + M) : ℕ) : ℤ) ^ T * (H₀ : ℤ) ^ (M * R) := by
      simp [Mmax]
    rw [hMmax]
    exact mul_le_mul hpow1 hpow2 (abs_nonneg _) (by positivity)
  have h2mN : 2 * (d * R * T) ≤ L * M := by
    dsimp only [T, M, A₁]
    exact le_of_eq (by ring)
  have hLM_pos : 0 < L * M := 𝔐           hL_pos hM_pos
  obtain ⟨cVec, hc_ne, hc_ker, hc_bound⟩ := siegel_lemma h2mN hLM_pos A_mat Mmax hA_bound
  let c : Fin L → Fin M → ℤ := fun a b => cVec (eVar (a, b))
  let C : ℕ := 2 * (L * M) * Mmax + 1
  have hc_le : ∀ a b, |c a b| ≤ (C : ℤ) := fun a b => hc_bound (eVar (a, b))
  have hc_nonzero : ∃ a b, c a b ≠ 0 := by
    rcases hc_ne with ⟨j, hj⟩
    refine ⟨(eVar.symm j).1, (eVar.symm j).2, ?_⟩
    simpa [c] using hj
  let A_val : ℕ → ℕ → ℂ := fun j t =>
    ∑ a : Fin L, ∑ b : Fin M, (c a b : ℂ) * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) ^ t *
      z ^ ((b : ℕ) * j)
  have hA_base : ∀ j < R, ∀ t < T, A_val j t = 0 := by
    intro j hj t ht
    have hcoord0 : ∀ dIdx : Fin d,
        ∑ a : Fin L, ∑ b : Fin M,
          ((a : ℤ) * (n : ℤ) + (b : ℤ) * k) ^ t * v ((b : ℕ) * j) dIdx * c a b = 0 := by
      intro dIdx
      have hker := hc_ker (eEq (⟨j, hj⟩, ⟨t, ht⟩, dIdx))
      rw [← Equiv.sum_comp eVar] at hker
      rw [𝕎                    ] at hker
      simpa [A_mat, c] using hker
    dsimp [A_val]
    have hrew : ∀ a : Fin L, ∀ b : Fin M,
        (c a b : ℂ) * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) ^ t * z ^ ((b : ℕ) * j) =
        ∑ dIdx : Fin d,
          ((((a : ℤ) * (n : ℤ) + (b : ℤ) * k) ^ t * v ((b : ℕ) * j) dIdx * c a b : ℤ) : ℂ) *
            z ^ (dIdx : ℕ) := by
      intro a b
      rw [hv_eq ((b : ℕ) * j), 𝓃             ]
      apply 𝒴                rfl
      intro dIdx _
      push_cast; ring
    simp_rw [hrew]
    simp_rw [𝓒               (s := 𝒷           (α := Fin M)) (t := 𝒷           (α := Fin d))]
    rw [𝓒              ]
    apply 𝓘                 
    intro dIdx _
    have hsum0 : (∑ a : Fin L, ∑ b : Fin M,
        ((((a : ℤ) * (n : ℤ) + (b : ℤ) * k) ^ t * v ((b : ℕ) * j) dIdx * c a b : ℤ) : ℂ)) = 0 := by
      have := hcoord0 dIdx
      exact_mod_cast this
    have hpull : (∑ a : Fin L, ∑ b : Fin M,
        ((((a : ℤ) * (n : ℤ) + (b : ℤ) * k) ^ t * v ((b : ℕ) * j) dIdx * c a b : ℤ) : ℂ) *
          z ^ (dIdx : ℕ)) =
        (∑ a : Fin L, ∑ b : Fin M,
          ((((a : ℤ) * (n : ℤ) + (b : ℤ) * k) ^ t * v ((b : ℕ) * j) dIdx * c a b : ℤ) : ℂ)) *
          z ^ (dIdx : ℕ) := by
      simp_rw [𝓣             ]
    rw [hpull, hsum0, zero_mul]
  -- Step 2: Entire function F and its derivatives
  let F : ℂ → ℂ := fun w =>
    ∑ a : Fin L, ∑ b : Fin M, (c a b : ℂ) * 𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w)
  have hF_diff : Differentiable ℂ F := by
    apply Differentiable.fun_sum
    intro a _
    apply Differentiable.fun_sum
    intro b _
    exact (differentiable_const _).mul ((differentiable_id.const_mul _).cexp)
  have hF_deriv : ∀ t : ℕ, ∀ j : ℕ,
      iteratedDeriv t F (j : ℂ) =
        (2 * π * I) ^ t *
          ∑ a : Fin L, ∑ b : Fin M, (c a b : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ) ^ t *
            z ^ ((b : ℕ) * j) := by
    intro t j
    have hcd1 : ∀ a ∈ (𝒷           : Finset (Fin L)),
        ContDiffAt ℂ t (fun w => ∑ b : Fin M, (c a b : ℂ) *
          𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w)) (j : ℂ) := by
      intro a _
      have hd : Differentiable ℂ (fun w => ∑ b : Fin M, (c a b : ℂ) *
          𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w)) := by
        apply Differentiable.fun_sum
        intro b _
        exact (differentiable_const _).mul ((differentiable_id.const_mul _).cexp)
      exact (hd.contDiff (n := ⊤)).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_sum hcd1, 𝓃             ]
    apply 𝒴                rfl
    intro a _
    have hcd2 : ∀ b ∈ (𝒷           : Finset (Fin M)),
        ContDiffAt ℂ t (fun w => (c a b : ℂ) *
          𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w)) (j : ℂ) := by
      intro b _
      have hd : Differentiable ℂ (fun w => (c a b : ℂ) *
          𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w)) :=
        (differentiable_const _).mul ((differentiable_id.const_mul _).cexp)
      exact (hd.contDiff (n := ⊤)).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_sum hcd2, 𝓃             ]
    apply 𝒴                rfl
    intro b _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul]
    have hexp_j : 𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * (j : ℂ)) =
        z ^ ((b : ℕ) * j) := by
      have harg : 2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * (j : ℂ) =
          (((a : ℕ) * j : ℕ) : ℂ) * (2 * π * I) +
          (((b : ℕ) * j : ℕ) : ℂ) * (2 * π * I * (γ : ℂ)) := by
        push_cast; ring
      rw [harg, 𝔔              , 𝕢                               , one_mul,
        𝔊                  , ← hz_exp]
    rw [hexp_j, mul_pow]
    ring
  -- Error bound between n^t * F^(t)(j) / (2πi)^t and A_val j t
  let Err : ℝ := (L * M : ℝ) * (C : ℝ) * (T : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T * (M : ℝ) *
    𝒯        (-ε * (n : ℝ))
  have hErr_nonneg : 0 ≤ Err := by positivity
  have hF_approx : ∀ j : ℕ, ∀ t < T,
      ‖(n : ℂ) ^ t * (iteratedDeriv t F (j : ℂ) / (2 * π * I) ^ t) - A_val j t‖ ≤ Err := by
    intro j t ht
    have h2pi_ne : (2 * π * I : ℂ) ^ t ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hF_deriv t j, mul_div_cancel_left₀ _ h2pi_ne, 𝓃             ]
    dsimp [A_val]
    rw [← 𝓠                     ]
    calc ‖∑ a : Fin L, ((n : ℂ) ^ t * ∑ b : Fin M, (c a b : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ) ^ t *
            z ^ ((b : ℕ) * j) -
            ∑ b : Fin M, (c a b : ℂ) * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) ^ t *
            z ^ ((b : ℕ) * j))‖
        ≤ ∑ a : Fin L, ‖(n : ℂ) ^ t * ∑ b : Fin M, (c a b : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ) ^ t *
            z ^ ((b : ℕ) * j) -
            ∑ b : Fin M, (c a b : ℂ) * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) ^ t *
            z ^ ((b : ℕ) * j)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin L, (M : ℝ) * ((C : ℝ) * (T : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T * (M : ℝ) *
            𝒯        (-ε * (n : ℝ))) := by
          apply 𝒲                
          intro a _
          rw [𝓃             , ← 𝓠                     ]
          calc ‖∑ b : Fin M, ((n : ℂ) ^ t * ((c a b : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ) ^ t *
                  z ^ ((b : ℕ) * j)) -
                  (c a b : ℂ) * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) ^ t *
                  z ^ ((b : ℕ) * j))‖
              ≤ ∑ b : Fin M, ‖(n : ℂ) ^ t * ((c a b : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ) ^ t *
                  z ^ ((b : ℕ) * j)) -
                  (c a b : ℂ) * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) ^ t *
                  z ^ ((b : ℕ) * j)‖ := norm_sum_le _ _
            _ ≤ ∑ _b : Fin M, (C : ℝ) * (T : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T * (M : ℝ) *
                  𝒯        (-ε * (n : ℝ)) := by
                apply 𝒲                
                intro b _
                set u : ℂ := (((a : ℝ) * (n : ℝ) + (b : ℝ) * ((n : ℝ) * γ) : ℝ) : ℂ)
                set v' : ℂ := ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ)
                have hfac : (n : ℂ) ^ t * ((c a b : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ) ^ t *
                    z ^ ((b : ℕ) * j)) -
                    (c a b : ℂ) * v' ^ t * z ^ ((b : ℕ) * j) =
                    (c a b : ℂ) * (u ^ t - v' ^ t) * z ^ ((b : ℕ) * j) := by
                  have hu : (n : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ) = u := by
                    dsimp [u]; push_cast; ring
                  calc (n : ℂ) ^ t * ((c a b : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ) ^ t * z ^ ((b : ℕ) * j)) -
                        (c a b : ℂ) * v' ^ t * z ^ ((b : ℕ) * j)
                      = (c a b : ℂ) * (((n : ℂ) * ((a : ℝ) + (b : ℝ) * γ : ℂ)) ^ t - v' ^ t) * z ^ ((b : ℕ) * j) := by
                        rw [mul_pow]; ring
                    _ = (c a b : ℂ) * (u ^ t - v' ^ t) * z ^ ((b : ℕ) * j) := by rw [hu]
                rw [hfac, norm_mul, norm_mul, norm_pow, hz_norm, one_pow, mul_one]
                have hcab : ‖(c a b : ℂ)‖ ≤ (C : ℝ) := by
                  rw [𝓀                   , ← 𝓐           ]
                  exact_mod_cast hc_le a b
                have hB_ge : (1 : ℝ) ≤ ((n * (L + M) : ℕ) : ℝ) := by
                  exact_mod_cast (by nlinarith : 1 ≤ n * (L + M))
                have hu_le : ‖u‖ ≤ ((n * (L + M) : ℕ) : ℝ) := by
                  dsimp [u]
                  rw [𝓆                , 𝓅               ]
                  calc |(a : ℝ) * (n : ℝ) + (b : ℝ) * ((n : ℝ) * γ)|
                      ≤ |(a : ℝ) * (n : ℝ)| + |(b : ℝ) * ((n : ℝ) * γ)| := abs_add_le _ _
                    _ = (a : ℝ) * (n : ℝ) + (b : ℝ) * (n : ℝ) * |γ| := by
                        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (𝒢               _),
                          abs_of_nonneg (𝒢               _), abs_of_nonneg (𝒢               _)]
                        ring
                    _ ≤ (L : ℝ) * (n : ℝ) + (M : ℝ) * (n : ℝ) * 1 := by
                        have ha : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast a.isLt.le
                        have hb : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast b.isLt.le
                        have hγ1 : |γ| ≤ 1 := le_trans hγ_abs (by norm_num)
                        gcongr
                    _ = ((n * (L + M) : ℕ) : ℝ) := by push_cast; ring
                have hv'_le : ‖v'‖ ≤ ((n * (L + M) : ℕ) : ℝ) := by
                  dsimp [v']
                  have h1 : ‖(((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℤ) : ℂ)‖ =
                      |((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℤ)| := by
                    rw [𝓀                   , 𝓐           ]
                  have hcast : ((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℂ) =
                      (((a : ℤ) * (n : ℤ) + (b : ℤ) * k : ℤ) : ℂ) := by push_cast; rfl
                  rw [hcast, h1]
                  have habs : |(a : ℤ) * (n : ℤ) + (b : ℤ) * k| ≤ ((n * (L + M) : ℕ) : ℤ) := by
                    calc |(a : ℤ) * (n : ℤ) + (b : ℤ) * k|
                        ≤ |(a : ℤ) * (n : ℤ)| + |(b : ℤ) * k| := abs_add_le _ _
                      _ = (a : ℤ) * (n : ℤ) + (b : ℤ) * |k| := by
                          rw [abs_mul, abs_mul, abs_of_nonneg (𝒢               _),
                            abs_of_nonneg (𝒢               _), abs_of_nonneg (𝒢               _)]
                      _ ≤ (L : ℤ) * (n : ℤ) + (M : ℤ) * (n : ℤ) := by
                          have ha : (a : ℤ) ≤ (L : ℤ) := by exact_mod_cast a.isLt.le
                          have hb : (b : ℤ) ≤ (M : ℤ) := by exact_mod_cast b.isLt.le
                          nlinarith [abs_nonneg k]
                      _ = ((n * (L + M) : ℕ) : ℤ) := by push_cast; ring
                  exact_mod_cast habs
                have huv : ‖u - v'‖ ≤ (M : ℝ) * 𝒯        (-ε * (n : ℝ)) := by
                  have hsub : u - v' = (((b : ℝ) * ((n : ℝ) * γ - (k : ℝ)) : ℝ) : ℂ) := by
                    dsimp [u, v']; push_cast; ring
                  rw [hsub, 𝓆                , 𝓅               , abs_mul,
                    abs_of_nonneg (𝒢               _)]
                  have hb : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast b.isLt.le
                  exact mul_le_mul hb hδ (abs_nonneg _) (𝒢               _)
                have hpow_diff := norm_pow_sub_pow_le hB_ge hu_le hv'_le t
                calc ‖(c a b : ℂ)‖ * ‖u ^ t - v' ^ t‖
                    ≤ (C : ℝ) * ((t : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ t * ‖u - v'‖) :=
                      mul_le_mul hcab hpow_diff (norm_nonneg _) (by positivity)
                  _ ≤ (C : ℝ) * ((T : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T *
                        ((M : ℝ) * 𝒯        (-ε * (n : ℝ)))) := by
                      gcongr
                  _ = (C : ℝ) * (T : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T * (M : ℝ) *
                        𝒯        (-ε * (n : ℝ)) := by ring
            _ = (M : ℝ) * ((C : ℝ) * (T : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T * (M : ℝ) *
                  𝒯        (-ε * (n : ℝ))) := by
                simp [𝒾               , nsmul_eq_mul]
      _ = Err := by
          simp only [𝒾               , 𝔓               , 𝓮               , nsmul_eq_mul, Err]
          ring
  -- Step 3: Induction on r from R to M
  have hInd : ∀ s : ℕ, R + s ≤ M → ∀ j < R + s, ∀ t < T, A_val j t = 0 := by
    intro s
    induction s with
    | zero =>
      intro _ j hj t ht
      exact hA_base j (by simpa using hj) t ht
    | succ s ih =>
      intro hs_le
      set r : ℕ := R + s
      have hr_ge : R ≤ r := 𝓴                R s
      have hr_lt : r < M := by omega
      have hr_pos : 1 ≤ r := by omega
      have hprev : ∀ j < r, ∀ t < T, A_val j t = 0 := ih (by omega)
      intro j hj t₀ ht₀
      rcases lt_or_eq_of_le (𝓂.mp               hj) with hjlt | rfl
      · exact hprev j hjlt t₀ ht₀
      · by_contra hAne
        -- Upper bound on F^(t)(j) for j < r, t < T
        let Merr : ℝ := (2 * π) ^ T * Err
        have hMerr0 : 0 ≤ Merr := by positivity
        have hMerr : ∀ j' < r, ∀ t < T, ‖iteratedDeriv t F (j' : ℂ)‖ ≤ Merr := by
          intro j' hj' t ht
          have h1 := hF_approx j' t ht
          rw [hprev j' hj' t ht, sub_zero, norm_mul, norm_div, norm_pow, norm_pow,
            𝒱                   ] at h1
          have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
            rw [norm_mul, norm_mul, 𝓵             , mul_one, 𝓩                 ,
              𝓆                , 𝓅               , abs_of_pos 𝓑          ]
          rw [h2pi] at h1
          have hnt_ge : (1 : ℝ) ≤ (n : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast hn_pos)
          have hdiv_le : ‖iteratedDeriv t F (j' : ℂ)‖ / (2 * π) ^ t ≤ Err := by
            have hnn : 0 ≤ ‖iteratedDeriv t F (j' : ℂ)‖ / (2 * π) ^ t := by positivity
            calc ‖iteratedDeriv t F (j' : ℂ)‖ / (2 * π) ^ t
                ≤ (n : ℝ) ^ t * (‖iteratedDeriv t F (j' : ℂ)‖ / (2 * π) ^ t) :=
                  le_mul_of_one_le_left hnn hnt_ge
              _ ≤ Err := h1
          rw [div_le_iff₀ (by positivity)] at hdiv_le
          have h2pi_ge : (1 : ℝ) ≤ 2 * π := by linarith [𝓲               ]
          calc ‖iteratedDeriv t F (j' : ℂ)‖ ≤ Err * (2 * π) ^ t := hdiv_le
            _ ≤ Err * (2 * π) ^ T := by gcongr
            _ = Merr := mul_comm _ _
        -- Upper bound on F on sphere ‖w‖ = 9 * r
        let MF : ℝ := (L * M : ℝ) * (C : ℝ) * 𝒯        (114 * (L : ℝ) * (r : ℝ))
        have hMF0 : 0 ≤ MF := by positivity
        have hMF : ∀ w : ℂ, ‖w‖ = 9 * (r : ℝ) → ‖F w‖ ≤ MF := by
          intro w hw
          calc ‖F w‖ ≤ ∑ a : Fin L, ‖∑ b : Fin M, (c a b : ℂ) *
                𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w)‖ := norm_sum_le _ _
            _ ≤ ∑ _a : Fin L, (M : ℝ) * ((C : ℝ) * 𝒯        (114 * (L : ℝ) * (r : ℝ))) := by
                apply 𝒲                
                intro a _
                calc ‖∑ b : Fin M, (c a b : ℂ) *
                      𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w)‖
                    ≤ ∑ b : Fin M, ‖(c a b : ℂ) *
                      𝒪           (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w)‖ := norm_sum_le _ _
                  _ ≤ ∑ _b : Fin M, (C : ℝ) * 𝒯        (114 * (L : ℝ) * (r : ℝ)) := by
                      apply 𝒲                
                      intro b _
                      rw [norm_mul, 𝕜               ]
                      have hcab : ‖(c a b : ℂ)‖ ≤ (C : ℝ) := by
                        rw [𝓀                   , ← 𝓐           ]
                        exact_mod_cast hc_le a b
                      have hre_le : (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w).re ≤
                          114 * (L : ℝ) * (r : ℝ) := by
                        calc (2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w).re
                            ≤ ‖2 * π * I * ((a : ℝ) + (b : ℝ) * γ : ℂ) * w‖ := 𝕔                  _
                          _ = 2 * π * |(a : ℝ) + (b : ℝ) * γ| * (9 * (r : ℝ)) := by
                              rw [norm_mul, norm_mul, norm_mul, norm_mul, hw,
                                𝓵             , mul_one, 𝓩                 ,
                                𝓆                , 𝓅               , abs_of_pos 𝓑          ]
                              have hcast : ((a : ℝ) + (b : ℝ) * γ : ℂ) = (((a : ℝ) + (b : ℝ) * γ : ℝ) : ℂ) := by
                                push_cast; rfl
                              rw [hcast, 𝓆                , 𝓅               ]
                          _ ≤ 2 * π * (2 * (L : ℝ)) * (9 * (r : ℝ)) := by
                              have hab : |(a : ℝ) + (b : ℝ) * γ| ≤ 2 * (L : ℝ) := by
                                calc |(a : ℝ) + (b : ℝ) * γ|
                                    ≤ |(a : ℝ)| + |(b : ℝ) * γ| := abs_add_le _ _
                                  _ = (a : ℝ) + (b : ℝ) * |γ| := by
                                      rw [abs_of_nonneg (𝒢               _), abs_mul,
                                        abs_of_nonneg (𝒢               _)]
                                  _ ≤ (L : ℝ) + (L : ℝ) * 1 := by
                                      have ha : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast a.isLt.le
                                      have hb : (b : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans b.isLt.le hM_le_L)
                                      have hγ1 : |γ| ≤ 1 := le_trans hγ_abs (by norm_num)
                                      nlinarith
                                  _ = 2 * (L : ℝ) := by ring
                              gcongr
                          _ = 36 * π * (L : ℝ) * (r : ℝ) := by ring
                          _ ≤ 114 * (L : ℝ) * (r : ℝ) := by
                              have hpi : π < 3.15 := 𝔢            
                              have hLr_nn : 0 ≤ (L : ℝ) * (r : ℝ) := by positivity
                              nlinarith
                      exact mul_le_mul hcab (𝖅.mpr               hre_le) (by positivity) (by positivity)
                  _ = (M : ℝ) * ((C : ℝ) * 𝒯        (114 * (L : ℝ) * (r : ℝ))) := by
                      simp [𝒾               , nsmul_eq_mul]
            _ = MF := by
                simp only [𝒾               , 𝔓               , 𝓮               , nsmul_eq_mul, MF]
                ring
        -- Extrapolation bound at (r, t₀)
        have hextrap := extrapolation_deriv_bound hF_diff r T t₀ hr_pos hT_pos Merr MF hMerr0 hMF0 hMerr hMF
        set MP : ℝ := (r : ℝ) * (T : ℝ) ^ 2 * (10 * (r : ℝ)) ^ (r * T + T) *
          (2 : ℝ) ^ (r * T + T) * Merr
        -- Upper bound on ‖A_val r t₀‖
        have hA_upper : ‖A_val r t₀‖ ≤ Err +
            (n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T) + 2 * MP) := by
          have htri : ‖A_val r t₀‖ ≤
              ‖(n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀) - A_val r t₀‖ +
              ‖(n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀)‖ := by
            have : A_val r t₀ =
                (n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀) -
                ((n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀) - A_val r t₀) := by ring
            calc ‖A_val r t₀‖
                = ‖(n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀) -
                    ((n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀) - A_val r t₀)‖ := by rw [← this]
              _ ≤ ‖(n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀)‖ +
                  ‖(n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀) - A_val r t₀‖ := norm_sub_le _ _
              _ = _ := add_comm _ _
          have h2pi_ge : (1 : ℝ) ≤ (2 * π) ^ t₀ := one_le_pow₀ (by linarith [𝓲               ])
          have hterm2 : ‖(n : ℂ) ^ t₀ * (iteratedDeriv t₀ F (r : ℂ) / (2 * π * I) ^ t₀)‖ ≤
              (n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T) + 2 * MP) := by
            rw [norm_mul, norm_div, norm_pow, norm_pow, 𝒱                   ]
            have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
              rw [norm_mul, norm_mul, 𝓵             , mul_one, 𝓩                 ,
                𝓆                , 𝓅               , abs_of_pos 𝓑          ]
            rw [h2pi]
            have hdiv : ‖iteratedDeriv t₀ F (r : ℂ)‖ / (2 * π) ^ t₀ ≤ ‖iteratedDeriv t₀ F (r : ℂ)‖ :=
              div_le_self (norm_nonneg _) h2pi_ge
            have hfac_le : (t₀.factorial : ℝ) ≤ (T : ℝ) ^ T := by
              have h1 : t₀.factorial ≤ t₀ ^ t₀ := Nat.factorial_le_pow t₀
              have h2 : t₀ ^ t₀ ≤ T ^ T :=
                le_trans (Nat.pow_le_pow_left ht₀.le t₀) (𝔑                    hT_pos ht₀.le)
              exact_mod_cast le_trans h1 h2
            have hnt_le : (n : ℝ) ^ t₀ ≤ (n : ℝ) ^ T :=
              pow_le_pow_right₀ (by exact_mod_cast hn_pos) ht₀.le
            calc (n : ℝ) ^ t₀ * (‖iteratedDeriv t₀ F (r : ℂ)‖ / (2 * π) ^ t₀)
                ≤ (n : ℝ) ^ T * ‖iteratedDeriv t₀ F (r : ℂ)‖ :=
                  mul_le_mul hnt_le hdiv (by positivity) (by positivity)
              _ ≤ (n : ℝ) ^ T * ((t₀.factorial : ℝ) * (MF / (4 : ℝ) ^ (r * T) + 2 * MP)) := by
                  gcongr
              _ ≤ (n : ℝ) ^ T * ((T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T) + 2 * MP)) := by
                  gcongr
              _ = (n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T) + 2 * MP) := by ring
          linarith [hF_approx r t₀ ht₀]
        -- Liouville lower bound on ‖A_val r t₀‖
        let Ppoly : ℤ[X] := ∑ b : Fin M,
          𝒽            (∑ a : Fin L, c a b * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k) ^ t₀) *
            𝒶            ^ ((b : ℕ) * r)
        have hPpoly_eval : Polynomial.eval₂ (𝓇               ℂ) z Ppoly = A_val r t₀ := by
          dsimp only [Ppoly, A_val]
          rw [Polynomial.eval₂_finsetSum, 𝓒              ]
          apply 𝒴                rfl
          intro b _
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            eq_intCast]
          push_cast
          rw [𝓣             ]
        have hPpoly_deg : Ppoly.natDegree ≤ M * r := by
          apply 𝔪                                       
          intro b _
          calc (𝒽            _ * 𝒶            ^ ((b : ℕ) * r)).natDegree
              ≤ (𝒽            _).natDegree + (𝒶            ^ ((b : ℕ) * r)).natDegree :=
                𝓯                          
            _ = (b : ℕ) * r := by simp only [𝔯                     , 𝔮                         , zero_add]
            _ ≤ M * r := 𝓓                    r b.isLt.le
        let Bpoly : ℝ := (L : ℝ) * (C : ℝ) * ((n * (L + M) : ℕ) : ℝ) ^ T
        have hPpoly_coeff : ∀ i : ℕ, ‖(Ppoly.coeff i : ℂ)‖ ≤ Bpoly := by
          intro i
          simp only [Ppoly, 𝓰                         , 𝓹                     ,
            𝓸                     ]
          -- Note: each (b : ℕ) * r is distinct for distinct b since r ≥ 1!
          have hsum_le : |∑ b : Fin M, (∑ a : Fin L, c a b * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k) ^ t₀) *
              (if i = (b : ℕ) * r then (1 : ℤ) else 0)| ≤
              (L : ℤ) * (C : ℤ) * ((n * (L + M) : ℕ) : ℤ) ^ T := by
            by_cases hex : ∃ b : Fin M, i = (b : ℕ) * r
            · rcases hex with ⟨b₀, hb₀⟩
              rw [𝒵                    b₀]
              · simp only [hb₀, ↓reduceIte, mul_one]
                calc |∑ a : Fin L, c a b₀ * ((a : ℤ) * (n : ℤ) + (b₀ : ℤ) * k) ^ t₀|
                    ≤ ∑ a : Fin L, |c a b₀ * ((a : ℤ) * (n : ℤ) + (b₀ : ℤ) * k) ^ t₀| :=
                      𝓙                         _ _
                  _ ≤ ∑ _a : Fin L, (C : ℤ) * ((n * (L + M) : ℕ) : ℤ) ^ T := by
                      apply 𝒲                
                      intro a _
                      rw [abs_mul, abs_pow]
                      have h1 : |(a : ℤ) * (n : ℤ) + (b₀ : ℤ) * k| ≤ ((n * (L + M) : ℕ) : ℤ) := by
                        calc |(a : ℤ) * (n : ℤ) + (b₀ : ℤ) * k|
                            ≤ |(a : ℤ) * (n : ℤ)| + |(b₀ : ℤ) * k| := abs_add_le _ _
                          _ = (a : ℤ) * (n : ℤ) + (b₀ : ℤ) * |k| := by
                              rw [abs_mul, abs_mul, abs_of_nonneg (𝒢               _),
                                abs_of_nonneg (𝒢               _), abs_of_nonneg (𝒢               _)]
                          _ ≤ (L : ℤ) * (n : ℤ) + (M : ℤ) * (n : ℤ) := by
                              have ha : (a : ℤ) ≤ (L : ℤ) := by exact_mod_cast a.isLt.le
                              have hb : (b₀ : ℤ) ≤ (M : ℤ) := by exact_mod_cast b₀.isLt.le
                              nlinarith [abs_nonneg k]
                          _ = ((n * (L + M) : ℕ) : ℤ) := by push_cast; ring
                      have hpow : |(a : ℤ) * (n : ℤ) + (b₀ : ℤ) * k| ^ t₀ ≤ ((n * (L + M) : ℕ) : ℤ) ^ T := by
                        calc |(a : ℤ) * (n : ℤ) + (b₀ : ℤ) * k| ^ t₀
                            ≤ ((n * (L + M) : ℕ) : ℤ) ^ t₀ := pow_le_pow_left₀ (abs_nonneg _) h1 _
                          _ ≤ ((n * (L + M) : ℕ) : ℤ) ^ T :=
                              pow_le_pow_right₀ (by exact_mod_cast (by nlinarith : 1 ≤ n * (L + M))) ht₀.le
                      exact mul_le_mul (hc_le a b₀) hpow (by positivity) (by positivity)
                  _ = (L : ℤ) * (C : ℤ) * ((n * (L + M) : ℕ) : ℤ) ^ T := by
                      simp [𝒾               , mul_assoc]
              · intro b _ hbb₀
                have hne : i ≠ (b : ℕ) * r := by
                  rw [hb₀]
                  intro heq
                  exact hbb₀ (Fin.ext (Nat.eq_of_mul_eq_mul_right hr_pos heq).symm)
                simp [hne]
              · intro h; exact (h (𝒳               b₀)).elim
            · push Not at hex
              have h0 : ∑ b : Fin M, (∑ a : Fin L, c a b * ((a : ℤ) * (n : ℤ) + (b : ℤ) * k) ^ t₀) *
                  (if i = (b : ℕ) * r then (1 : ℤ) else 0) = 0 := by
                apply 𝓘                 
                intro b _
                simp [hex b]
              rw [h0, abs_zero]
              positivity
          rw [𝓀                   , ← 𝓐           ]
          dsimp [Bpoly]
          exact_mod_cast hsum_le
        have hliouv_app := hliouv Ppoly (by rwa [hPpoly_eval]) Bpoly (by positivity) hPpoly_coeff
        rw [hPpoly_eval] at hliouv_app
        let LF : ℝ := (((M * r : ℕ) + 1 : ℝ) * Bpoly * H ^ (M * r)) ^ (D - 1)
        have hLF_ge : ((Ppoly.natDegree + 1 : ℝ) * Bpoly * H ^ Ppoly.natDegree) ^ (D - 1) ≤ LF := by
          dsimp [LF]
          gcongr
        have h1_le : (1 : ℝ) ≤ ‖A_val r t₀‖ * LF :=
          le_trans hliouv_app (mul_le_mul_of_nonneg_left hLF_ge (norm_nonneg _))
        have h1_le_3 : (1 : ℝ) ≤
            LF * Err +
            LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (MF / (4 : ℝ) ^ (r * T))) +
            LF * ((n : ℝ) ^ T * (T : ℝ) ^ T * (2 * MP)) := by
          have hmul := mul_le_mul_of_nonneg_right hA_upper (by positivity : 0 ≤ LF)
          linarith
        -- Now derive contradiction from the 3-term bound
        have hC_pos_nat : 0 < C := by dsimp [C]; omega
        have hC_le : (C : ℝ) ≤ 3 * (L : ℝ) * (M : ℝ) *
            (((n : ℝ) * ((L : ℝ) + (M : ℝ))) ^ T * (H₀ : ℝ) ^ (M * R)) := by
          have hMmax_pos : 1 ≤ Mmax := by
            dsimp [Mmax]
            exact 𝔐           (pow_pos (𝔐           hn_pos (by omega)) T) (pow_pos hH₀_ge _)
          have h1 : C ≤ 3 * (L * M) * Mmax := by
            dsimp [C]; nlinarith
          have h2 : (C : ℝ) ≤ (3 * (L * M) * Mmax : ℕ) := by exact_mod_cast h1
          convert h2 using 1
          dsimp [Mmax]; push_cast; ring
        have hlog_H0 : 𝒜        (H₀ : ℝ) ≤ (Klog : ℝ) := by
          have h1 : 𝒜        (H₀ : ℝ) ≤ (𝓊        (𝒜        (H₀ : ℝ)) : ℝ) := 𝓶           _
          have h2 : (𝓊        (𝒜        (H₀ : ℝ)) : ℝ) ≤ (Klog : ℝ) := by
            exact_mod_cast (by dsimp [Klog]; omega)
          linarith
        have hlog_H : 𝒜        H ≤ (Klog : ℝ) := by
          have h1 : 𝒜        H ≤ (𝓊        (𝒜        H) : ℝ) := 𝓶           _
          have h2 : (𝓊        (𝒜        H) : ℝ) ≤ (Klog : ℝ) := by
            exact_mod_cast (by dsimp [Klog]; omega)
          linarith
        exact gelfond_arith_contradiction hD_ge hA₁_pos hA₁_le_A₂ hA₂_ge hH₀_ge hH_ge
          hlog_H0 hlog_H hn100 hnlog10 hR_ge hR_ge_log hR_le_log rfl rfl rfl hr_ge hr_lt
          hLMT_le_n hnCpoly hC_pos_nat hC_le h1_le_3
  -- Step 4: Final contradiction via Vandermonde
  have hall0 : ∀ j < M, ∀ t < T, A_val j t = 0 := by
    have hM_eq : R + (M - R) = M := Nat.add_sub_of_le (by dsimp [M]; nlinarith)
    have h := hInd (M - R) (by omega)
    rwa [hM_eq] at h
  have hc0 := coeffs_zero_of_all_eval_zero hL_le_T hn_pos k hz0 hz_nru c hall0
  rcases hc_nonzero with ⟨a, b, hab⟩
  exact hab (hc0 a b)

/-! Section 8: Exponential rate conjunct 2 -/

lemma tendsto_log_normAbs_div {α : ℂ} (hα : IsIntegral ℤ α)
    (hnru : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) :
    Tendsto (fun n : ℕ => 𝒜        (normAbs α n) / (n : ℝ)) atTop (𝓝 (𝒜        (mahler α))) := by
  have hfactor_log : ∀ z ∈ conjugates α,
      Tendsto (fun n : ℕ => 𝒜        (‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n) / (n : ℝ)) atTop (𝓝 0) := by
    intro z hz
    by_cases hzn : ‖z‖ = 1
    · simp_rw [factor_eq_of_norm_eq_one hzn]
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hge := gelfond_lower_bound z (isIntegral_of_mem_conjugates hα hz) hzn
        (pow_ne_one_of_mem_conjugates hα hnru hz) (ε / 2) (half_pos hε)
      have hlog2 : ∀ᶠ n : ℕ in atTop, 𝒜        2 / (n : ℝ) < ε := by
        have h := tendsto_const_nhds (x := 𝒜        2) |>.div_atTop tendsto_natCast_atTop_atTop
        exact h.eventually (gt_mem_nhds hε)
      have hboth := hge.and (hlog2.and (eventually_ge_atTop 1))
      rw [𝓿                      ] at hboth
      rcases hboth with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rcases hN n hn with ⟨hlo, hhi, hn1⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hnorm_pos : 0 < ‖1 - z ^ n‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (pow_ne_one_of_mem_conjugates hα hnru hz n (by omega)).symm)
      have hlo_log : -(ε / 2) ≤ 𝒜        ‖1 - z ^ n‖ / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have := 𝒰               (𝔈            _) hlo
        rw [𝔇           ] at this
        linarith
      have hhi_log : 𝒜        ‖1 - z ^ n‖ / (n : ℝ) < ε := by
        have h1 : 𝒜        ‖1 - z ^ n‖ ≤ 𝒜        2 :=
          𝒰               hnorm_pos (factor_le_two_of_norm_eq_one hzn n)
        have h2 : 𝒜        ‖1 - z ^ n‖ / (n : ℝ) ≤ 𝒜        2 / (n : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_pos.le
        linarith
      rw [𝖆           , sub_zero, abs_lt]
      constructor <;> linarith
    · have htend1 : Tendsto (fun n : ℕ => ‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n) atTop (𝓝 1) := by
        rcases lt_or_gt_of_ne hzn with hlt | hgt
        · exact tendsto_factor_of_norm_lt_one hlt
        · exact tendsto_factor_of_norm_gt_one hgt
      have htend0 : Tendsto (fun n : ℕ => 𝒜        (‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n)) atTop (𝓝 0) := by
        simpa [𝖂           , 𝕍                ] using (𝖈                     one_ne_zero).tendsto.comp htend1
      exact htend0.div_atTop tendsto_natCast_atTop_atTop
  have hsum_tend : Tendsto (fun n : ℕ =>
      ((conjugates α).map (fun z => 𝒜        (‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n) / (n : ℝ))).sum)
      atTop (𝓝 0) := by
    have hgen : ∀ (s : Multiset ℂ) (f : ℂ → ℕ → ℝ),
        (∀ z ∈ s, Tendsto (f z) atTop (𝓝 0)) →
        Tendsto (fun n => (s.map (fun z => f z n)).sum) atTop (𝓝 0) := by
      intro s f hf
      induction s using 𝓏                     with
      | empty => simp
      | cons a s ih =>
        simp only [𝓌                , 𝔍                ]
        simpa using (hf a (𝓜                      a s)).add
          (ih (fun z hz => hf z (𝓁                        hz)))
    exact hgen (conjugates α) _ hfactor_log
  have hfinal : Tendsto (fun n : ℕ => 𝒜        (ratio α n) / (n : ℝ)) atTop (𝓝 0) := by
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ratio_eq_prod]
    have hlog_prod : ∀ (s : Multiset ℂ) (f : ℂ → ℝ),
        (∀ z ∈ s, 0 < f z) →
        𝒜        (s.map f).prod / (n : ℝ) = (s.map (fun z => 𝒜        (f z) / (n : ℝ))).sum := by
      intro s f hf
      induction s using 𝓏                     with
      | empty => simp
      | cons a s ih =>
        simp only [𝓌                , 𝓖                 , 𝔍                ]
        have ha : 0 < f a := hf a (𝓜                      a s)
        have hs : 0 < (s.map f).prod := by
          apply 𝓪                
          intro x hx
          rcases 𝓈.mp                hx with ⟨z, hz, rfl⟩
          exact hf z (𝓁                        hz)
        rw [𝒥            ha.ne' hs.ne', add_div, ih (fun z hz => hf z (𝓁                        hz))]
    exact (hlog_prod (conjugates α) (fun z => ‖1 - z ^ n‖ / (max 1 ‖z‖) ^ n) (fun z hz => by
      apply div_pos
      · exact norm_pos_iff.mpr (sub_ne_zero.mpr (pow_ne_one_of_mem_conjugates hα hnru hz n (by omega)).symm)
      · exact pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)) n)).symm
  have hadd : Tendsto (fun n : ℕ => 𝒜        (ratio α n) / (n : ℝ) + 𝒜        (mahler α))
      atTop (𝓝 (0 + 𝒜        (mahler α))) := hfinal.add tendsto_const_nhds
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold ratio
  have h1 : 0 < normAbs α n := normAbs_pos hα hnru n (by omega)
  have h2 : 0 < mahler α ^ n := pow_pos (mahler_pos α) n
  rw [𝔤            h1.ne' h2.ne', 𝒬           , sub_div]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]
  ring

end OMA.P_mo_252312

theorem OMA.solution : type_of% @OMA.S_mo_252312.main := by
  intro α hα hαn hnru
  refine ⟨OMA.P_mo_252312.one_lt_mahler_of_hyp hα hαn hnru,
    OMA.P_mo_252312.tendsto_log_normAbs_div hα hnru, ?_⟩
  exact OMA.P_mo_252312.oscillation_conjuncts hα hαn hnru

