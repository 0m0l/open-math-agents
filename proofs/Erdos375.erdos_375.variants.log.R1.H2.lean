import OMAReductions.R_Erdos375_erdos_375_variants_log_R1
import Mathlib
open Complex renaming norm_real → 𝒿,exp → 𝓹,re_le_norm → 𝕕,ofReal_exp → 𝕖,norm_le_of_forall_mem_frontier_norm_le → 𝕗,norm_exp → 𝕘,mul_re → 𝕙,differentiableOn_dslope → 𝕚
open Finset renaming range → 𝒥,mem_range → 𝒪,mem_filter → 𝒱,mem_product → 𝒳,mem_erase → 𝒴,sum_congr → 𝒻,filter_subset → 𝒽,sum_le_card_nsmul → 𝓉,sum_le_sum → 𝓍,card_range → 𝓎,sum_le_sum_of_subset → 𝓏,mul_sum → 𝓐,mem_image → 𝓓,card_le_card → 𝓗,sum_eq_zero → 𝓛,sum_eq_single → 𝓨,card_le_card_of_injOn → 𝓪,Ioo → 𝓴,card_biUnion_le → 𝓶,add_sum_erase → 𝓻,prod_le_prod → 𝓼,sum_filter_add_sum_filter_not → 𝓽,mem_biUnion → 𝔂,prod_const → 𝔅,sup_le → 𝔑,mem_image_of_mem → 𝔘,sum_sub_distrib → 𝔛,sup_singleton → 𝔟,induction_on → 𝔢,card_product → 𝔣,mem_offDiag → 𝔤,sum_insert → 𝔪,mem_coe → 𝔱,mem_Ioo → 𝔲,Icc → 𝔾,sum_sq_le_sum_mul_sum_of_sq_le_mul → 𝕞,sum_nonneg → 𝕟,sum_mul → 𝕠,prod_nonneg → 𝕡,prod_eq_zero → 𝕢,prod_eq_one → 𝕣,offDiag_card → 𝕤,not_nonempty_iff_eq_empty → 𝕥,min'_mem → 𝕦,min'_le → 𝕧,mem_insert_self → 𝕨,mem_insert_of_mem → 𝕩,mem_Icc → 𝕪,max'_mem → 𝕫,le_sup → 𝕬,le_max' → 𝕭,insert_eq_of_mem → 𝕮,exists_mem_eq_sup → 𝕯,erase_subset → 𝕰,card_image_of_injective → 𝕱,card_image_of_injOn → 𝕲,card_erase_le → 𝕳,card_empty → 𝕴
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝓩,antidiagonal → 𝔥
open Fintype renaming card → 𝒵,card_prod → 𝓠,card_fin → 𝓦,sum_prod_type → 𝕓,prod_sum_type → 𝕔
open Int renaming natAbs_of_nonneg → 𝓀,mul_le_mul_of_nonneg_left → 𝓁,natAbs_pos → 𝓆,natCast_nonneg → 𝓇,cast_natCast → 𝓋,mul_nonneg → 𝓥,cast_zero → 𝓳,one_le_abs → 𝔀,natAbs_natCast → 𝔉,natAbs_mul → 𝔖,toNat_of_nonneg → 𝔬,ediv_mul_cancel → 𝔭,norm_eq_abs → 𝔵,natCast_dvd → 𝔶,ofNat_le → 𝕁,cast_abs → 𝕂,card_Ioo → 𝕃
open Multiset renaming mem_toFinset → 𝒷,prod_ne_zero → 𝓢,toFinset_card_le → 𝓮,sum_cons → 𝓯,map_cons → 𝓰,induction_on → 𝓵,mem_cons_of_mem → 𝔐,toFinset_cons → 𝔓,mem_cons_self → 𝔔,prod_cons → 𝔞,prod_zero → 𝕍,prod_eq_zero_iff → 𝕎,mem_map → 𝕏
open Nat renaming cast_nonneg → 𝒯,mul_le_mul → 𝓊,add_sub_of_le → 𝓑,add_pos_right → 𝓒,mul_pos → 𝓔,le_add_right → 𝓘,mul_le_mul_left → 𝓚,le_add_left → 𝓬,le_mul_of_pos_left → 𝓺,ceil → 𝓾,add_le_add → 𝓿,mul_le_mul_right → 𝔁,le_of_dvd → 𝔃,factorial → 𝔄,pos_of_ne_zero → 𝔈,cast_le → 𝔎,eq_div_of_mul_eq_left → 𝔚,cast_sub → 𝔡,le_ceil → 𝔦,lt_floor_add_one → 𝔨,add_le_add_right → 𝔩,ceil_lt_add_one → 𝔫,lt_succ_of_le → 𝔰,floor_le → 𝕀,floor → 𝕄
open Polynomial renaming X → 𝒦,natDegree → 𝓌,induction_on' → 𝓭,card_roots' → 𝓱,natDegree_prod_le → 𝔇,sum_comp → 𝔗,natDegree_eq_zero_of_isUnit → 𝕆,map_zero → 𝕊
open Rat renaming num_div_den → 𝓂,num_pos → 𝓲,cast_one → 𝔊
open Real renaming log → 𝒜,exp → 𝒞,rpow_le_rpow_of_exponent_le → 𝒢,exp_pos → 𝒩,exp_le_exp → 𝒬,exp_add → 𝒰,exp_nat_mul → 𝒲,rpow_add → 𝒶,add_one_le_exp → 𝒸,rpow_one → 𝒹,exp_log → 𝒾,one_le_rpow → 𝓃,norm_eq_abs → 𝓅,log_pos → 𝓈,exp_neg → 𝓖,exp_le_one_iff → 𝓙,log_lt_log → 𝓜,log_exp → 𝓣,exp_one_lt_three → 𝓧,one_le_exp → 𝓫,log_one → 𝓷,log_inv → 𝓸,pow_div_factorial_le_exp → 𝔍,log_le_log → 𝔏,log_le_sub_one_of_pos → 𝔒,log_zpow → 𝔙,log_pow → 𝔜,exp_one_gt_two → 𝔧,rpow_neg_one → 𝔮,exp_lt_exp → 𝔴,rpow_two → 𝔷,exp_zero → 𝔸,log_neg → 𝔹,log_two_gt_d9 → 𝕶,log_mul → 𝕷,log_div → 𝕸
open Set renaming InjOn → 𝔳


/-! Lower bound for linear forms in two rational logarithms (Ramachandra-Shorey-Tijdeman 1975, Section 3).
Handles bounded S and small m by Liouville height bounds, and large m via Siegel's lemma, a bivariate
zero lemma using polynomial resultants, and analytic extrapolation via Lagrange interpolation. -/

namespace OMA.Erdos375LogR1H2

section AnalyticAux

open Complex Finset Metric

lemma peel_one (F : ℂ → ℂ) (hF : Differentiable ℂ F) (a : ℂ) (ha : F a = 0) :
    Differentiable ℂ (dslope F a) ∧ ∀ z, F z = (z - a) * dslope F a z := by
  refine ⟨?_, fun z => ?_⟩
  · exact differentiableOn_univ.mp
      ((𝕚                               (s := Set.univ) (f := F) (c := a) Filter.univ_mem).2
        hF.differentiableOn)
  · have h := sub_smul_dslope F a z
    simp only [smul_eq_mul, ha, sub_zero] at h
    exact h.symm

lemma peel_finset (S : Finset ℂ) : ∀ (G : ℂ → ℂ), Differentiable ℂ G →
    (∀ a ∈ S, G a = 0) →
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z : ℂ, G z = (∏ a ∈ S, (z - a)) * H z := by
  classical
  induction S using 𝔢                   with
  | empty => intro G hG _; exact ⟨G, hG, fun _ => by simp⟩
  | insert a S haS ih =>
    intro G hG hvan
    obtain ⟨hD, hfac⟩ := peel_one G hG a (hvan a (mem_insert_self a S))
    have hvanD : ∀ b ∈ S, dslope G a b = 0 := by
      intro b hb
      have hne : b - a ≠ 0 := sub_ne_zero.mpr (fun h => haS (h ▸ hb))
      have h0 : (b - a) * dslope G a b = 0 := by
        rw [← hfac b]; exact hvan b (mem_insert_of_mem hb)
      exact (mul_eq_zero.mp h0).resolve_left hne
    obtain ⟨H, hH, hfacH⟩ := ih (dslope G a) hD hvanD
    refine ⟨H, hH, fun z => ?_⟩
    rw [hfac z, hfacH z, prod_insert haS]
    ring

noncomputable def lagrangeInterp (Z : Finset ℤ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ a ∈ Z, F (a : ℂ) * ∏ b ∈ Z.erase a, (w - (b : ℂ)) / ((a : ℂ) - (b : ℂ))

lemma differentiable_lagrangeInterp (Z : Finset ℤ) (F : ℂ → ℂ) :
    Differentiable ℂ (lagrangeInterp Z F) := by
  unfold lagrangeInterp
  refine Differentiable.fun_sum fun a _ => Differentiable.const_mul ?_ _
  exact Differentiable.fun_finsetProd
    (fun b _ => (differentiable_id.sub_const (b : ℂ)).div_const ((a : ℂ) - (b : ℂ)))

lemma lagrangeInterp_apply_mem (Z : Finset ℤ) (F : ℂ → ℂ) {a : ℤ} (ha : a ∈ Z) :
    lagrangeInterp Z F (a : ℂ) = F (a : ℂ) := by
  unfold lagrangeInterp
  rw [𝓨                    a]
  · have hprod : ∏ b ∈ Z.erase a, ((a : ℂ) - (b : ℂ)) / ((a : ℂ) - (b : ℂ)) = 1 := by
      refine 𝕣                  fun b hb => ?_
      have hba : b ≠ a := (𝒴.mp                hb).1
      exact div_self (sub_ne_zero.mpr (fun h => hba (by exact_mod_cast h.symm)))
    rw [hprod, mul_one]
  · intro c hc hca
    have ha' : a ∈ Z.erase c := 𝒴.mpr                ⟨hca.symm, ha⟩
    have hprod : ∏ b ∈ Z.erase c, ((a : ℂ) - (b : ℂ)) / ((c : ℂ) - (b : ℂ)) = 0 :=
      𝕢                   ha' (by simp)
    rw [hprod, mul_zero]
  · intro hna; exact absurd ha hna

lemma norm_lagrangeInterp_le (Z : Finset ℤ) (F : ℂ → ℂ) {ρ W ε : ℝ}
    (hW : 1 ≤ W) (hρW : ρ ≤ W) (hε : 0 ≤ ε)
    (hZ : ∀ a ∈ Z, ‖(a : ℂ)‖ ≤ ρ) (hF : ∀ a ∈ Z, ‖F (a : ℂ)‖ ≤ ε)
    {w : ℂ} (hw : ‖w‖ ≤ W) :
    ‖lagrangeInterp Z F w‖ ≤ (Z.card : ℝ) * ε * (2 * W) ^ Z.card := by
  unfold lagrangeInterp
  refine (norm_sum_le _ _).trans ?_
  refine (𝓉                        _ _ (ε * (2 * W) ^ Z.card) fun a ha => ?_).trans_eq (by
    rw [nsmul_eq_mul]; ring)
  rw [norm_mul, norm_prod]
  have h1 : ‖F (a : ℂ)‖ ≤ ε := hF a ha
  have h2 : ∏ b ∈ Z.erase a, ‖(w - (b : ℂ)) / ((a : ℂ) - (b : ℂ))‖ ≤ (2 * W) ^ Z.card := by
    have hsub : ∏ b ∈ Z.erase a, ‖(w - (b : ℂ)) / ((a : ℂ) - (b : ℂ))‖ ≤
        (2 * W) ^ (Z.erase a).card := by
      rw [← 𝔅                ]
      refine 𝓼                   (fun _ _ => norm_nonneg _) fun b hb => ?_
      have hba : b ≠ a := (𝒴.mp                hb).1
      have hden : (1 : ℝ) ≤ ‖(a : ℂ) - (b : ℂ)‖ := by
        rw [show (a : ℂ) - (b : ℂ) = (((a - b : ℤ) : ℝ) : ℂ) by push_cast; ring,
          𝒿                , 𝓅               , ← 𝕂           ]
        exact_mod_cast 𝔀              (sub_ne_zero.mpr hba.symm)
      have hnum : ‖w - (b : ℂ)‖ ≤ 2 * W := by
        have hb' : ‖(b : ℂ)‖ ≤ ρ := hZ b (𝒴.mp                hb).2
        exact (norm_sub_le _ _).trans (by linarith)
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) hden).trans hnum
    exact hsub.trans (pow_le_pow_right₀ (by linarith) (𝕳                   ))
  exact mul_le_mul h1 h2 (𝕡                  fun _ _ => norm_nonneg _) hε

lemma extrapolate_with_approx_zeros (Z : Finset ℤ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {ρ W M ε : ℝ} (hρ : 0 ≤ ρ) (hW : ρ < W) (hW1 : 1 ≤ W) (hε : 0 ≤ ε)
    (hZ : ∀ a ∈ Z, ‖(a : ℂ)‖ ≤ ρ) (hFε : ∀ a ∈ Z, ‖F (a : ℂ)‖ ≤ ε)
    (hFM : ∀ z : ℂ, ‖z‖ = W → ‖F z‖ ≤ M)
    {w₁ : ℂ} (hw₁ : ‖w₁‖ ≤ ρ) :
    ‖F w₁‖ ≤ ((2 * ρ) / (W - ρ)) ^ Z.card * (M + (Z.card : ℝ) * ε * (2 * W) ^ Z.card) +
      (Z.card : ℝ) * ε * (2 * W) ^ Z.card := by
  classical
  set L := lagrangeInterp Z F
  set G : ℂ → ℂ := fun z => F z - L z
  have hGd : Differentiable ℂ G := hF.sub (differentiable_lagrangeInterp Z F)
  set S : Finset ℂ := Z.image (fun a : ℤ => (a : ℂ)) with hSdef
  have hScard : S.card = Z.card := 𝕱                              Z Int.cast_injective
  have hGvan : ∀ z ∈ S, G z = 0 := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := 𝓓.mp                hz
    simp only [G, L, lagrangeInterp_apply_mem Z F ha, sub_self]
  obtain ⟨H, hHd, hfac⟩ := peel_finset S G hGd hGvan
  set E : ℝ := (Z.card : ℝ) * ε * (2 * W) ^ Z.card
  have hE0 : 0 ≤ E := by positivity
  have hW0 : 0 < W := by linarith
  have hWρ : 0 < W - ρ := by linarith
  have hSa : ∀ z ∈ S, ‖z‖ ≤ ρ := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := 𝓓.mp                hz
    exact hZ a ha
  have hHsphere : ∀ z : ℂ, ‖z‖ = W → ‖H z‖ ≤ (M + E) / (W - ρ) ^ Z.card := by
    intro z hz
    have hP : (W - ρ) ^ Z.card ≤ ‖∏ a ∈ S, (z - a)‖ := by
      rw [norm_prod, ← hScard, ← 𝔅                ]
      refine 𝓼                   (fun _ _ => hWρ.le) fun a ha => ?_
      have h1 := norm_sub_norm_le z a
      linarith [hSa a ha]
    have hGz : ‖G z‖ ≤ M + E := by
      have hLz : ‖L z‖ ≤ E :=
        norm_lagrangeInterp_le Z F hW1 hW.le hε hZ hFε (by rw [hz])
      exact (norm_sub_le _ _).trans (add_le_add (hFM z hz) hLz)
    rw [le_div_iff₀ (pow_pos hWρ Z.card)]
    calc ‖H z‖ * (W - ρ) ^ Z.card
        ≤ ‖H z‖ * ‖∏ a ∈ S, (z - a)‖ := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖G z‖ := by rw [hfac z, norm_mul, mul_comm]
      _ ≤ M + E := hGz
  have hHw₁ : ‖H w₁‖ ≤ (M + E) / (W - ρ) ^ Z.card := by
    refine 𝕗                                              isBounded_ball hHd.diffContOnCl
      (fun y hy => hHsphere y (by
        rw [frontier_ball (0 : ℂ) hW0.ne'] at hy
        simpa [mem_sphere_iff_norm] using hy))
      (by rw [closure_ball (0 : ℂ) hW0.ne', mem_closedBall_iff_norm]; simpa using hw₁.trans hW.le)
  have hPw₁ : ‖∏ a ∈ S, (w₁ - a)‖ ≤ (2 * ρ) ^ Z.card := by
    rw [norm_prod, ← hScard, ← 𝔅                ]
    refine 𝓼                   (fun _ _ => norm_nonneg _) fun a ha => ?_
    exact (norm_sub_le _ _).trans (by linarith [hSa a ha])
  have hGw₁ : ‖G w₁‖ ≤ ((2 * ρ) / (W - ρ)) ^ Z.card * (M + E) := by
    calc ‖G w₁‖ = ‖∏ a ∈ S, (w₁ - a)‖ * ‖H w₁‖ := by rw [hfac w₁, norm_mul]
      _ ≤ (2 * ρ) ^ Z.card * ((M + E) / (W - ρ) ^ Z.card) :=
          mul_le_mul hPw₁ hHw₁ (norm_nonneg _) (pow_nonneg (by linarith) _)
      _ = ((2 * ρ) / (W - ρ)) ^ Z.card * (M + E) := by rw [div_pow]; ring
  have hLw₁ : ‖L w₁‖ ≤ E := norm_lagrangeInterp_le Z F hW1 hW.le hε hZ hFε (hw₁.trans hW.le)
  calc ‖F w₁‖ = ‖G w₁ + L w₁‖ := by simp only [G, sub_add_cancel]
    _ ≤ ‖G w₁‖ + ‖L w₁‖ := norm_add_le _ _
    _ ≤ ((2 * ρ) / (W - ρ)) ^ Z.card * (M + E) + E := add_le_add hGw₁ hLw₁

end AnalyticAux

section RealArith

lemma abs_exp_sub_exp_le (x y : ℝ) :
    |𝒞        x - 𝒞        y| ≤ |x - y| * 𝒞        (max x y) := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm (𝒞        x) _, abs_sub_comm x y, max_comm x y]
    exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr (𝒬.mpr               hxy)),
    abs_of_nonpos (sub_nonpos.mpr hxy), max_eq_right hxy]
  have h1 : -(y - x) + 1 ≤ 𝒞        (-(y - x)) := 𝒸                   (-(y - x))
  have h2 : 1 - 𝒞        (-(y - x)) ≤ y - x := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (𝒩            y).le
  rw [mul_sub, mul_one, ← 𝒰           , show y + -(y - x) = x by ring] at h3
  linarith

lemma rat_num_natAbs_eq {r : ℚ} (hr : 0 < r) : (r.num.natAbs : ℤ) = r.num :=
  𝓀                    (𝓲.mpr           hr).le

lemma rat_num_natAbs_cast_rat {r : ℚ} (hr : 0 < r) : (r.num.natAbs : ℚ) = r.num := by
  rw [← 𝓋               , rat_num_natAbs_eq hr]

lemma rat_num_natAbs_cast_real {r : ℚ} (hr : 0 < r) : (r.num.natAbs : ℝ) = r.num := by
  rw [← 𝓋               , rat_num_natAbs_eq hr]

lemma rat_inv_height {u : ℚ} (hu : 0 < u) :
    (u⁻¹).num.natAbs + (u⁻¹).den = u.num.natAbs + u.den := by
  have huinv : 0 < u⁻¹ := inv_pos.mpr hu
  have hnum1 : (u.num.natAbs : ℚ) = u.num := rat_num_natAbs_cast_rat hu
  have hnum2 : ((u⁻¹).num.natAbs : ℚ) = (u⁻¹).num := rat_num_natAbs_cast_rat huinv
  have hmul : (u⁻¹ : ℚ) * u = 1 := inv_mul_cancel₀ hu.ne'
  have heq : (((u⁻¹).num.natAbs : ℚ) / (u⁻¹).den) * ((u.num.natAbs : ℚ) / u.den) = 1 := by
    rw [hnum2, hnum1, 𝓂              , 𝓂              , hmul]
  have hd1 : ((u⁻¹).den : ℚ) ≠ 0 := by exact_mod_cast (u⁻¹).den_nz
  have hd2 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
  have hq : ((u⁻¹).num.natAbs : ℚ) * u.num.natAbs = (u⁻¹).den * u.den := by
    calc ((u⁻¹).num.natAbs : ℚ) * u.num.natAbs
        = (((u⁻¹).num.natAbs : ℚ) / (u⁻¹).den * ((u.num.natAbs : ℚ) / u.den)) * ((u⁻¹).den * u.den) := by
          field_simp [hd1, hd2]
      _ = 1 * ((u⁻¹).den * u.den) := by rw [heq]
      _ = (u⁻¹).den * u.den := one_mul _
  have hn : (u⁻¹).num.natAbs * u.num.natAbs = (u⁻¹).den * u.den := by exact_mod_cast hq
  have hdvd1 : u.num.natAbs ∣ (u⁻¹).den :=
    u.reduced.dvd_of_dvd_mul_right ⟨(u⁻¹).num.natAbs, by nlinarith⟩
  have hdvd2 : (u⁻¹).den ∣ u.num.natAbs :=
    (u⁻¹).reduced.symm.dvd_of_dvd_mul_right ⟨u.den, by nlinarith⟩
  have hden_eq : (u⁻¹).den = u.num.natAbs := Nat.dvd_antisymm hdvd2 hdvd1
  have hpos : 0 < u.num.natAbs := 𝓆.mpr              (𝓲.mpr           hu).ne'
  have hnum_eq : (u⁻¹).num.natAbs = u.den := by
    rw [hden_eq] at hn
    exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
  omega

lemma rat_div_height_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ((p : ℚ) / (q : ℚ)).num.natAbs ≤ p ∧ ((p : ℚ) / (q : ℚ)).den ≤ q := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hr : 0 < r := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have hnum : (r.num.natAbs : ℚ) = r.num := rat_num_natAbs_cast_rat hr
  have heq : (r.num.natAbs : ℚ) / r.den = (p : ℚ) / q := by
    rw [hnum, 𝓂              ]
  have hd1 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hd2 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hq' : (r.num.natAbs : ℚ) * q = p * r.den := by
    calc (r.num.natAbs : ℚ) * q
        = ((r.num.natAbs : ℚ) / r.den) * r.den * q := by field_simp [hd1]
      _ = ((p : ℚ) / q) * r.den * q := by rw [heq]
      _ = p * r.den := by field_simp [hd2]
  have hn : r.num.natAbs * q = p * r.den := by exact_mod_cast hq'
  have hd1' : r.num.natAbs ∣ p := r.reduced.dvd_of_dvd_mul_right ⟨q, by nlinarith⟩
  have hd2' : r.den ∣ q := r.reduced.symm.dvd_of_dvd_mul_right ⟨p, by nlinarith⟩
  exact ⟨𝔃             hp hd1', 𝔃             hq hd2'⟩

lemma abs_log_rat_ge_of_ne_one {r : ℚ} (hr : 0 < r) (hr1 : r ≠ 1) :
    1 / ((r.num.natAbs + r.den : ℕ) : ℝ) ≤ |𝒜        (r : ℝ)| := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1R : (r : ℝ) ≠ 1 := by exact_mod_cast hr1
  have hnum : (r.num : ℝ) = (r.num.natAbs : ℝ) := (rat_num_natAbs_cast_real hr).symm
  have ha0 : (0 : ℝ) < r.num.natAbs := by
    exact_mod_cast 𝓆.mpr              (𝓲.mpr           hr).ne'
  have hb0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hcast : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
    rw [Rat.cast_def, hnum]
  rcases lt_or_gt_of_ne hr1R with hlt | hgt
  · have hlog : 𝒜        (r : ℝ) ≤ (r : ℝ) - 1 := 𝔒                          hrR
    have hlt' : r.num.natAbs < r.den := by
      have : (r.num.natAbs : ℝ) / r.den < 1 := hcast ▸ hlt
      rw [div_lt_one hb0] at this
      exact_mod_cast this
    have hdiff : (1 : ℝ) ≤ (r.den : ℝ) - r.num.natAbs := by
      have : (1 : ℕ) ≤ r.den - r.num.natAbs := by omega
      have h' : (1 : ℝ) ≤ ((r.den - r.num.natAbs : ℕ) : ℝ) := by exact_mod_cast this
      rwa [𝔡            hlt'.le] at h'
    have h1 : 1 / ((r.num.natAbs + r.den : ℕ) : ℝ) ≤ 1 / (r.den : ℝ) := by
      apply one_div_le_one_div_of_le hb0
      exact_mod_cast 𝓬               r.den r.num.natAbs
    have h2 : 1 / (r.den : ℝ) ≤ 1 - (r : ℝ) := by
      rw [hcast, one_sub_div hb0.ne']
      exact div_le_div_of_nonneg_right hdiff hb0.le
    have h3 : 1 - (r : ℝ) ≤ -𝒜        (r : ℝ) := by linarith
    exact (h1.trans (h2.trans h3)).trans (neg_le_abs _)
  · have hlog : 𝒜        ((r : ℝ)⁻¹) ≤ (r : ℝ)⁻¹ - 1 := 𝔒                          (inv_pos.mpr hrR)
    rw [𝓸           ] at hlog
    have hgt' : r.den < r.num.natAbs := by
      have : 1 < (r.num.natAbs : ℝ) / r.den := hcast ▸ hgt
      rw [one_lt_div hb0] at this
      exact_mod_cast this
    have hdiff : (1 : ℝ) ≤ (r.num.natAbs : ℝ) - r.den := by
      have : (1 : ℕ) ≤ r.num.natAbs - r.den := by omega
      have h' : (1 : ℝ) ≤ ((r.num.natAbs - r.den : ℕ) : ℝ) := by exact_mod_cast this
      rwa [𝔡            hgt'.le] at h'
    have h1 : 1 / ((r.num.natAbs + r.den : ℕ) : ℝ) ≤ 1 / (r.num.natAbs : ℝ) := by
      apply one_div_le_one_div_of_le ha0
      exact_mod_cast 𝓘                r.num.natAbs r.den
    have h2 : 1 / (r.num.natAbs : ℝ) ≤ 1 - (r : ℝ)⁻¹ := by
      rw [hcast, inv_div, one_sub_div ha0.ne']
      exact div_le_div_of_nonneg_right hdiff ha0.le
    have h3 : 1 - (r : ℝ)⁻¹ ≤ 𝒜        (r : ℝ) := by linarith
    exact (h1.trans (h2.trans h3)).trans (le_abs_self _)

lemma exists_prime_padicValRat_ne_zero {u : ℚ} (hu : 1 < u) :
    ∃ p : ℕ, p.Prime ∧ padicValRat p u ≠ 0 ∧
      ((padicValRat p u).natAbs : ℝ) ≤ 𝒜        ((u.num.natAbs + u.den : ℕ) : ℝ) / 𝒜        2 := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hlt : u.den < u.num.natAbs := by
    have h1 : (1 : ℚ) < u.num / u.den := by rwa [𝓂              ]
    have hd : (0 : ℚ) < u.den := by exact_mod_cast u.pos
    rw [one_lt_div hd] at h1
    have h2 : (u.num.natAbs : ℤ) = u.num := rat_num_natAbs_eq hu0
    have h3 : (u.den : ℤ) < (u.num.natAbs : ℤ) := by rw [h2]; exact_mod_cast h1
    exact_mod_cast h3
  have hge2 : u.num.natAbs ≠ 1 := by have := u.pos; omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hge2
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ u.den := by
    intro h
    exact hp.not_dvd_one (u.reduced ▸ Nat.dvd_gcd hpdvd h)
  have hu_eq : u = (u.num.natAbs : ℚ) / (u.den : ℚ) := by
    have h2 : (u.num.natAbs : ℚ) = u.num := rat_num_natAbs_cast_rat hu0
    rw [h2, 𝓂              ]
  have ha0 : (u.num.natAbs : ℚ) ≠ 0 := by exact_mod_cast (by omega : u.num.natAbs ≠ 0)
  have hb0 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
  have hv : padicValRat p u = (padicValNat p u.num.natAbs : ℤ) := by
    calc padicValRat p u
        = padicValRat p ((u.num.natAbs : ℚ) / (u.den : ℚ)) := by conv_lhs => rw [hu_eq]
      _ = padicValRat p (u.num.natAbs : ℚ) - padicValRat p (u.den : ℚ) := padicValRat.div ha0 hb0
      _ = (padicValNat p u.num.natAbs : ℤ) - (padicValNat p u.den : ℤ) := by
          rw [padicValRat.of_nat, padicValRat.of_nat]
      _ = (padicValNat p u.num.natAbs : ℤ) := by
          rw [padicValNat.eq_zero_of_not_dvd hndvd, Nat.cast_zero, sub_zero]
  have hv0 : padicValNat p u.num.natAbs ≠ 0 := by
    have := one_le_padicValNat_of_dvd (by omega : u.num.natAbs ≠ 0) hpdvd
    omega
  refine ⟨p, hp, by rw [hv]; exact_mod_cast hv0, ?_⟩
  rw [hv, 𝔉                 ]
  have hord : p ^ padicValNat p u.num.natAbs ≤ u.num.natAbs :=
    𝔃             (by omega) (pow_padicValNat_dvd)
  have h2pow : (2 : ℝ) ^ padicValNat p u.num.natAbs ≤ ((u.num.natAbs + u.den : ℕ) : ℝ) := by
    have hpow : 2 ^ padicValNat p u.num.natAbs ≤ p ^ padicValNat p u.num.natAbs :=
      Nat.pow_le_pow_left hp.two_le _
    exact_mod_cast hpow.trans (hord.trans (𝓘                _ _))
  have hl2 : 0 < 𝒜        2 := 𝓈            (by norm_num)
  have hlog := 𝔏               (by positivity) h2pow
  rw [𝔜           ] at hlog
  rwa [le_div_iff₀ hl2]

end RealArith

section ZeroLemma

open Polynomial Finset

section DegInner

noncomputable def degInner (f : (ℚ[X])[X]) : ℕ :=
  f.support.sup fun i => (f.coeff i).natDegree

lemma coeff_natDegree_le_degInner (f : (ℚ[X])[X]) (i : ℕ) :
    (f.coeff i).natDegree ≤ degInner f := by
  by_cases hi : i ∈ f.support
  · exact 𝕬             (f := fun j => (f.coeff j).natDegree) hi
  · rw [mem_support_iff, not_not] at hi
    simp [hi]

lemma degInner_zero : degInner (0 : (ℚ[X])[X]) = 0 := by
  simp [degInner]

lemma degInner_C (c : ℚ[X]) : degInner (C c) = c.natDegree := by
  by_cases hc : c = 0
  · subst hc; simp [degInner]
  · rw [degInner, support_C hc, 𝔟                   , coeff_C_zero]

lemma degInner_CC (q : ℚ) : degInner (C (C q) : (ℚ[X])[X]) = 0 := by
  rw [degInner_C, natDegree_C]

lemma degInner_X : degInner (X : (ℚ[X])[X]) = 0 := by
  rw [degInner, support_X, 𝔟                   , coeff_X_one, natDegree_one]

lemma degInner_add_le (f g : (ℚ[X])[X]) : degInner (f + g) ≤ max (degInner f) (degInner g) := by
  refine 𝔑             fun i _ => ?_
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le_max (coeff_natDegree_le_degInner f i)
    (coeff_natDegree_le_degInner g i))

lemma degInner_mul_le (f g : (ℚ[X])[X]) : degInner (f * g) ≤ degInner f + degInner g := by
  refine 𝔑             fun i _ => ?_
  rw [coeff_mul]
  refine (natDegree_sum_le _ _).trans (𝔑             fun ij _ => ?_)
  exact natDegree_mul_le.trans
    (𝓿              (coeff_natDegree_le_degInner f ij.1) (coeff_natDegree_le_degInner g ij.2))

lemma degInner_pow_le (f : (ℚ[X])[X]) (n : ℕ) : degInner (f ^ n) ≤ n * degInner f := by
  induction n with
  | zero => rw [pow_zero, ← C_1, degInner_C, natDegree_one, zero_mul]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (degInner_mul_le _ _).trans (𝔩                    ih _)

lemma degInner_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → (ℚ[X])[X]) (B : ℕ)
    (hB : ∀ i ∈ s, degInner (f i) ≤ B) : degInner (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using 𝔢                   with
  | empty => simp [degInner_zero]
  | insert a s ha ih =>
    rw [𝔪                 ha]
    exact (degInner_add_le _ _).trans (max_le (hB a (𝕨                      a s))
      (ih fun i hi => hB i (𝕩                        hi)))

lemma exists_max_degInner_index {f : (ℚ[X])[X]} (hf : f ≠ 0) :
    ∃ i₀ ∈ f.support, (f.coeff i₀).natDegree = degInner f ∧
      ∀ i, i₀ < i → f.coeff i = 0 ∨ (f.coeff i).natDegree < degInner f := by
  classical
  let S := f.support.filter fun i => (f.coeff i).natDegree = degInner f
  have hne : f.support.Nonempty := nonempty_support_iff.mpr hf
  obtain ⟨i₁, hi₁, hmax₁⟩ := 𝕯                        f.support hne fun i => (f.coeff i).natDegree
  have hSne : S.Nonempty := ⟨i₁, 𝒱.mpr                 ⟨hi₁, hmax₁.symm⟩⟩
  let i₀ := S.max' hSne
  have hi₀S : i₀ ∈ S := 𝕫               S hSne
  have hi₀ := 𝒱.mp                 hi₀S
  refine ⟨i₀, hi₀.1, hi₀.2, fun i hlt => ?_⟩
  by_cases his : i ∈ f.support
  · right
    have hle : (f.coeff i).natDegree ≤ degInner f := coeff_natDegree_le_degInner f i
    have hne_deg : (f.coeff i).natDegree ≠ degInner f := by
      intro heq
      have hiS : i ∈ S := 𝒱.mpr                 ⟨his, heq⟩
      have := 𝕭              S i hiS
      omega
    omega
  · left
    exact notMem_support_iff.mp his

lemma degInner_mul_eq {f g : (ℚ[X])[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    degInner (f * g) = degInner f + degInner g := by
  by_cases hsum : degInner f + degInner g = 0
  · have := degInner_mul_le f g
    omega
  have hpos : 0 < degInner f + degInner g := 𝔈                  hsum
  obtain ⟨i₀, hi₀, hdi₀, hltf⟩ := exists_max_degInner_index hf
  obtain ⟨j₀, hj₀, hdj₀, hltg⟩ := exists_max_degInner_index hg
  have hfi₀ : f.coeff i₀ ≠ 0 := mem_support_iff.mp hi₀
  have hgj₀ : g.coeff j₀ ≠ 0 := mem_support_iff.mp hj₀
  have hmain : (f.coeff i₀ * g.coeff j₀).natDegree = degInner f + degInner g := by
    rw [natDegree_mul hfi₀ hgj₀, hdi₀, hdj₀]
  set A := 𝔥                                   (i₀ + j₀)
  have hij_mem : (i₀, j₀) ∈ A := 𝓩.mpr                                       rfl
  have hrest : (∑ xy ∈ A.erase (i₀, j₀), f.coeff xy.1 * g.coeff xy.2).natDegree <
      degInner f + degInner g := by
    have hlt : ∀ xy ∈ A.erase (i₀, j₀), (f.coeff xy.1 * g.coeff xy.2).natDegree <
        degInner f + degInner g := by
      intro xy hxy
      have hne : xy ≠ (i₀, j₀) := (𝒴.mp                hxy).1
      have hcases : i₀ < xy.1 ∨ j₀ < xy.2 := by
        have hsum_xy : xy.1 + xy.2 = i₀ + j₀ :=
          𝓩.mp                                       (𝒴.mp                hxy).2
        by_contra hcon
        push Not at hcon
        have : xy.1 = i₀ ∧ xy.2 = j₀ := by omega
        exact hne (Prod.ext this.1 this.2)
      rcases hcases with h1 | h2
      · rcases hltf xy.1 h1 with hz | hdeg
        · simp [hz, hpos]
        · by_cases hfb : f.coeff xy.1 = 0
          · simp [hfb, hpos]
          · by_cases hgb : g.coeff xy.2 = 0
            · simp [hgb, hpos]
            · rw [natDegree_mul hfb hgb]
              exact Nat.add_lt_add_of_lt_of_le hdeg (coeff_natDegree_le_degInner g xy.2)
      · rcases hltg xy.2 h2 with hz | hdeg
        · simp [hz, hpos]
        · by_cases hfb : f.coeff xy.1 = 0
          · simp [hfb, hpos]
          · by_cases hgb : g.coeff xy.2 = 0
            · simp [hgb, hpos]
            · rw [natDegree_mul hfb hgb]
              exact Nat.add_lt_add_of_le_of_lt (coeff_natDegree_le_degInner f xy.1) hdeg
    have h_all : ∀ xy ∈ A.erase (i₀, j₀),
        (f.coeff xy.1 * g.coeff xy.2).natDegree ≤ degInner f + degInner g - 1 :=
      fun xy hxy => Nat.le_sub_one_of_lt (hlt xy hxy)
    exact (natDegree_sum_le_of_forall_le (n := degInner f + degInner g - 1) (A.erase (i₀, j₀))
      (fun xy => f.coeff xy.1 * g.coeff xy.2) h_all).trans_lt (Nat.sub_lt hpos Nat.one_pos)
  have hcoeff : (f * g).coeff (i₀ + j₀) =
      f.coeff i₀ * g.coeff j₀ + ∑ xy ∈ A.erase (i₀, j₀), f.coeff xy.1 * g.coeff xy.2 := by
    rw [coeff_mul]
    exact (𝓻                    A (fun xy => f.coeff xy.1 * g.coeff xy.2) hij_mem).symm
  have hdeg_coeff : ((f * g).coeff (i₀ + j₀)).natDegree = degInner f + degInner g := by
    rw [hcoeff, natDegree_add_eq_left_of_natDegree_lt (hrest.trans_eq hmain.symm), hmain]
  have hle1 : degInner (f * g) ≤ degInner f + degInner g := degInner_mul_le f g
  have hle2 : degInner f + degInner g ≤ degInner (f * g) := by
    rw [← hdeg_coeff]
    exact coeff_natDegree_le_degInner (f * g) (i₀ + j₀)
  omega

lemma degInner_multiset_prod {s : Multiset ((ℚ[X])[X])} (hs : ∀ f ∈ s, f ≠ 0) :
    degInner s.prod = (s.map degInner).sum := by
  induction s using 𝓵                     with
  | empty => rw [𝕍                 , ← C_1, degInner_C, natDegree_one]; simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (𝔔                      a s)
    have hs' : ∀ f ∈ s, f ≠ 0 := fun f hf => hs f (𝔐                        hf)
    have hprod : s.prod ≠ 0 := 𝓢                     (fun h => hs' 0 h rfl)
    rw [𝔞                 , 𝓰                , 𝓯                , degInner_mul_eq ha hprod, ih hs']

lemma natDegree_multiset_prod {s : Multiset ((ℚ[X])[X])} (hs : ∀ f ∈ s, f ≠ 0) :
    s.prod.natDegree = (s.map 𝓌                   ).sum := by
  induction s using 𝓵                     with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (𝔔                      a s)
    have hs' : ∀ f ∈ s, f ≠ 0 := fun f hf => hs f (𝔐                        hf)
    have hprod : s.prod ≠ 0 := 𝓢                     (fun h => hs' 0 h rfl)
    rw [𝔞                 , 𝓰                , 𝓯                , natDegree_mul ha hprod, ih hs']

end DegInner

section ShiftAndResultant

noncomputable def scaleInner (lam : ℚ) : ℚ[X] →+* ℚ[X] :=
  eval₂RingHom C (C lam * 𝒦           )

lemma scaleInner_C (lam q : ℚ) : scaleInner lam (C q) = C q := by
  simp [scaleInner]

lemma scaleInner_eval (lam y : ℚ) (p : ℚ[X]) :
    (scaleInner lam p).eval y = p.eval (lam * y) := by
  induction p using 𝓭                        with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scaleInner, coe_eval₂RingHom,
      eval₂_C, eval₂_X, eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_X,
      eval_mul, eval_C, eval_pow, eval_X]

lemma scaleInner_coeff (lam : ℚ) (p : ℚ[X]) (k : ℕ) :
    (scaleInner lam p).coeff k = lam ^ k * p.coeff k := by
  induction p using 𝓭                        with
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scaleInner, coe_eval₂RingHom,
      eval₂_C, eval₂_X, mul_pow, ← C_pow, ← mul_assoc, mul_comm (C a), ← C_mul,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hkn
    · subst hkn; ring
    · ring

lemma scaleInner_natDegree (lam : ℚ) (hlam : lam ≠ 0) (p : ℚ[X]) :
    (scaleInner lam p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [scaleInner_coeff, coeff_eq_zero_of_natDegree_lt hN, mul_zero]
  · refine le_natDegree_of_ne_zero ?_
    rw [scaleInner_coeff]
    exact mul_ne_zero (pow_ne_zero _ hlam) (leadingCoeff_ne_zero.mpr hp)

lemma scaleInner_injective (lam : ℚ) (hlam : lam ≠ 0) :
    Function.Injective (scaleInner lam) := by
  intro p q hpq
  ext k
  have hk := congrArg (fun r : ℚ[X] => r.coeff k) hpq
  rw [scaleInner_coeff, scaleInner_coeff] at hk
  exact mul_left_cancel₀ (pow_ne_zero k hlam) hk

noncomputable def shiftPoly (f : (ℚ[X])[X]) (α lam : ℚ) : (ℚ[X])[X] :=
  (f.map (scaleInner lam)).comp (𝒦            + C (C α))

lemma shiftPoly_evalEval (f : (ℚ[X])[X]) (α lam y x : ℚ) :
    (shiftPoly f α lam).evalEval y x = f.evalEval (lam * y) (x + α) := by
  unfold shiftPoly evalEval
  rw [eval_comp, eval_add, eval_X, eval_C, ← C_add, eval_map]
  induction f using 𝓭                        with
  | add p q hp hq => simp only [eval₂_add, eval_add, hp, hq]
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      eval_mul, eval_C, eval_pow, eval_X, scaleInner_eval]

lemma shiftPoly_natDegree (f : (ℚ[X])[X]) (α lam : ℚ) (hlam : lam ≠ 0) :
    (shiftPoly f α lam).natDegree = f.natDegree := by
  unfold shiftPoly
  have h1 : (f.map (scaleInner lam)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (scaleInner_injective lam hlam) _
  have hdeg1 : (𝒦            + C (C α) : (ℚ[X])[X]).natDegree = 1 := natDegree_X_add_C _
  rw [natDegree_comp, h1, hdeg1, mul_one]

lemma degInner_shiftPoly_le (f : (ℚ[X])[X]) (α lam : ℚ) :
    degInner (shiftPoly f α lam) ≤ degInner f := by
  unfold shiftPoly
  rw [comp_eq_sum_left, sum_def]
  refine degInner_finset_sum_le _ _ _ fun i _ => ?_
  have h1 : degInner (C ((f.map (scaleInner lam)).coeff i)) ≤ degInner f := by
    rw [degInner_C, coeff_map]
    by_cases hlam : lam = 0
    · subst hlam
      have h0 : (scaleInner 0 (f.coeff i)).natDegree = 0 := by
        refine natDegree_eq_zero.mpr ⟨(f.coeff i).coeff 0, ?_⟩
        ext k
        cases k with
        | zero => simp [scaleInner_coeff]
        | succ k => simp [scaleInner_coeff]
      omega
    · rw [scaleInner_natDegree lam hlam]
      exact coeff_natDegree_le_degInner f i
  have h0 : degInner (𝒦            + C (C α) : (ℚ[X])[X]) = 0 := by
    have hle : degInner (𝒦            + C (C α) : (ℚ[X])[X]) ≤ 0 :=
      (degInner_add_le _ _).trans (max_le degInner_X.le (degInner_CC α).le)
    omega
  have h2 : degInner ((𝒦            + C (C α) : (ℚ[X])[X]) ^ i) = 0 := by
    have hle := degInner_pow_le (𝒦            + C (C α) : (ℚ[X])[X]) i
    rw [h0, mul_zero] at hle
    omega
  exact (degInner_mul_le _ _).trans (by omega)

lemma shiftPoly_coeff_top (f : (ℚ[X])[X]) (α lam : ℚ) :
    (shiftPoly f α lam).coeff f.natDegree = scaleInner lam (f.coeff f.natDegree) := by
  unfold shiftPoly
  set p := f.map (scaleInner lam)
  have hpdeg : p.natDegree ≤ f.natDegree := natDegree_map_le
  conv_lhs => rw [p.as_sum_range' (f.natDegree + 1) (𝔰                 hpdeg)]
  simp only [← C_mul_X_pow_eq_monomial]
  rw [𝔗                  , finsetSum_coeff]
  rw [𝓨                    f.natDegree]
  · rw [mul_comp, C_comp, X_pow_comp, mul_comm, coeff_mul_C]
    have hmon : ((𝒦            + C (C α) : (ℚ[X])[X]) ^ f.natDegree).Monic :=
      (monic_X_add_C _).pow _
    have hdeg : ((𝒦            + C (C α) : (ℚ[X])[X]) ^ f.natDegree).natDegree = f.natDegree := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have hlead := hmon.leadingCoeff
    rw [leadingCoeff, hdeg] at hlead
    rw [hlead, one_mul, coeff_map]
  · intro i hi hne
    have hilt : i < f.natDegree := by
      rw [𝒪               ] at hi; omega
    have hdeg : (C (p.coeff i) * (𝒦            + C (C α)) ^ i).natDegree < f.natDegree := by
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_C, zero_add, natDegree_pow, natDegree_X_add_C, mul_one]
      exact hilt
    rw [mul_comp, C_comp, X_pow_comp, coeff_eq_zero_of_natDegree_lt hdeg]
  · intro h; simp at h

lemma coeff_X_add_C_pow_pred {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R] (c : R) :
    ∀ d : ℕ, 1 ≤ d → ((𝒦            + C c : R[X]) ^ d).coeff (d - 1) = (d : R) * c := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hk : 1 ≤ k + 1 := by omega
      have ihk := ih hk
      rw [pow_succ, mul_add, coeff_add, mul_comm _ (C c), coeff_C_mul]
      have hx : (((𝒦            + C c : R[X]) ^ (k + 1)) * 𝒦           ).coeff (k + 1) =
          ((𝒦            + C c : R[X]) ^ (k + 1)).coeff k := by
        rw [coeff_mul_X]
      have hmon : ((𝒦            + C c : R[X]) ^ (k + 1)).Monic := (monic_X_add_C c).pow _
      have hdeg : ((𝒦            + C c : R[X]) ^ (k + 1)).natDegree = k + 1 := by
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
      have hlead := hmon.leadingCoeff
      rw [leadingCoeff, hdeg] at hlead
      have ihk' : ((𝒦            + C c : R[X]) ^ (k + 1)).coeff k = ((k + 1 : ℕ) : R) * c := by
        simp only [Nat.add_sub_cancel] at ihk; exact ihk
      rw [show k + 1 + 1 - 1 = k + 1 by omega]
      rw [hx, ihk', hlead]
      push_cast
      ring

lemma shiftPoly_coeff_sub_one (f : (ℚ[X])[X]) (α lam : ℚ) (hf : 1 ≤ f.natDegree) :
    (shiftPoly f α lam).coeff (f.natDegree - 1) =
      (f.natDegree : ℚ[X]) * C α * scaleInner lam (f.coeff f.natDegree) +
        scaleInner lam (f.coeff (f.natDegree - 1)) := by
  unfold shiftPoly
  set d := f.natDegree
  set p := f.map (scaleInner lam)
  have hpdeg : p.natDegree ≤ d := natDegree_map_le
  conv_lhs => rw [p.as_sum_range' (d + 1) (𝔰                 hpdeg)]
  simp only [← C_mul_X_pow_eq_monomial]
  rw [𝔗                  ]
  have hd_mem : d ∈ 𝒥            (d + 1) := 𝒪.mpr                (by omega)
  have hd1_mem : d - 1 ∈ 𝒥            (d + 1) := 𝒪.mpr                (by omega)
  have hd_ne : d - 1 ≠ d := by omega
  have hsum : ∑ i ∈ 𝒥            (d + 1), (C (p.coeff i) * 𝒦            ^ i).comp (𝒦            + C (C α)) =
      C (p.coeff d) * (𝒦            + C (C α)) ^ d +
      C (p.coeff (d - 1)) * (𝒦            + C (C α)) ^ (d - 1) +
      ∑ i ∈ ((𝒥            (d + 1)).erase d).erase (d - 1),
        (C (p.coeff i) * 𝒦            ^ i).comp (𝒦            + C (C α)) := by
    have h1 := 𝓻                    (𝒥            (d + 1))
      (fun i => (C (p.coeff i) * 𝒦            ^ i).comp (𝒦            + C (C α))) hd_mem
    have hd1_mem' : d - 1 ∈ (𝒥            (d + 1)).erase d := 𝒴.mpr                ⟨hd_ne, hd1_mem⟩
    have h2 := 𝓻                    ((𝒥            (d + 1)).erase d)
      (fun i => (C (p.coeff i) * 𝒦            ^ i).comp (𝒦            + C (C α))) hd1_mem'
    rw [← h1, ← h2, mul_comp, C_comp, X_pow_comp, mul_comp, C_comp, X_pow_comp]
    ring
  rw [hsum, coeff_add, coeff_add]
  have hrest : (∑ i ∈ ((𝒥            (d + 1)).erase d).erase (d - 1),
      (C (p.coeff i) * 𝒦            ^ i).comp (𝒦            + C (C α))).coeff (d - 1) = 0 := by
    rw [finsetSum_coeff]
    refine 𝓛                  fun i hi => ?_
    have hi1 : i ≠ d - 1 := (𝒴.mp                hi).1
    have hi2 : i ≠ d := (𝒴.mp                (𝒴.mp                hi).2).1
    have hi3 : i < d + 1 := 𝒪.mp                (𝒴.mp                (𝒴.mp                hi).2).2
    have hilt : i < d - 1 := by omega
    rw [mul_comp, C_comp, X_pow_comp]
    refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_C, zero_add, natDegree_pow, natDegree_X_add_C, mul_one]
    exact hilt
  have hterm_d1 : (C (p.coeff (d - 1)) * (𝒦            + C (C α)) ^ (d - 1)).coeff (d - 1) =
      p.coeff (d - 1) := by
    rw [mul_comm, coeff_mul_C]
    have hmon : ((𝒦            + C (C α) : (ℚ[X])[X]) ^ (d - 1)).Monic := (monic_X_add_C _).pow _
    have hdeg : ((𝒦            + C (C α) : (ℚ[X])[X]) ^ (d - 1)).natDegree = d - 1 := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have hlead := hmon.leadingCoeff
    rw [leadingCoeff, hdeg] at hlead
    rw [hlead, one_mul]
  have hterm_d : ((𝒦            + C (C α) : (ℚ[X])[X]) ^ d).coeff (d - 1) = (d : ℚ[X]) * C α :=
    coeff_X_add_C_pow_pred (C α) d hf
  rw [hrest, add_zero, hterm_d1, mul_comm (C (p.coeff d)), coeff_mul_C, hterm_d]
  simp only [p, coeff_map]

lemma isPrimitive_of_irreducible_of_natDegree_pos {f : (ℚ[X])[X]} (hirr : Irreducible f)
    (hfdeg : 1 ≤ f.natDegree) : f.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨g, rfl⟩ := hr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact isUnit_C.mp hu
  · exfalso
    have hgdeg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hr0 : r ≠ 0 := by rintro rfl; simp at hfdeg
    have hg0 : g ≠ 0 := hu.ne_zero
    rw [natDegree_mul (C_ne_zero.mpr hr0) hg0, natDegree_C, hgdeg] at hfdeg
    omega

lemma not_dvd_shiftPoly {f : (ℚ[X])[X]} (hirr : Irreducible f)
    (hfdeg : 1 ≤ f.natDegree) (hfinner : 1 ≤ degInner f)
    {α lam : ℚ} (hlam : 0 < lam) (hne : α ≠ 0 ∨ lam ≠ 1) :
    ¬ f ∣ shiftPoly f α lam := by
  intro ⟨h, hEq⟩
  have hf0 : f ≠ 0 := hirr.ne_zero
  have hs0 : shiftPoly f α lam ≠ 0 := by
    intro hs
    have h1 := shiftPoly_natDegree f α lam hlam.ne'
    rw [hs, natDegree_zero] at h1
    omega
  have hh0 : h ≠ 0 := by rintro rfl; simp at hEq; exact hs0 hEq
  have hdeg : h.natDegree = 0 := by
    have h1 := congrArg 𝓌                    hEq
    rw [shiftPoly_natDegree f α lam hlam.ne', natDegree_mul hf0 hh0] at h1
    omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg
  have hc0 : c ≠ 0 := by rintro rfl; simp at hh0
  have hcd0 : c.natDegree = 0 := by
    have h1 := degInner_shiftPoly_le f α lam
    rw [hEq, degInner_mul_eq hf0 (C_ne_zero.mpr hc0), degInner_C] at h1
    omega
  obtain ⟨c₀, rfl⟩ := natDegree_eq_zero.mp hcd0
  have hc₀ : c₀ ≠ 0 := by rintro rfl; simp at hc0
  by_cases hα : α = 0
  · subst hα
    have hlam1 : lam ≠ 1 := hne.resolve_left (fun h => h rfl)
    have hmap : shiftPoly f 0 lam = f.map (scaleInner lam) := by
      simp [shiftPoly]
    rw [hmap] at hEq
    obtain ⟨i₀, hi₀, hdi₀, _⟩ := exists_max_degInner_index hf0
    set k₀ := (f.coeff i₀).natDegree
    have hk₀pos : 1 ≤ k₀ := by omega
    have hfk₀ : (f.coeff i₀).coeff k₀ ≠ 0 := by
      rw [← leadingCoeff, leadingCoeff_ne_zero]
      exact mem_support_iff.mp hi₀
    have hc₀eq : c₀ = lam ^ k₀ := by
      have hi := congrArg (fun p : (ℚ[X])[X] => (p.coeff i₀).coeff k₀) hEq
      rw [coeff_map, scaleInner_coeff, mul_comm f, coeff_C_mul, coeff_C_mul] at hi
      exact mul_right_cancel₀ hfk₀ hi.symm
    have hcoeff0 : ∀ i, (f.coeff i).coeff 0 = 0 := by
      intro i
      have hi := congrArg (fun p : (ℚ[X])[X] => (p.coeff i).coeff 0) hEq
      rw [coeff_map, scaleInner_coeff, pow_zero, one_mul, mul_comm f, coeff_C_mul, coeff_C_mul,
        hc₀eq] at hi
      have hlamk : lam ^ k₀ ≠ 1 := by
        rcases lt_or_gt_of_ne hlam1 with hl | hg
        · exact (pow_lt_one₀ hlam.le hl (by omega)).ne
        · exact (one_lt_pow₀ hg (by omega)).ne'
      have hmul0 : (1 - lam ^ k₀) * (f.coeff i).coeff 0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hlamk.symm)
    have hdvdX : C 𝒦            ∣ f := by
      have heqX : f = C 𝒦            * ∑ i ∈ 𝒥            (f.natDegree + 1),
          C (f.coeff i /ₘ 𝒦           ) * 𝒦            ^ i := by
        conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
        rw [𝓐             ]
        refine 𝒻                rfl fun i _ => ?_
        have hdvd_i : 𝒦            ∣ f.coeff i := X_dvd_iff.mpr (hcoeff0 i)
        obtain ⟨q, hq⟩ := hdvd_i
        have hq' : f.coeff i /ₘ 𝒦            = q := by
          rw [hq, mul_divByMonic_cancel_left _ monic_X]
        rw [hq', hq, C_mul]
        ring
      exact ⟨_, heqX⟩
    obtain ⟨g, hg⟩ := hdvdX
    rcases hirr.isUnit_or_isUnit hg with hu | hu
    · have hXunit : IsUnit (𝒦            : ℚ[X]) := isUnit_C.mp hu
      have := 𝕆                                      hXunit
      simp at this
    · have hgdeg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have hg0 : g ≠ 0 := hu.ne_zero
      have hdegf := congrArg 𝓌                    hg
      rw [natDegree_mul (C_ne_zero.mpr X_ne_zero) hg0, natDegree_C, hgdeg, zero_add] at hdegf
      omega
  · have htop := congrArg (fun p : (ℚ[X])[X] => p.coeff f.natDegree) hEq
    rw [shiftPoly_coeff_top, mul_comm f, coeff_C_mul] at htop
    set d := f.natDegree
    set k := (f.coeff d).natDegree
    set γ := (f.coeff d).coeff k
    have hfd0 : f.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have hγ0 : γ ≠ 0 := leadingCoeff_ne_zero.mpr hfd0
    have hc₀eq : c₀ = lam ^ k := by
      have hk := congrArg (fun p : ℚ[X] => p.coeff k) htop
      rw [scaleInner_coeff, coeff_C_mul] at hk
      exact mul_right_cancel₀ hγ0 hk.symm
    have hsub1 := congrArg (fun p : (ℚ[X])[X] => p.coeff (d - 1)) hEq
    rw [shiftPoly_coeff_sub_one f α lam hfdeg, mul_comm f, coeff_C_mul] at hsub1
    have hk1 := congrArg (fun p : ℚ[X] => p.coeff k) hsub1
    have hnat_mul : (d : ℚ[X]) * C α * scaleInner lam (f.coeff d) =
        C ((d : ℚ) * α) * scaleInner lam (f.coeff d) := by
      rw [← map_natCast C d, ← C_mul]
    rw [coeff_add, hnat_mul, coeff_C_mul, scaleInner_coeff, scaleInner_coeff, coeff_C_mul,
      hc₀eq] at hk1
    have hzero : (d : ℚ) * α * lam ^ k * γ = 0 := by linarith
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hlamk0 : lam ^ k ≠ 0 := pow_ne_zero k hlam.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hα) hlamk0) hγ0 hzero

lemma resultant_shiftPoly_ne_zero {f : (ℚ[X])[X]} (hirr : Irreducible f)
    (hfdeg : 1 ≤ f.natDegree) (hfinner : 1 ≤ degInner f)
    {α lam : ℚ} (hlam : 0 < lam) (hne : α ≠ 0 ∨ lam ≠ 1) :
    f.resultant (shiftPoly f α lam) ≠ 0 := by
  let K := FractionRing (ℚ[X])
  let φ : ℚ[X] →+* K := algebraMap (ℚ[X]) K
  have hprim : f.IsPrimitive := isPrimitive_of_irreducible_of_natDegree_pos hirr hfdeg
  have hirrK : Irreducible (f.map φ) := hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hndvd : ¬ f.map φ ∣ (shiftPoly f α lam).map φ := by
    rw [← hprim.dvd_iff_fraction_map_dvd_fraction_map K]
    exact not_dvd_shiftPoly hirr hfdeg hfinner hlam hne
  have hcop : IsCoprime (f.map φ) ((shiftPoly f α lam).map φ) :=
    (hirrK.isCoprime_or_dvd _).resolve_right hndvd
  have hresK : (f.map φ).resultant ((shiftPoly f α lam).map φ) ≠ 0 :=
    resultant_ne_zero _ _ hcop
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    resultant_map_map] at hresK
  intro h0
  rw [h0, map_zero] at hresK
  exact hresK rfl

lemma natDegree_resultant_le (f g : (ℚ[X])[X]) :
    (f.resultant g).natDegree ≤ f.natDegree * degInner g + g.natDegree * degInner f := by
  unfold resultant
  set m := f.natDegree
  set n := g.natDegree
  set M := f.sylvester g m n
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _
    (fun σ => Equiv.Perm.sign σ • ∏ i : Fin (m + n), M (σ i) i) fun σ _ => ?_
  have hsign : (Equiv.Perm.sign σ • ∏ i : Fin (m + n), M (σ i) i).natDegree =
      (∏ i : Fin (m + n), M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign]
  have hprod : ∏ i : Fin (m + n), M (σ i) i =
      (∏ j₁ : Fin m, M (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁)) *
      (∏ j₂ : Fin n, M (σ (Fin.natAdd m j₂)) (Fin.natAdd m j₂)) := by
    rw [← finSumFinEquiv.prod_comp (fun i => M (σ i) i), 𝕔                    ]
    rfl
  rw [hprod]
  refine natDegree_mul_le.trans (𝓿              ?_ ?_)
  · refine le_trans (𝔇                            _ _) ?_
    calc ∑ j₁ : Fin m, (M (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁)).natDegree
        ≤ ∑ _j₁ : Fin m, degInner g := 𝓍                 fun j₁ _ => ?_
      _ = m * degInner g := by simp
    simp only [M, sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact coeff_natDegree_le_degInner g _
    · simp
  · refine le_trans (𝔇                            _ _) ?_
    calc ∑ j₂ : Fin n, (M (σ (Fin.natAdd m j₂)) (Fin.natAdd m j₂)).natDegree
        ≤ ∑ _j₂ : Fin n, degInner f := 𝓍                 fun j₂ _ => ?_
      _ = n * degInner f := by simp
    simp only [M, sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact coeff_natDegree_le_degInner f _
    · simp

end ShiftAndResultant

section ZeroLemmaMain

lemma card_eval_root_X_only {f : (ℚ[X])[X]} (hf0 : f ≠ 0) (hfinner : degInner f = 0)
    {m : ℤ} (hm : 0 < m) (R1 S1 : ℕ) :
    ((𝒥            R1 ×ˢ 𝒥            S1).filter fun rs : ℕ × ℕ =>
      f.evalEval 1 ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = 0).card ≤
      f.natDegree * (R1 / m.natAbs + 1) := by
  classical
  set f₀ : ℚ[X] := f.map (evalRingHom 1)
  have hf_eq : f = f₀.map C := by
    ext i j
    simp only [f₀, coeff_map, coe_evalRingHom]
    have hdeg0 : (f.coeff i).natDegree = 0 := by
      have := coeff_natDegree_le_degInner f i
      omega
    obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hdeg0
    rw [← hq, eval_C]
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    rw [h0, 𝕊                  ] at hf_eq
    exact hf0 hf_eq
  have hf₀_deg : f₀.natDegree = f.natDegree := by
    conv_rhs => rw [hf_eq]
    exact (natDegree_map_eq_of_injective C_injective f₀).symm
  have heval : ∀ (rs : ℕ × ℕ),
      f.evalEval 1 ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = 0 ↔
      ((rs.1 : ℚ) + (rs.2 : ℚ) * m) ∈ f₀.roots := by
    intro rs
    rw [mem_roots hf₀_ne, IsRoot.def]
    conv_lhs => rw [hf_eq, evalEval_map_C]
  let G := 𝒥            R1 ×ˢ 𝒥            S1
  let Z := G.filter fun rs : ℕ × ℕ => f.evalEval 1 ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = 0
  have hsub : Z ⊆ f₀.roots.toFinset.biUnion fun x₀ =>
      G.filter fun rs : ℕ × ℕ => (rs.1 : ℚ) + (rs.2 : ℚ) * m = x₀ := by
    intro rs hrs
    rw [𝒱                ] at hrs
    rw [𝔂                 ]
    refine ⟨(rs.1 : ℚ) + (rs.2 : ℚ) * m, ?_, 𝒱.mpr                 ⟨hrs.1, rfl⟩⟩
    exact 𝒷.mpr                     ((heval rs).mp hrs.2)
  have hcard1 : Z.card ≤ ∑ x₀ ∈ f₀.roots.toFinset,
      (G.filter fun rs : ℕ × ℕ => (rs.1 : ℚ) + (rs.2 : ℚ) * m = x₀).card :=
    (𝓗                   hsub).trans 𝓶                     
  have hfiber : ∀ x₀ : ℚ,
      (G.filter fun rs : ℕ × ℕ => (rs.1 : ℚ) + (rs.2 : ℚ) * m = x₀).card ≤ R1 / m.natAbs + 1 := by
    intro x₀
    set F := G.filter fun rs : ℕ × ℕ => (rs.1 : ℚ) + (rs.2 : ℚ) * m = x₀
    by_cases hFe : F.Nonempty
    · obtain ⟨rs₀, hrs₀⟩ := hFe
      let Sset := F.image Prod.snd
      have hS_ne : Sset.Nonempty := ⟨rs₀.2, 𝔘                       _ hrs₀⟩
      let s₀ := Sset.min' hS_ne
      obtain ⟨rs_min, hrs_min, hs_min⟩ := 𝓓.mp                (𝕦               Sset hS_ne)
      have hF_inj : F.card ≤ Sset.card := by
        refine 𝓪                            Prod.snd (fun _ h => 𝔘                       _ h) ?_
        intro a ha b hb hab
        have ha' := (𝒱.mp                 ha).2
        have hb' := (𝒱.mp                 hb).2
        have hreq : (a.1 : ℚ) = (b.1 : ℚ) := by
          have : a.2 = b.2 := hab
          rw [this] at ha'
          linarith
        have har : a.1 = b.1 := by exact_mod_cast hreq
        exact Prod.ext har hab
      have hSsub : Sset ⊆ 𝔾          s₀ (s₀ + R1 / m.natAbs) := by
        intro s hs
        obtain ⟨rs, hrs, rfl⟩ := 𝓓.mp                hs
        have hmin_le : s₀ ≤ rs.2 := 𝕧              Sset rs.2 hs
        have hmem_rs := 𝒱.mp                 hrs
        have hmem_min := 𝒱.mp                 hrs_min
        have hr_lt : rs.1 < R1 := 𝒪.mp                (𝒳.mp                  hmem_rs.1).1
        have hrm_lt : rs_min.1 < R1 := 𝒪.mp                (𝒳.mp                  hmem_min.1).1
        have heq_q : (rs.1 : ℚ) + (rs.2 : ℚ) * m = (rs_min.1 : ℚ) + (rs_min.2 : ℚ) * m :=
          hmem_rs.2.trans hmem_min.2.symm
        have heq_z : (rs.1 : ℤ) + (rs.2 : ℤ) * m = (rs_min.1 : ℤ) + (rs_min.2 : ℤ) * m := by
          exact_mod_cast heq_q
        have hm_eq : (m.natAbs : ℤ) = m := 𝓀                    hm.le
        have hs_diff : (rs.2 - s₀) * m.natAbs < R1 := by
          have h1 : ((rs.2 - s₀ : ℕ) : ℤ) * m.natAbs = (rs_min.1 : ℤ) - rs.1 := by
            rw [𝔡            hmin_le, hm_eq, show (s₀ : ℤ) = rs_min.2 by rw [hs_min]]
            linarith
          have h2 : (((rs.2 - s₀ : ℕ) * m.natAbs : ℕ) : ℤ) < R1 := by
            rw [Nat.cast_mul, h1]; omega
          exact_mod_cast h2
        have hm_pos : 0 < m.natAbs := 𝓆.mpr              hm.ne'
        have hdiv : rs.2 - s₀ ≤ R1 / m.natAbs := by
          have : rs.2 - s₀ ≤ (R1 - 1) / m.natAbs := by
            rw [Nat.le_div_iff_mul_le hm_pos]
            exact Nat.le_pred_of_lt hs_diff
          exact this.trans (Nat.div_le_div_right (by omega))
        exact 𝕪.mpr              ⟨hmin_le, by omega⟩
      have hScard : Sset.card ≤ R1 / m.natAbs + 1 := by
        have h1 : Sset.card ≤ (𝔾          s₀ (s₀ + R1 / m.natAbs)).card :=
          𝓗                   hSsub
        rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left] at h1
        exact h1
      exact hF_inj.trans hScard
    · rw [𝕥                               ] at hFe
      rw [hFe, 𝕴                ]
      exact Nat.zero_le _
  have hroots : f₀.roots.toFinset.card ≤ f.natDegree := by
    rw [← hf₀_deg]
    exact (𝓮                         _).trans (𝓱                      f₀)
  calc Z.card ≤ ∑ _x₀ ∈ f₀.roots.toFinset, (R1 / m.natAbs + 1) :=
        hcard1.trans (𝓍                 fun x₀ _ => hfiber x₀)
    _ = f₀.roots.toFinset.card * (R1 / m.natAbs + 1) := by simp
    _ ≤ f.natDegree * (R1 / m.natAbs + 1) := 𝔁                    _ hroots

private lemma card_Z_FM_sq {u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (hind : ∀ a b : ℤ, u ^ a * v ^ b = 1 → a = 0 ∧ b = 0)
    (hind_nat : ∀ p₁ p₂ : ℕ × ℕ, u ^ p₁.1 * v ^ p₁.2 = u ^ p₂.1 * v ^ p₂.2 → p₁ = p₂)
    {m : ℤ} {R1 S1 : ℕ} (hR1 : 1 ≤ R1) (hS1 : 1 ≤ S1)
    {f : (ℚ[X])[X]} (hirr : Irreducible f) (hfdeg : 1 ≤ f.natDegree) (hfinner : 1 ≤ degInner f)
    {Zf : Finset (ℕ × ℕ)} (hZf_sub : Zf ⊆ 𝒥            R1 ×ˢ 𝒥            S1)
    (hZf_eval : ∀ rs ∈ Zf, f.evalEval (u ^ rs.1 * v ^ rs.2) ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = 0) :
    Zf.card ^ 2 ≤ 16 * R1 * S1 * f.natDegree * degInner f := by
  classical
  by_cases hsmall : Zf.card ≤ 1
  · have h1 : Zf.card ^ 2 ≤ 1 := by nlinarith
    have hp : 0 < R1 * S1 * f.natDegree * degInner f :=
      𝓔           (𝓔           (𝓔           hR1 hS1) hfdeg) hfinner
    have h2 : 1 ≤ 16 * R1 * S1 * f.natDegree * degInner f := by
      calc 1 ≤ R1 * S1 * f.natDegree * degInner f := hp
        _ ≤ 16 * (R1 * S1 * f.natDegree * degInner f) := 𝓺                      _ (by norm_num)
        _ = 16 * R1 * S1 * f.natDegree * degInner f := by ring
    exact h1.trans h2
  have hpairs_le : Zf.card * Zf.card - Zf.card ≤ 8 * R1 * S1 * f.natDegree * degInner f := by
    let Δ := 𝓴          (-(R1 : ℤ)) (R1 : ℤ) ×ˢ 𝓴          (-(S1 : ℤ)) (S1 : ℤ)
    let Δ' := Δ.erase (0, 0)
    let Pairs := Zf.offDiag
    let diff : (ℕ × ℕ) × (ℕ × ℕ) → ℤ × ℤ := fun pp =>
      ((pp.2.1 : ℤ) - pp.1.1, (pp.2.2 : ℤ) - pp.1.2)
    have hsub_pairs : Pairs ⊆ Δ'.biUnion fun δ => Pairs.filter fun pp => diff pp = δ := by
      intro pp hpp
      have hmem := 𝔤.mp                  hpp
      have hp1G := hZf_sub hmem.1
      have hp2G := hZf_sub hmem.2.1
      have hp1r := 𝒪.mp                (𝒳.mp                  hp1G).1
      have hp1s := 𝒪.mp                (𝒳.mp                  hp1G).2
      have hp2r := 𝒪.mp                (𝒳.mp                  hp2G).1
      have hp2s := 𝒪.mp                (𝒳.mp                  hp2G).2
      have hne0 : diff pp ≠ (0, 0) := by
        intro hd
        have hr_eq : pp.1.1 = pp.2.1 := by
          have := congrArg Prod.fst hd; dsimp [diff] at this; omega
        have hs_eq : pp.1.2 = pp.2.2 := by
          have := congrArg Prod.snd hd; dsimp [diff] at this; omega
        exact hmem.2.2 (Prod.ext hr_eq hs_eq)
      have hδΔ : diff pp ∈ Δ := by
        dsimp [diff, Δ]
        exact 𝒳.mpr                 
          ⟨𝔲.mpr              ⟨by omega, by omega⟩, 𝔲.mpr              ⟨by omega, by omega⟩⟩
      exact 𝔂.mpr                  ⟨diff pp, 𝒴.mpr                ⟨hne0, hδΔ⟩,
        𝒱.mpr                 ⟨hpp, rfl⟩⟩
    have hfiber_le : ∀ δ ∈ Δ', (Pairs.filter fun pp => diff pp = δ).card ≤
        2 * f.natDegree * degInner f := by
      intro δ hδ
      have hδ0 : δ ≠ (0, 0) := (𝒴.mp                hδ).1
      let α := (δ.1 : ℚ) + (δ.2 : ℚ) * m
      let lam := u ^ δ.1 * v ^ δ.2
      have hlam_pos : 0 < lam := mul_pos (zpow_pos hu _) (zpow_pos hv _)
      have hlam_ne1 : lam ≠ 1 := by
        intro h1
        obtain ⟨h1', h2'⟩ := hind δ.1 δ.2 h1
        exact hδ0 (Prod.ext h1' h2')
      let g := shiftPoly f α lam
      let Res := f.resultant g
      have hRes_ne0 : Res ≠ 0 :=
        resultant_shiftPoly_ne_zero hirr hfdeg hfinner hlam_pos (Or.inr hlam_ne1)
      have hRes_deg : Res.natDegree ≤ 2 * f.natDegree * degInner f := by
        calc Res.natDegree
            ≤ f.natDegree * degInner g + g.natDegree * degInner f := natDegree_resultant_le f g
          _ ≤ f.natDegree * degInner f + f.natDegree * degInner f := by
              rw [shiftPoly_natDegree f α lam hlam_pos.ne']
              exact 𝔩                    (𝓚                   _ (degInner_shiftPoly_le f α lam)) _
          _ = 2 * f.natDegree * degInner f := by ring
      let φ : (ℕ × ℕ) × (ℕ × ℕ) → ℚ := fun pp => u ^ pp.1.1 * v ^ pp.1.2
      have hinj : 𝔳         φ (Pairs.filter fun pp => diff pp = δ) := by
        intro pp₁ hpp₁ pp₂ hpp₂ heq
        have hd1 := (𝒱.mp                 hpp₁).2
        have hd2 := (𝒱.mp                 hpp₂).2
        have hp1eq : pp₁.1 = pp₂.1 := hind_nat pp₁.1 pp₂.1 heq
        have hr2 : pp₁.2.1 = pp₂.2.1 := by
          have := congrArg Prod.fst (hd1.trans hd2.symm)
          dsimp [diff] at this; rw [hp1eq] at this; omega
        have hs2 : pp₁.2.2 = pp₂.2.2 := by
          have := congrArg Prod.snd (hd1.trans hd2.symm)
          dsimp [diff] at this; rw [hp1eq] at this; omega
        exact Prod.ext hp1eq (Prod.ext hr2 hs2)
      have hmaps : ∀ pp ∈ Pairs.filter fun pp => diff pp = δ, φ pp ∈ Res.roots.toFinset := by
        intro pp hpp
        have hmem := 𝒱.mp                 hpp
        have hpp_mem := 𝔤.mp                  hmem.1
        have hp1Z := hZf_eval pp.1 hpp_mem.1
        have hp2Z := hZf_eval pp.2 hpp_mem.2.1
        have hdiff := hmem.2
        have hdr : δ.1 = (pp.2.1 : ℤ) - pp.1.1 := by
          have := congrArg Prod.fst hdiff; exact this.symm
        have hds : δ.2 = (pp.2.2 : ℤ) - pp.1.2 := by
          have := congrArg Prod.snd hdiff; exact this.symm
        obtain ⟨a, b, _, _, hab⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl
          (Or.inl (Nat.ne_of_gt hfdeg))
        have hev := congrArg (evalEval (φ pp) ((pp.1.1 : ℚ) + (pp.1.2 : ℚ) * m)) hab
        rw [evalEval_add, evalEval_mul, evalEval_mul, evalEval_C, hp1Z, zero_mul, zero_add] at hev
        have hlam_eq : lam * φ pp = u ^ pp.2.1 * v ^ pp.2.2 := by
          dsimp [lam, φ]
          rw [hdr, hds, zpow_sub₀ hu.ne', zpow_sub₀ hv.ne',
            zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
          have hu1 : u ^ pp.1.1 ≠ 0 := pow_ne_zero _ hu.ne'
          have hv1 : v ^ pp.1.2 ≠ 0 := pow_ne_zero _ hv.ne'
          field_simp
        have hα_eq : (pp.1.1 : ℚ) + (pp.1.2 : ℚ) * m + α = (pp.2.1 : ℚ) + (pp.2.2 : ℚ) * m := by
          dsimp [α]
          rw [hdr, hds]
          push_cast
          ring
        have hgev : g.evalEval (φ pp) ((pp.1.1 : ℚ) + (pp.1.2 : ℚ) * m) = 0 := by
          rw [shiftPoly_evalEval, hlam_eq, hα_eq, hp2Z]
        rw [hgev, zero_mul] at hev
        exact 𝒷.mpr                     ((mem_roots hRes_ne0).mpr hev.symm)
      calc (Pairs.filter fun pp => diff pp = δ).card
          ≤ Res.roots.toFinset.card := 𝓪                            φ hmaps hinj
        _ ≤ Res.natDegree := (𝓮                         _).trans (𝓱                      Res)
        _ ≤ 2 * f.natDegree * degInner f := hRes_deg
    have hΔ_card : Δ'.card ≤ 4 * R1 * S1 := by
      have h1 : Δ'.card ≤ Δ.card := 𝓗                   (𝕰                   _ _)
      have hIooR : (𝓴          (-(R1 : ℤ)) (R1 : ℤ)).card ≤ 2 * R1 := by
        rw [𝕃           , ← 𝕁           , 𝔬                   (by omega)]
        omega
      have hIooS : (𝓴          (-(S1 : ℤ)) (S1 : ℤ)).card ≤ 2 * S1 := by
        rw [𝕃           , ← 𝕁           , 𝔬                   (by omega)]
        omega
      have h2 : Δ.card ≤ 4 * R1 * S1 := by
        rw [𝔣                  ]
        calc (𝓴          (-(R1 : ℤ)) (R1 : ℤ)).card * (𝓴          (-(S1 : ℤ)) (S1 : ℤ)).card
            ≤ (2 * R1) * (2 * S1) := 𝓊              hIooR hIooS
          _ = 4 * R1 * S1 := by ring
      exact h1.trans h2
    have hPcard : Pairs.card = Zf.card * Zf.card - Zf.card := 𝕤                   Zf
    calc Zf.card * Zf.card - Zf.card
        = Pairs.card := hPcard.symm
      _ ≤ ∑ δ ∈ Δ', (Pairs.filter fun pp => diff pp = δ).card :=
          (𝓗                   hsub_pairs).trans 𝓶                     
      _ ≤ ∑ _δ ∈ Δ', (2 * f.natDegree * degInner f) := 𝓍                 hfiber_le
      _ = Δ'.card * (2 * f.natDegree * degInner f) := by simp
      _ ≤ (4 * R1 * S1) * (2 * f.natDegree * degInner f) := 𝔁                    _ hΔ_card
      _ = 8 * R1 * S1 * f.natDegree * degInner f := by ring
  have hZ2 : 2 ≤ Zf.card := by omega
  have hmul : Zf.card ≤ Zf.card * Zf.card := Nat.le_mul_self _
  have hmul2 : 2 * Zf.card ≤ Zf.card * Zf.card := by nlinarith
  have hsq_le : Zf.card ^ 2 ≤ 2 * (Zf.card * Zf.card - Zf.card) := by
    have h1 : Zf.card ^ 2 = Zf.card * Zf.card := sq _
    have hsub : Zf.card * Zf.card = (Zf.card * Zf.card - Zf.card) + Zf.card :=
      (Nat.sub_add_cancel hmul).symm
    nlinarith
  calc Zf.card ^ 2
      ≤ 2 * (Zf.card * Zf.card - Zf.card) := hsq_le
    _ ≤ 2 * (8 * R1 * S1 * f.natDegree * degInner f) := 𝓚                   2 hpairs_le
    _ = 16 * R1 * S1 * f.natDegree * degInner f := by ring

theorem zero_lemma {u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (hind : ∀ a b : ℤ, u ^ a * v ^ b = 1 → a = 0 ∧ b = 0)
    {m : ℤ} (hm : 0 < m) (_huv : u ^ m ≠ v)
    {I J R1 S1 : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) (hR1 : 1 ≤ R1) (hS1 : 1 ≤ S1)
    (hRS : 64 * I * J ≤ R1 * S1) (hSJ : 16 * J ≤ S1) (hSm : 4 * I ≤ S1 * m.natAbs)
    (p : ℕ → ℕ → ℤ) (hp : ∃ i < I, ∃ j < J, p i j ≠ 0) :
    ∃ r < R1, ∃ s < S1,
      ∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
        (p i j : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i * u ^ (j * r) * v ^ (j * s) ≠ 0 := by
  classical
  set P : (ℚ[X])[X] :=
    ∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
      C (C (p i j : ℚ) * 𝒦            ^ j) * 𝒦            ^ i
  have hPeval : ∀ (r s : ℕ),
      P.evalEval (u ^ r * v ^ s) ((r : ℚ) + (s : ℚ) * m) =
      ∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
        (p i j : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i * u ^ (j * r) * v ^ (j * s) := by
    intro r s
    simp only [P, evalEval_finsetSum, evalEval_mul, evalEval_C, eval_mul, eval_C, eval_pow,
      eval_X, evalEval_pow, evalEval_X]
    refine 𝒻                rfl fun i _ => 𝒻                rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r j, mul_comm s j]
    ring
  by_contra hvan
  push Not at hvan
  obtain ⟨i₀, hi₀I, j₀, hj₀J, hp₀⟩ := hp
  have hPcoeff : ∀ i j, (P.coeff i).coeff j = if i < I ∧ j < J then (p i j : ℚ) else 0 := by
    have hterm : ∀ k l i j, ((C (C (p k l : ℚ) * 𝒦            ^ l) * 𝒦            ^ k).coeff i).coeff j =
        if i = k ∧ j = l then (p k l : ℚ) else 0 := by
      intro k l i j
      rw [coeff_C_mul_X_pow]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, coeff_C_mul_X_pow]
        by_cases hjl : j = l
        · subst hjl; simp
        · rw [if_neg hjl, if_neg (fun h => hjl h.2)]
      · rw [if_neg hik, coeff_zero, if_neg (fun h => hik h.1)]
    intro i j
    simp only [P, finsetSum_coeff]
    by_cases hi : i < I
    · rw [𝓨                    i]
      · simp only [hi, true_and]
        by_cases hj : j < J
        · rw [𝓨                    j]
          · rw [hterm i j i j, if_pos ⟨rfl, rfl⟩, if_pos hj]
          · intro l _ hlj
            have hneq : ¬ (i = i ∧ j = l) := fun h => hlj h.2.symm
            rw [hterm i l i j, if_neg hneq]
          · intro hj'; exact absurd (𝒪.mpr                hj) hj'
        · rw [if_neg hj]
          exact 𝓛                  fun l hl => by
            have hl' : l < J := 𝒪.mp                hl
            have hneq : ¬ (i = i ∧ j = l) := fun h => hj (h.2 ▸ hl')
            rw [hterm i l i j, if_neg hneq]
      · intro k _ hki
        exact 𝓛                  fun l _ => by
          have hneq : ¬ (i = k ∧ j = l) := fun h => hki h.1.symm
          rw [hterm k l i j, if_neg hneq]
      · intro hi'; exact absurd (𝒪.mpr                hi) hi'
    · rw [if_neg (fun h => hi h.1)]
      exact 𝓛                  fun k hk => by
        have hk' : k < I := 𝒪.mp                hk
        exact 𝓛                  fun l _ => by
          have hneq : ¬ (i = k ∧ j = l) := fun h => hi (h.1 ▸ hk')
          rw [hterm k l i j, if_neg hneq]
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg (fun q : (ℚ[X])[X] => (q.coeff i₀).coeff j₀) h0
    rw [hPcoeff, if_pos ⟨hi₀I, hj₀J⟩] at this
    simp only [coeff_zero, Int.cast_eq_zero] at this
    exact hp₀ this
  have hP_degX : P.natDegree < I := by
    refine (natDegree_sum_le_of_forall_le (n := I - 1) _
      (fun i => ∑ j ∈ 𝒥            J, C (C (p i j : ℚ) * 𝒦            ^ j) * 𝒦            ^ i)
      fun i hi => ?_).trans_lt (by omega)
    refine natDegree_sum_le_of_forall_le (n := I - 1) _
      (fun j => C (C (p i j : ℚ) * 𝒦            ^ j) * 𝒦            ^ i) fun j _ => ?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, natDegree_X_pow]
    have hi_lt : i < I := 𝒪.mp                hi
    omega
  have hP_degY : degInner P < J := by
    refine (degInner_finset_sum_le _ _ (J - 1) fun i _ => ?_).trans_lt (by omega)
    refine degInner_finset_sum_le _ _ (J - 1) fun j hj => ?_
    have hj_lt : j < J := 𝒪.mp                hj
    have hx_pow : degInner ((𝒦            : (ℚ[X])[X]) ^ i) ≤ 0 := by
      have h1 := degInner_pow_le (𝒦            : (ℚ[X])[X]) i
      rw [degInner_X, mul_zero] at h1
      exact h1
    have hc_le : degInner (C (C (p i j : ℚ) * 𝒦            ^ j)) ≤ j := by
      rw [degInner_C]
      exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_X_pow])
    exact (degInner_mul_le _ _).trans (by omega)
  have hind_nat : ∀ p₁ p₂ : ℕ × ℕ,
      u ^ p₁.1 * v ^ p₁.2 = u ^ p₂.1 * v ^ p₂.2 → p₁ = p₂ := by
    intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
    have hq : u ^ ((r₁ : ℤ) - r₂) * v ^ ((s₁ : ℤ) - s₂) = 1 := by
      rw [zpow_sub₀ hu.ne', zpow_sub₀ hv.ne', zpow_natCast, zpow_natCast,
        zpow_natCast, zpow_natCast]
      have hne : u ^ r₂ * v ^ s₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hu.ne') (pow_ne_zero _ hv.ne')
      rw [div_mul_div_comm, h, div_self hne]
    obtain ⟨hr, hs⟩ := hind _ _ hq
    exact Prod.ext (by omega) (by omega)
  let factorsP := UniqueFactorizationMonoid.factors P
  let F : Finset ((ℚ[X])[X]) := factorsP.toFinset
  have hfac_ne0 : ∀ f ∈ factorsP, f ≠ 0 := fun f hf =>
    (UniqueFactorizationMonoid.irreducible_of_factor f hf).ne_zero
  obtain ⟨u₀, hu₀⟩ := UniqueFactorizationMonoid.factors_prod hP0
  have hu₀_degX : (u₀ : (ℚ[X])[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u₀.isUnit
  obtain ⟨c₀, hc₀⟩ := natDegree_eq_zero.mp hu₀_degX
  have hc₀_unit : IsUnit c₀ := isUnit_C.mp (hc₀ ▸ u₀.isUnit)
  have hc₀_deg : c₀.natDegree = 0 := natDegree_eq_zero_of_isUnit hc₀_unit
  obtain ⟨q₀, hq₀⟩ := natDegree_eq_zero.mp hc₀_deg
  have hq₀_ne : q₀ ≠ 0 := by
    rintro rfl
    have : (u₀ : (ℚ[X])[X]) = 0 := by rw [← hc₀, ← hq₀, C_0, C_0]
    exact u₀.ne_zero this
  have hsum_toFinset : ∀ (s : Multiset ((ℚ[X])[X])) (g : (ℚ[X])[X] → ℕ),
      ∑ x ∈ s.toFinset, g x ≤ (s.map g).sum := by
    intro s g
    induction s using 𝓵                     with
    | empty => simp
    | cons a s ih =>
      by_cases ha : a ∈ s
      · rw [𝔓                     , 𝕮                       (𝒷.mpr                     ha),
          𝓰                , 𝓯                ]
        omega
      · rw [𝔓                     ,
          𝔪                 (fun h => ha (𝒷.mp                     h)),
          𝓰                , 𝓯                ]
        omega
  have hF_degX_sum : ∑ f ∈ F, f.natDegree < I := by
    have h1 := hsum_toFinset factorsP 𝓌                   
    have h2 : (factorsP.map 𝓌                   ).sum = factorsP.prod.natDegree :=
      (natDegree_multiset_prod hfac_ne0).symm
    have h3 : factorsP.prod.natDegree = P.natDegree := by
      have hp0 : factorsP.prod ≠ 0 := 𝓢                     (fun h => hfac_ne0 0 h rfl)
      rw [← hu₀, natDegree_mul hp0 u₀.ne_zero, hu₀_degX, add_zero]
    exact (h1.trans_eq (h2.trans h3)).trans_lt hP_degX
  have hF_degY_sum : ∑ f ∈ F, degInner f < J := by
    have h1 := hsum_toFinset factorsP degInner
    have h2 : (factorsP.map degInner).sum = degInner factorsP.prod :=
      (degInner_multiset_prod hfac_ne0).symm
    have h3 : degInner factorsP.prod = degInner P := by
      have hp0 : factorsP.prod ≠ 0 := 𝓢                     (fun h => hfac_ne0 0 h rfl)
      have hu₀_degY : degInner (u₀ : (ℚ[X])[X]) = 0 := by rw [← hc₀, ← hq₀, degInner_CC]
      rw [← hu₀, degInner_mul_eq hp0 u₀.ne_zero, hu₀_degY, add_zero]
    exact (h1.trans_eq (h2.trans h3)).trans_lt hP_degY
  let G : Finset (ℕ × ℕ) := 𝒥            R1 ×ˢ 𝒥            S1
  let Z : (ℚ[X])[X] → Finset (ℕ × ℕ) := fun f =>
    G.filter fun rs => f.evalEval (u ^ rs.1 * v ^ rs.2) ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = 0
  have hG_sub : G ⊆ F.biUnion Z := by
    intro rs hrs
    have hrs' := 𝒳.mp                  hrs
    have hvan_rs : P.evalEval (u ^ rs.1 * v ^ rs.2) ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = 0 := by
      rw [hPeval]
      exact hvan rs.1 (𝒪.mp                hrs'.1) rs.2 (𝒪.mp                hrs'.2)
    rw [← hu₀, evalEval_mul] at hvan_rs
    have hu₀_eval : (u₀ : (ℚ[X])[X]).evalEval (u ^ rs.1 * v ^ rs.2) ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = q₀ := by
      rw [← hc₀, ← hq₀, evalEval_CC]
    rw [hu₀_eval] at hvan_rs
    have hprod0 : factorsP.prod.evalEval (u ^ rs.1 * v ^ rs.2) ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = 0 :=
      (mul_eq_zero.mp hvan_rs).resolve_right hq₀_ne
    rw [evalEval_multiset_prod, 𝕎                        , 𝕏               ] at hprod0
    obtain ⟨f, hfF, hfev⟩ := hprod0
    exact 𝔂.mpr                  ⟨f, 𝒷.mpr                     hfF, 𝒱.mpr                 ⟨hrs, hfev⟩⟩
  have hG_card : G.card ≤ ∑ f ∈ F, (Z f).card :=
    (𝓗                   hG_sub).trans 𝓶                     
  let FX := F.filter fun f => degInner f = 0
  let FYM := F.filter fun f => ¬ degInner f = 0
  let FY := FYM.filter fun f => f.natDegree = 0
  let FM := FYM.filter fun f => ¬ f.natDegree = 0
  have hF_part : ∑ f ∈ F, (Z f).card =
      (∑ f ∈ FX, (Z f).card) + ((∑ f ∈ FY, (Z f).card) + (∑ f ∈ FM, (Z f).card)) := by
    rw [← 𝓽                                    F (fun f => degInner f = 0) (fun f => (Z f).card),
      ← 𝓽                                    FYM (fun f => f.natDegree = 0) (fun f => (Z f).card)]
  have hFX_le : ∑ f ∈ FX, (Z f).card ≤ I * (R1 / m.natAbs) + I := by
    have hterm : ∀ f ∈ FX, (Z f).card ≤ f.natDegree * (R1 / m.natAbs + 1) := by
      intro f hf
      have hfF : f ∈ F := (𝒱.mp                 hf).1
      have hfi : degInner f = 0 := (𝒱.mp                 hf).2
      have hf0 : f ≠ 0 := hfac_ne0 f (𝒷.mp                     hfF)
      have heqZ : Z f = G.filter fun rs : ℕ × ℕ => f.evalEval 1 ((rs.1 : ℚ) + (rs.2 : ℚ) * m) = 0 := by
        ext rs
        simp only [Z, 𝒱                , and_congr_right_iff]
        intro _
        have hf_eq : f = (f.map (evalRingHom 1)).map C := by
          ext i j
          simp only [coeff_map, coe_evalRingHom]
          have hdeg0 : (f.coeff i).natDegree = 0 := by
            have := coeff_natDegree_le_degInner f i
            omega
          obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hdeg0
          rw [← hq, eval_C]
        conv_lhs => rw [hf_eq, evalEval_map_C]
        conv_rhs => rw [hf_eq, evalEval_map_C]
      rw [heqZ]
      exact card_eval_root_X_only hf0 hfi hm R1 S1
    calc ∑ f ∈ FX, (Z f).card
        ≤ ∑ f ∈ FX, f.natDegree * (R1 / m.natAbs + 1) := 𝓍                 hterm
      _ = (∑ f ∈ FX, f.natDegree) * (R1 / m.natAbs + 1) := by rw [𝕠             ]
      _ ≤ I * (R1 / m.natAbs + 1) :=
          𝔁                    _ ((𝓏                           (𝒽                    _ _)).trans hF_degX_sum.le)
      _ = I * (R1 / m.natAbs) + I := by ring
  have hFX_64 : 64 * ∑ f ∈ FX, (Z f).card ≤ 17 * (R1 * S1) := by
    have hm_pos : 0 < m.natAbs := 𝓆.mpr              hm.ne'
    have h4 : 4 * (I * (R1 / m.natAbs)) ≤ R1 * S1 := by
      refine Nat.le_of_mul_le_mul_right ?_ hm_pos
      calc 4 * (I * (R1 / m.natAbs)) * m.natAbs
          = (4 * I) * ((R1 / m.natAbs) * m.natAbs) := by ring
        _ ≤ (S1 * m.natAbs) * R1 := 𝓊              hSm (Nat.div_mul_le_self R1 m.natAbs)
        _ = R1 * S1 * m.natAbs := by ring
    have hI64 : 64 * I ≤ R1 * S1 := by
      calc 64 * I = 64 * I * 1 := by ring
        _ ≤ 64 * I * J := 𝓚                   _ hJ
        _ ≤ R1 * S1 := hRS
    omega
  have hFY_le : ∑ f ∈ FY, (Z f).card ≤ J := by
    have hterm : ∀ f ∈ FY, (Z f).card ≤ degInner f := by
      intro f hf
      have hf1 := 𝒱.mp                 hf
      have hfF : f ∈ F := (𝒱.mp                 hf1.1).1
      have hfd0 : f.natDegree = 0 := hf1.2
      have hf0 : f ≠ 0 := hfac_ne0 f (𝒷.mp                     hfF)
      obtain ⟨q, hfq⟩ := natDegree_eq_zero.mp hfd0
      have hq0 : q ≠ 0 := by rintro rfl; simp at hfq; exact hf0 hfq.symm
      have hqdeg : q.natDegree = degInner f := by rw [← hfq, degInner_C]
      have hinj : 𝔳         (fun rs : ℕ × ℕ => u ^ rs.1 * v ^ rs.2) (Z f) :=
        fun p₁ _ p₂ _ h => hind_nat p₁ p₂ h
      have hmaps : ∀ rs ∈ Z f, u ^ rs.1 * v ^ rs.2 ∈ q.roots.toFinset := by
        intro rs hrs
        have hev := (𝒱.mp                 hrs).2
        rw [← hfq, evalEval_C] at hev
        exact 𝒷.mpr                     ((mem_roots hq0).mpr hev)
      calc (Z f).card ≤ q.roots.toFinset.card := 𝓪                            _ hmaps hinj
        _ ≤ q.natDegree := (𝓮                         _).trans (𝓱                      q)
        _ = degInner f := hqdeg
    exact (𝓍                 hterm).trans
      ((𝓏                           ((𝒽                    _ _).trans (𝒽                    _ _))).trans hF_degY_sum.le)
  have hFY_64 : 64 * ∑ f ∈ FY, (Z f).card ≤ 4 * (R1 * S1) := by
    have h1 : J ≤ 16 * J := by omega
    have h2 : 16 * J ≤ S1 := hSJ
    have h3 : S1 ≤ R1 * S1 := 𝓺                      S1 hR1
    omega
  have hFM_sq : ∀ f ∈ FM, (Z f).card ^ 2 ≤ 16 * R1 * S1 * f.natDegree * degInner f := by
    intro f hf
    have hf1 := 𝒱.mp                 hf
    have hf2 := 𝒱.mp                 hf1.1
    have hfF : f ∈ F := hf2.1
    have hirr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor f (𝒷.mp                     hfF)
    have hfdeg : 1 ≤ f.natDegree := 𝔈                  hf1.2
    have hfinner : 1 ≤ degInner f := 𝔈                  hf2.2
    exact card_Z_FM_sq hu hv hind hind_nat hR1 hS1 hirr hfdeg hfinner
      (𝒽                    _ G) (fun rs hrs => (𝒱.mp                 hrs).2)
  set fmSum := ∑ f ∈ FM, (Z f).card
  have hFM_cs : 2 * fmSum ≤ R1 * S1 := by
    have hcs := 𝕞                                         FM
      (r := fun f => ((Z f).card : ℤ))
      (f := fun f => (4 * R1 * f.natDegree : ℤ))
      (g := fun f => (4 * S1 * degInner f : ℤ))
      (fun _ _ => 𝓥              (𝓥              (by norm_num) (𝓇                  _)) (𝓇                  _))
      (fun _ _ => 𝓥              (𝓥              (by norm_num) (𝓇                  _)) (𝓇                  _))
      (fun f hf => by
        have h := hFM_sq f hf
        have hz : ((Z f).card : ℤ) ^ 2 ≤ (16 * R1 * S1 * f.natDegree * degInner f : ℤ) := by
          exact_mod_cast h
        linarith)
    have hsumX : (∑ f ∈ FM, (4 * R1 * f.natDegree : ℤ)) ≤ (4 * R1 * I : ℤ) := by
      rw [← 𝓐             ]
      have hle : ∑ f ∈ FM, f.natDegree ≤ I :=
        ((𝓏                           ((𝒽                    _ _).trans (𝒽                    _ _))).trans hF_degX_sum.le)
      have hlez : (∑ f ∈ FM, (f.natDegree : ℤ)) ≤ (I : ℤ) := by exact_mod_cast hle
      exact 𝓁                             hlez (by positivity)
    have hsumY : (∑ f ∈ FM, (4 * S1 * degInner f : ℤ)) ≤ (4 * S1 * J : ℤ) := by
      rw [← 𝓐             ]
      have hle : ∑ f ∈ FM, degInner f ≤ J :=
        ((𝓏                           ((𝒽                    _ _).trans (𝒽                    _ _))).trans hF_degY_sum.le)
      have hlez : (∑ f ∈ FM, (degInner f : ℤ)) ≤ (J : ℤ) := by exact_mod_cast hle
      exact 𝓁                             hlez (by positivity)
    have h64_nat : 64 * (I * J) ≤ R1 * S1 := by
      rw [← mul_assoc]; exact hRS
    have h64 : (64 : ℤ) * (I * J : ℤ) ≤ (R1 * S1 : ℤ) := by exact_mod_cast h64_nat
    have hprod_nonneg2 : 0 ≤ ∑ f ∈ FM, (4 * S1 * degInner f : ℤ) :=
      𝕟                 fun _ _ => 𝓥              (𝓥              (by norm_num) (𝓇                  _))
        (𝓇                  _)
    have hbound : (2 * (fmSum : ℤ)) ^ 2 ≤ (R1 * S1 : ℤ) ^ 2 := by
      have hnonneg1 : (0 : ℤ) ≤ (4 * R1 * I : ℤ) := by positivity
      have hfm : (fmSum : ℤ) = ∑ f ∈ FM, ((Z f).card : ℤ) := by
        dsimp [fmSum]; push_cast; rfl
      rw [hfm]
      calc (2 * (∑ f ∈ FM, ((Z f).card : ℤ))) ^ 2
          = 4 * (∑ f ∈ FM, ((Z f).card : ℤ)) ^ 2 := by ring
        _ ≤ 4 * ((∑ f ∈ FM, (4 * R1 * f.natDegree : ℤ)) * (∑ f ∈ FM, (4 * S1 * degInner f : ℤ))) :=
            𝓁                             hcs (by norm_num)
        _ ≤ 4 * ((4 * R1 * I : ℤ) * (4 * S1 * J : ℤ)) :=
            𝓁                             (Int.mul_le_mul hsumX hsumY hprod_nonneg2 hnonneg1) (by norm_num)
        _ = (R1 * S1 : ℤ) * ((64 : ℤ) * (I * J : ℤ)) := by ring
        _ ≤ (R1 * S1 : ℤ) * (R1 * S1 : ℤ) :=
            𝓁                             h64 (𝓇                  _)
        _ = (R1 * S1 : ℤ) ^ 2 := by ring
    have hbound_nat : (2 * fmSum) ^ 2 ≤ (R1 * S1) ^ 2 := by exact_mod_cast hbound
    by_contra hcon
    push Not at hcon
    have hRS_pos' : 0 < R1 * S1 := 𝓔           hR1 hS1
    have hlt2 : (R1 * S1) ^ 2 < (2 * fmSum) ^ 2 := by
      calc (R1 * S1) ^ 2 = (R1 * S1) * (R1 * S1) := sq _
        _ < (2 * fmSum) * (R1 * S1) := Nat.mul_lt_mul_of_pos_right hcon hRS_pos'
        _ ≤ (2 * fmSum) * (2 * fmSum) := 𝓚                   _ hcon.le
        _ = (2 * fmSum) ^ 2 := (sq _).symm
    exact lt_irrefl _ (hlt2.trans_le hbound_nat)
  have hFM_64 : 64 * fmSum ≤ 32 * (R1 * S1) := by omega
  have hG_eq : G.card = R1 * S1 := by simp [G]
  have hRS_pos : 0 < R1 * S1 := 𝓔           hR1 hS1
  have htot : 64 * G.card ≤ 53 * (R1 * S1) := by
    calc 64 * G.card
        ≤ 64 * ∑ f ∈ F, (Z f).card := 𝓚                   64 hG_card
      _ = 64 * ∑ f ∈ FX, (Z f).card + 64 * ∑ f ∈ FY, (Z f).card + 64 * fmSum := by
          rw [hF_part]; dsimp [fmSum]; ring
      _ ≤ 17 * (R1 * S1) + 4 * (R1 * S1) + 32 * (R1 * S1) :=
          𝓿              (𝓿              hFX_64 hFY_64) hFM_64
      _ = 53 * (R1 * S1) := by ring
  rw [hG_eq] at htot
  nlinarith

end ZeroLemmaMain

end ZeroLemma

section SiegelAndMain

open Real Finset Complex
open scoped Matrix.Norms.Elementwise

lemma exp_M_bounds {M L : ℝ} (hM : 100 ≤ M) (hL : L = 𝒞        M) :
    M + 1 ≤ L ∧ 10 ^ 5 * M ^ 4 ≤ L ∧ 24 * M ≤ 𝒞        (4 * M) ∧ 2 ≤ L := by
  have hM0 : 0 ≤ M := by linarith
  have h1 : M + 1 ≤ L := by rw [hL]; linarith [𝒸                   M]
  have h2 : 10 ^ 5 * M ^ 4 ≤ L := by
    have hpow := 𝔍                             (x := M) hM0 10
    rw [← hL] at hpow
    have hfac : (𝔄             10 : ℝ) = 3628800 := by norm_num [𝔄            ]
    rw [hfac] at hpow
    have hM6 : (100 : ℝ) ^ 6 ≤ M ^ 6 := pow_le_pow_left₀ (by norm_num) hM 6
    have hc : (10 : ℝ) ^ 5 * 3628800 ≤ M ^ 6 := by linarith
    have hmul : (10 : ℝ) ^ 5 * M ^ 4 * 3628800 ≤ M ^ 10 := by
      calc (10 : ℝ) ^ 5 * M ^ 4 * 3628800
          = ((10 : ℝ) ^ 5 * 3628800) * M ^ 4 := by ring
        _ ≤ M ^ 6 * M ^ 4 := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = M ^ 10 := by ring
    linarith
  have h3 : 24 * M ≤ 𝒞        (4 * M) := by
    have hpow2 := 𝔍                             (x := 4 * M) (show 0 ≤ 4 * M by linarith) 2
    have hfac2 : (𝔄             2 : ℝ) = 2 := by norm_num [𝔄            ]
    rw [hfac2] at hpow2
    have hsq : 24 * M ≤ (4 * M) ^ 2 / 2 := by nlinarith
    exact hsq.trans hpow2
  have h4 : 2 ≤ L := by linarith
  exact ⟨h1, h2, h3, h4⟩

lemma liouville_pow_div_lower {u v : ℚ} {m : ℤ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    {U V : ℝ} (hHu : ((u.num.natAbs + u.den : ℕ) : ℝ) ≤ U)
    (hHv : ((v.num.natAbs + v.den : ℕ) : ℝ) ≤ V)
    (hpos : 0 < |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)|) :
    1 / (2 * V * U ^ m.natAbs) ≤ |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
  set r : ℚ := u ^ m.natAbs / v
  have hr : 0 < r := div_pos (pow_pos hu _) hv
  have hm_eq : (m.natAbs : ℝ) = (m : ℝ) := by
    rw [← 𝓋               , 𝓀                    hm.le]
  have hlog : 𝒜        (r : ℝ) = (m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ) := by
    have hr_cast : (r : ℝ) = (u : ℝ) ^ m.natAbs / (v : ℝ) := by
      dsimp [r]; push_cast; rfl
    rw [hr_cast, 𝕸            (pow_ne_zero _ (by exact_mod_cast hu.ne')) (by exact_mod_cast hv.ne'),
      𝔜           , hm_eq]
  have hr1 : r ≠ 1 := by
    intro h1
    rw [h1, 𝔊           , 𝓷           ] at hlog
    rw [← hlog, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hu_num : (u.num.natAbs : ℚ) = u.num := rat_num_natAbs_cast_rat hu
  have hv_num : (v.num.natAbs : ℚ) = v.num := rat_num_natAbs_cast_rat hv
  have hr_eq : r = ((u.num.natAbs ^ m.natAbs * v.den : ℕ) : ℚ) /
      ((u.den ^ m.natAbs * v.num.natAbs : ℕ) : ℚ) := by
    dsimp [r]
    conv_lhs => rw [← 𝓂               u, ← 𝓂               v, ← hu_num, ← hv_num]
    push_cast
    rw [div_pow]
    have h1 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
    have h2 : (v.num.natAbs : ℚ) ≠ 0 := by
      exact_mod_cast (𝓆.mpr              (𝓲.mpr           hv).ne').ne'
    have h3 : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
    field_simp
  have hupos : 0 < u.num.natAbs := 𝓆.mpr              (𝓲.mpr           hu).ne'
  have hvpos : 0 < v.num.natAbs := 𝓆.mpr              (𝓲.mpr           hv).ne'
  have hp_pos : 0 < u.num.natAbs ^ m.natAbs * v.den := 𝓔           (pow_pos hupos _) v.pos
  have hq_pos : 0 < u.den ^ m.natAbs * v.num.natAbs := 𝓔           (pow_pos u.pos _) hvpos
  obtain ⟨hnum_le, hden_le⟩ := rat_div_height_le hp_pos hq_pos
  rw [← hr_eq] at hnum_le hden_le
  have hU0 : 0 ≤ U := le_trans (𝒯               _) hHu
  have hV0 : 0 ≤ V := le_trans (𝒯               _) hHv
  have huA : (u.num.natAbs : ℝ) ≤ U := by
    have : (u.num.natAbs : ℝ) ≤ ((u.num.natAbs + u.den : ℕ) : ℝ) := by
      exact_mod_cast 𝓘                _ _
    exact this.trans hHu
  have huB : (u.den : ℝ) ≤ U := by
    have : (u.den : ℝ) ≤ ((u.num.natAbs + u.den : ℕ) : ℝ) := by
      exact_mod_cast 𝓬               _ _
    exact this.trans hHu
  have hvA : (v.num.natAbs : ℝ) ≤ V := by
    have : (v.num.natAbs : ℝ) ≤ ((v.num.natAbs + v.den : ℕ) : ℝ) := by
      exact_mod_cast 𝓘                _ _
    exact this.trans hHv
  have hvB : (v.den : ℝ) ≤ V := by
    have : (v.den : ℝ) ≤ ((v.num.natAbs + v.den : ℕ) : ℝ) := by
      exact_mod_cast 𝓬               _ _
    exact this.trans hHv
  have hht_pos : (0 : ℝ) < ((r.num.natAbs + r.den : ℕ) : ℝ) := by
    exact_mod_cast 𝓒                 r.num.natAbs r.pos
  have hht_le : ((r.num.natAbs + r.den : ℕ) : ℝ) ≤ 2 * V * U ^ m.natAbs := by
    have h1 : (r.num.natAbs : ℝ) ≤ U ^ m.natAbs * V := by
      have : (r.num.natAbs : ℝ) ≤ ((u.num.natAbs ^ m.natAbs * v.den : ℕ) : ℝ) := by
        exact_mod_cast hnum_le
      push_cast at this
      exact this.trans (mul_le_mul (pow_le_pow_left₀ (𝒯               _) huA _) hvB
        (𝒯               _) (pow_nonneg hU0 _))
    have h2 : (r.den : ℝ) ≤ U ^ m.natAbs * V := by
      have : (r.den : ℝ) ≤ ((u.den ^ m.natAbs * v.num.natAbs : ℕ) : ℝ) := by
        exact_mod_cast hden_le
      push_cast at this
      exact this.trans (mul_le_mul (pow_le_pow_left₀ (𝒯               _) huB _) hvA
        (𝒯               _) (pow_nonneg hU0 _))
    push_cast
    linarith
  have hlog_ge := abs_log_rat_ge_of_ne_one hr hr1
  rw [hlog] at hlog_ge
  exact (one_div_le_one_div_of_le hht_pos hht_le).trans hlog_ge

lemma small_S_case {D S z : ℝ} {u v : ℚ} {m : ℤ}
    (hD : 𝒜        (2 * 𝒞        (𝒞        100) *
      ((𝒞        100) ^ 16) ^ 𝓾        ((𝒞        100) ^ 16)) / 3 + 1 ≤ D)
    (hDpos : 0 < D)
    (hS27 : 27 < S) (hS_le : S ≤ 𝒞        (𝒞        100))
    (_hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (hHu : ((u.num.natAbs + u.den : ℕ) : ℝ) ≤ (𝒜        S) ^ 16)
    (hHv : ((v.num.natAbs + v.den : ℕ) : ℝ) ≤ S)
    (hmu : |(m : ℝ)| ≤ (𝒜        S) ^ 16)
    (hpos : 0 < |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)|) :
    𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z)) ≤
      |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
  set L0 := 𝒞        100
  set S0 := 𝒞        L0
  set B0 := 2 * S0 * (L0 ^ 16) ^ 𝓾        (L0 ^ 16)
  have hB0_pos : 0 < B0 := by positivity
  have hexp3 : 𝒞        3 < 27 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, 𝒲               ]
    calc (𝒞        1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ 𝓧                     (𝒩            1).le (by norm_num)
      _ = 27 := by norm_num
  have hS3 : 𝒞        3 < S := hexp3.trans hS27
  have hL3 : 3 < 𝒜        S := by
    have h := 𝓜               (𝒩            3) hS3
    rwa [𝓣           ] at h
  have hMe : 𝒞        1 < 𝒜        S := 𝓧.trans                     hL3
  have hM1 : 1 < 𝒜        (𝒜        S) := by
    have h := 𝓜               (𝒩            1) hMe
    rwa [𝓣           ] at h
  have hMz : 1 ≤ (𝒜        (𝒜        S)) ^ (4 - 4 * z) :=
    𝓃                hM1.le (by linarith)
  have h3le : 3 ≤ 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z) := by
    nlinarith
  have hD3 : 𝒜        B0 ≤ 3 * D := by linarith
  have hexp_le : 𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z)) ≤
      1 / B0 := by
    have h1 : 𝒜        B0 ≤ D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z) := by
      have := mul_le_mul_of_nonneg_left h3le hDpos.le
      linarith
    have h2 : 𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z)) ≤
        𝒞        (-𝒜        B0) := 𝒬.mpr               (by linarith)
    rwa [𝓖           , 𝒾            hB0_pos, ← one_div] at h2
  have hL_le : 𝒜        S ≤ L0 := by
    have h := 𝔏               (by linarith) hS_le
    rwa [𝓣           ] at h
  have hL16 : (𝒜        S) ^ 16 ≤ L0 ^ 16 :=
    pow_le_pow_left₀ (by linarith) hL_le 16
  have hm_le_ceil : m.natAbs ≤ 𝓾        (L0 ^ 16) := by
    have hmR : (m.natAbs : ℝ) ≤ L0 ^ 16 := by
      have : (m.natAbs : ℝ) = |(m : ℝ)| := by
        rw [abs_of_pos (by exact_mod_cast hm), ← 𝓋               , 𝓀                    hm.le]
      rw [this]
      exact hmu.trans hL16
    exact_mod_cast hmR.trans (𝔦           _)
  have hpow_le : (L0 ^ 16) ^ m.natAbs ≤ (L0 ^ 16) ^ 𝓾        (L0 ^ 16) :=
    pow_le_pow_right₀ (by have : 1 ≤ L0 := 𝓫               (by norm_num); exact one_le_pow₀ this)
      hm_le_ceil
  have hliou := liouville_pow_div_lower hu hv hm (hHu.trans hL16) (hHv.trans hS_le) hpos
  have hB0_ge : 1 / B0 ≤ 1 / (2 * S0 * (L0 ^ 16) ^ m.natAbs) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact hexp_le.trans (hB0_ge.trans hliou)

lemma neg_DLM_le_neg_L {D L M z : ℝ} (hL : 0 < L) (hD : 1 ≤ D) (hM1 : 1 ≤ M)
    (hz1 : z ≤ 1) : -D * L * M ^ (4 - 4 * z) ≤ -L := by
  have hMz4 : 1 ≤ M ^ (4 - 4 * z) := 𝓃                hM1 (by linarith)
  have h1 : L ≤ D * L := le_mul_of_one_le_left hL.le hD
  have h2 : D * L ≤ D * L * M ^ (4 - 4 * z) :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) hL.le) hMz4
  linarith

lemma case_one_small_m {D S z : ℝ} {u v : ℚ} {m : ℤ}
    (hM100 : 100 ≤ 𝒜        (𝒜        S)) (hSpos : 0 < S) (hLpos_in : 0 < 𝒜        S)
    (_hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hD : 10 ^ 15 ≤ D) (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (hHu : ((u.num.natAbs + u.den : ℕ) : ℝ) ≤ (𝒜        S) ^ 16)
    (hHv : ((v.num.natAbs + v.den : ℕ) : ℝ) ≤ S)
    (hm_le : (m : ℝ) ≤ 10 ^ 7 * 𝒜        S * (𝒜        (𝒜        S)) ^ (3 - 4 * z))
    (hpos : 0 < |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)|) :
    𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z)) ≤
      |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
  set L := 𝒜        S
  set M := 𝒜        L
  have hMpos : 0 < M := by linarith
  have hLpos : 0 < L := hLpos_in
  have hL_eq : L = 𝒞        M := (𝒾            hLpos).symm
  obtain ⟨hML, _, _, h2L⟩ := exp_M_bounds hM100 hL_eq
  have hS_eq : S = 𝒞        L := (𝒾            hSpos).symm
  have hMz4 : 1 ≤ M ^ (4 - 4 * z) := 𝓃                (by linarith) (by linarith)
  have hMpow : M * M ^ (3 - 4 * z) = M ^ (4 - 4 * z) := by
    rw [show M * M ^ (3 - 4 * z) = M ^ (1 : ℝ) * M ^ (3 - 4 * z) by rw [𝒹            ],
      ← 𝒶             hMpos]
    ring_nf
  have hm_eq : (m.natAbs : ℝ) = (m : ℝ) := by
    rw [← 𝓋               , 𝓀                    hm.le]
  have hliou := liouville_pow_div_lower hu hv hm hHu hHv hpos
  have hden_le : 2 * S * (L ^ 16) ^ m.natAbs ≤ 𝒞        (D * L * M ^ (4 - 4 * z)) := by
    have h2 : (2 : ℝ) ≤ 𝒞        M := by linarith [hL_eq]
    have h16 : (L ^ 16) ^ m.natAbs = 𝒞        (16 * M * (m : ℝ)) := by
      rw [hL_eq, ← 𝒲               , ← 𝒲               , hm_eq]
      ring_nf
    calc 2 * S * (L ^ 16) ^ m.natAbs
        ≤ 𝒞        M * 𝒞        L * 𝒞        (16 * M * (m : ℝ)) := by
          rw [hS_eq, h16]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (𝒩            _).le)
            (𝒩            _).le
      _ = 𝒞        (M + L + 16 * M * (m : ℝ)) := by rw [← 𝒰           , ← 𝒰           ]
      _ ≤ 𝒞        (D * L * M ^ (4 - 4 * z)) := by
          refine 𝒬.mpr               ?_
          have h1 : M + L ≤ 2 * L * M ^ (4 - 4 * z) := by
            calc M + L ≤ 2 * L := by linarith
              _ = 2 * L * 1 := (mul_one _).symm
              _ ≤ 2 * L * M ^ (4 - 4 * z) := mul_le_mul_of_nonneg_left hMz4 (by positivity)
          have h2' : 16 * M * (m : ℝ) ≤ 16 * 10 ^ 7 * L * M ^ (4 - 4 * z) := by
            calc 16 * M * (m : ℝ)
                ≤ 16 * M * (10 ^ 7 * L * M ^ (3 - 4 * z)) :=
                  mul_le_mul_of_nonneg_left hm_le (by positivity)
              _ = 16 * 10 ^ 7 * L * (M * M ^ (3 - 4 * z)) := by ring
              _ = 16 * 10 ^ 7 * L * M ^ (4 - 4 * z) := by rw [hMpow]
          have h3 : (16 * 10 ^ 7 + 2) * L * M ^ (4 - 4 * z) ≤ D * L * M ^ (4 - 4 * z) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hLpos.le)
              (by positivity)
          linarith
  have hexp_le : 𝒞        (-D * L * M ^ (4 - 4 * z)) ≤ 1 / (2 * S * (L ^ 16) ^ m.natAbs) := by
    rw [show -D * L * M ^ (4 - 4 * z) = -(D * L * M ^ (4 - 4 * z)) by ring, 𝓖           , ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hden_le
  exact hexp_le.trans hliou

lemma wlog_pos_uv {D S z : ℝ} {u v : ℚ} {m : ℤ}
    (hM100 : 100 ≤ 𝒜        (𝒜        S)) (hSpos : 0 < S) (hLpos_in : 0 < 𝒜        S)
    (_hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hD : 10 ^ 15 ≤ D) (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (hHu : ((u.num.natAbs + u.den : ℕ) : ℝ) ≤ (𝒜        S) ^ 16)
    (hHv : ((v.num.natAbs + v.den : ℕ) : ℝ) ≤ S)
    (hpos : 0 < |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)|)
    (hcontra : |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| <
      𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z))) :
    (1 < u ∧ 1 < v) ∨ (1 < u⁻¹ ∧ 1 < v⁻¹) := by
  set L := 𝒜        S
  set M := 𝒜        L
  have hLpos : 0 < L := hLpos_in
  have hL_eq : L = 𝒞        M := (𝒾            hLpos).symm
  obtain ⟨_, hM4L, _, _⟩ := exp_M_bounds hM100 hL_eq
  have hS_eq : S = 𝒞        L := (𝒾            hSpos).symm
  have hexp_L : 𝒞        (-D * L * M ^ (4 - 4 * z)) ≤ 𝒞        (-L) :=
    𝒬.mpr               (neg_DLM_le_neg_L hLpos (by linarith) (by linarith) hz1)
  have h1S : 𝒞        (-L) = 1 / S := by rw [𝓖           , ← one_div, ← hS_eq]
  have h16M : 𝒞        (-L) ≤ 𝒞        (-16 * M) := by
    refine 𝒬.mpr               ?_
    have hM1 : 1 ≤ M := by linarith
    have hM4 : M ≤ M ^ 4 := by
      calc M = M * 1 := (mul_one _).symm
        _ ≤ M * M ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hM1) (by linarith)
        _ = M ^ 4 := by ring
    have hle : 16 * M ≤ 10 ^ 5 * M ^ 4 := by
      calc 16 * M ≤ 10 ^ 5 * M := by linarith
        _ ≤ 10 ^ 5 * M ^ 4 := mul_le_mul_of_nonneg_left hM4 (by norm_num)
    linarith
  have hL16_inv : 1 / L ^ 16 = 𝒞        (-16 * M) := by
    rw [hL_eq, ← 𝒲               , one_div, ← 𝓖           ]; ring_nf
  have hnot_u1 : u ≠ 1 := by
    intro hu1
    have hvu : v ≠ 1 := by
      intro hv1
      rw [hu1, hv1, 𝔊           , 𝓷           , mul_zero, sub_zero, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    have hlogv := abs_log_rat_ge_of_ne_one hv hvu
    have h1v : 1 / S ≤ 1 / ((v.num.natAbs + v.den : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast 𝓒                 v.num.natAbs v.pos) hHv
    rw [hu1, 𝔊           , 𝓷           , mul_zero, zero_sub, abs_neg] at hcontra
    exact lt_irrefl _ ((h1v.trans hlogv).trans_lt (hcontra.trans_le (hexp_L.trans_eq h1S)))
  have hnot_v1 : v ≠ 1 := by
    intro hv1
    have hlogu := abs_log_rat_ge_of_ne_one hu hnot_u1
    have h1u : 1 / L ^ 16 ≤ 1 / ((u.num.natAbs + u.den : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast 𝓒                 u.num.natAbs u.pos) hHu
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
    rw [hv1, 𝔊           , 𝓷           , sub_zero, abs_mul,
      abs_of_pos (by exact_mod_cast hm)] at hcontra
    have hmul : 1 / L ^ 16 ≤ (m : ℝ) * |𝒜        (u : ℝ)| := by
      calc 1 / L ^ 16 ≤ |𝒜        (u : ℝ)| := h1u.trans hlogu
        _ = 1 * |𝒜        (u : ℝ)| := (one_mul _).symm
        _ ≤ (m : ℝ) * |𝒜        (u : ℝ)| := mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
    have h_inv_le : 𝒞        (-L) ≤ 1 / L ^ 16 := h16M.trans_eq hL16_inv.symm
    exact lt_irrefl _ (hmul.trans_lt (hcontra.trans_le (hexp_L.trans h_inv_le)))
  have hlogv_ge : 1 / S ≤ |𝒜        (v : ℝ)| :=
    (one_div_le_one_div_of_le (by exact_mod_cast 𝓒                 v.num.natAbs v.pos) hHv).trans
      (abs_log_rat_ge_of_ne_one hv hnot_v1)
  have hu_cases : u < 1 ∨ 1 < u := lt_or_gt_of_ne hnot_u1
  have hv_cases : v < 1 ∨ 1 < v := lt_or_gt_of_ne hnot_v1
  have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hv_posR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rcases hu_cases with hu_lt | hu_gt <;> rcases hv_cases with hv_lt | hv_gt
  · right
    exact ⟨(one_lt_inv₀ hu).mpr hu_lt, (one_lt_inv₀ hv).mpr hv_lt⟩
  · exfalso
    have hlu : 𝒜        (u : ℝ) < 0 := 𝔹            hu_posR (by exact_mod_cast hu_lt)
    have hlv : 0 < 𝒜        (v : ℝ) := 𝓈            (by exact_mod_cast hv_gt)
    have hsum : |𝒜        (v : ℝ)| ≤ |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
      have hneg : (m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ) < 0 := by nlinarith
      rw [abs_of_pos hlv, abs_of_neg hneg]
      nlinarith
    exact lt_irrefl _ ((hlogv_ge.trans hsum).trans_lt (hcontra.trans_le (hexp_L.trans_eq h1S)))
  · exfalso
    have hlu : 0 < 𝒜        (u : ℝ) := 𝓈            (by exact_mod_cast hu_gt)
    have hlv : 𝒜        (v : ℝ) < 0 := 𝔹            hv_posR (by exact_mod_cast hv_lt)
    have hsum : |𝒜        (v : ℝ)| ≤ |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
      have hpos' : 0 < (m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ) := by nlinarith
      rw [abs_of_neg hlv, abs_of_pos hpos']
      nlinarith
    exact lt_irrefl _ ((hlogv_ge.trans hsum).trans_lt (hcontra.trans_le (hexp_L.trans_eq h1S)))
  · left
    exact ⟨hu_gt, hv_gt⟩

lemma log_u_le_of_pos {D S z : ℝ} {u v : ℚ} {m : ℤ}
    (hM100 : 100 ≤ 𝒜        (𝒜        S)) (hLpos_in : 0 < 𝒜        S)
    (_hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hD : 10 ^ 15 ≤ D) (hu : 1 < u) (hm : 0 < m)
    (hml : 2 * 𝒜        S / 𝒜        (𝒜        S) ≤ |(m : ℝ)|)
    (hlv : |𝒜        (v : ℝ)| ≤ 𝒜        S / 𝒜        (𝒜        S) *
      𝒞        (-(𝒜        (𝒜        S)) ^ z))
    (hcontra : |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| <
      𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z))) :
    𝒜        (u : ℝ) ≤ 𝒞        (-(𝒜        (𝒜        S)) ^ z) ∧
      (m : ℝ) * 𝒜        (u : ℝ) ≤ 2 * (𝒜        S / 𝒜        (𝒜        S)) *
        𝒞        (-(𝒜        (𝒜        S)) ^ z) := by
  set L := 𝒜        S
  set M := 𝒜        L
  have hMpos : 0 < M := by linarith
  have hLpos : 0 < L := hLpos_in
  have hL_eq : L = 𝒞        M := (𝒾            hLpos).symm
  obtain ⟨hML, _, _, _⟩ := exp_M_bounds hM100 hL_eq
  have hM1 : 1 ≤ M := by linarith
  have hMz_le : M ^ z ≤ M := by
    simpa [𝒹            ] using 𝒢                                hM1 hz1
  have h1LM : 1 ≤ L / M := (one_le_div hMpos).mpr (by linarith)
  have hexp_dom : 𝒞        (-D * L * M ^ (4 - 4 * z)) ≤ (L / M) * 𝒞        (-M ^ z) := by
    have h1 : 𝒞        (-D * L * M ^ (4 - 4 * z)) ≤ 𝒞        (-L) :=
      𝒬.mpr               (neg_DLM_le_neg_L hLpos (by linarith) hM1 hz1)
    have h2 : 𝒞        (-L) ≤ 𝒞        (-M ^ z) :=
      𝒬.mpr               (by linarith)
    have h3 : 𝒞        (-M ^ z) ≤ (L / M) * 𝒞        (-M ^ z) :=
      le_mul_of_one_le_left (𝒩            _).le h1LM
    exact h1.trans (h2.trans h3)
  have hmul_le : (m : ℝ) * 𝒜        (u : ℝ) ≤ 2 * (L / M) * 𝒞        (-M ^ z) := by
    have htri : (m : ℝ) * 𝒜        (u : ℝ) ≤
        |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| + |𝒜        (v : ℝ)| := by
      linarith [le_abs_self ((m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)),
        le_abs_self (𝒜        (v : ℝ))]
    linarith
  have hm_ge : 2 * L / M ≤ (m : ℝ) := by
    rwa [abs_of_pos (by exact_mod_cast hm)] at hml
  have hlu_pos : 0 < 𝒜        (u : ℝ) := 𝓈            (by exact_mod_cast hu)
  have hdiv : 𝒜        (u : ℝ) ≤ 𝒞        (-M ^ z) := by
    have h2LM_pos : 0 < 2 * L / M := by positivity
    have h1 : (2 * L / M) * 𝒜        (u : ℝ) ≤ (2 * L / M) * 𝒞        (-M ^ z) := by
      calc (2 * L / M) * 𝒜        (u : ℝ)
          ≤ (m : ℝ) * 𝒜        (u : ℝ) := mul_le_mul_of_nonneg_right hm_ge hlu_pos.le
        _ ≤ 2 * (L / M) * 𝒞        (-M ^ z) := hmul_le
        _ = (2 * L / M) * 𝒞        (-M ^ z) := by ring
    exact le_of_mul_le_mul_left h1 h2LM_pos
  exact ⟨hdiv, hmul_le⟩

lemma mult_indep_of_contra {D S z : ℝ} {u v : ℚ} {m : ℤ}
    (hM100 : 100 ≤ 𝒜        (𝒜        S)) (hLpos_in : 0 < 𝒜        S)
    (_hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hD : 10 ^ 15 ≤ D) (hu : 1 < u) (hv : 1 < v) (_hm : 0 < m)
    (hHu : ((u.num.natAbs + u.den : ℕ) : ℝ) ≤ (𝒜        S) ^ 16)
    (hpos : 0 < |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)|)
    (hcontra : |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| <
      𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z))) :
    ∀ a b : ℤ, u ^ a * v ^ b = 1 → a = 0 ∧ b = 0 := by
  intro a b hab
  by_contra hne
  set L := 𝒜        S
  set M := 𝒜        L
  have hMpos : 0 < M := by linarith
  have hLpos : 0 < L := hLpos_in
  have hL_eq : L = 𝒞        M := (𝒾            hLpos).symm
  obtain ⟨hML, hM4L, h24M, _⟩ := exp_M_bounds hM100 hL_eq
  have hlu_pos : 0 < 𝒜        (u : ℝ) := 𝓈            (by exact_mod_cast hu)
  have hlv_pos : 0 < 𝒜        (v : ℝ) := 𝓈            (by exact_mod_cast hv)
  have hu0 : u ≠ 0 := (lt_trans zero_lt_one hu).ne'
  have hv0 : v ≠ 0 := (lt_trans zero_lt_one hv).ne'
  have huR0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hu)
  have hvR0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hv)
  have hlog_rel : (a : ℝ) * 𝒜        (u : ℝ) + (b : ℝ) * 𝒜        (v : ℝ) = 0 := by
    have h1 : ((u ^ a * v ^ b : ℚ) : ℝ) = 1 := by exact_mod_cast hab
    have h2 : (u : ℝ) ^ a * (v : ℝ) ^ b = 1 := by
      push_cast at h1; exact h1
    have h3 := congrArg 𝒜        h2
    rw [𝕷            (zpow_ne_zero _ huR0.ne') (zpow_ne_zero _ hvR0.ne'),
      𝔙            , 𝔙            , 𝓷           ] at h3
    exact h3
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, 𝓳            , zero_mul, zero_add] at hlog_rel
    have hb0 : b ≠ 0 := fun hb => hne ⟨ha, hb⟩
    have := (mul_eq_zero.mp hlog_rel).resolve_right hlv_pos.ne'
    exact hb0 (by exact_mod_cast this)
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, 𝓳            , zero_mul, add_zero] at hlog_rel
    have := (mul_eq_zero.mp hlog_rel).resolve_right hlu_pos.ne'
    exact ha0 (by exact_mod_cast this)
  let g : ℕ := Nat.gcd a.natAbs b.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b.natAbs (𝓆.mpr              ha0)
  let a' : ℤ := a / (g : ℤ)
  let b' : ℤ := b / (g : ℤ)
  have hdvd_a : (g : ℤ) ∣ a := 𝔶.mpr               (Nat.gcd_dvd_left _ _)
  have hdvd_b : (g : ℤ) ∣ b := 𝔶.mpr               (Nat.gcd_dvd_right _ _)
  have ha_eq : a' * (g : ℤ) = a := 𝔭                   hdvd_a
  have hb_eq : b' * (g : ℤ) = b := 𝔭                   hdvd_b
  have ha'_abs : a'.natAbs = a.natAbs / g := by
    have h1 : a'.natAbs * g = a.natAbs := by
      calc a'.natAbs * g = (a' * (g : ℤ)).natAbs := by rw [𝔖             , 𝔉                 ]
        _ = a.natAbs := by rw [ha_eq]
    exact 𝔚                         hg_pos.ne' h1
  have hb'_abs : b'.natAbs = b.natAbs / g := by
    have h1 : b'.natAbs * g = b.natAbs := by
      calc b'.natAbs * g = (b' * (g : ℤ)).natAbs := by rw [𝔖             , 𝔉                 ]
        _ = b.natAbs := by rw [hb_eq]
    exact 𝔚                         hg_pos.ne' h1
  have hcop : Nat.Coprime b'.natAbs a'.natAbs := by
    rw [ha'_abs, hb'_abs]
    exact (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  obtain ⟨p, hp, hvp_ne, hvp_le⟩ := exists_prime_padicValRat_ne_zero hu
  have : Fact p.Prime := ⟨hp⟩
  have hpadic : a * padicValRat p u + b * padicValRat p v = 0 := by
    have h1 := congrArg (padicValRat p) hab
    rw [padicValRat.mul (zpow_ne_zero _ hu0) (zpow_ne_zero _ hv0),
      padicValRat.zpow, padicValRat.zpow, padicValRat.one] at h1
    exact h1
  have hpadic' : a' * padicValRat p u = (-b') * padicValRat p v := by
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have h1 : (g : ℤ) * (a' * padicValRat p u + b' * padicValRat p v) = 0 := by
      calc (g : ℤ) * (a' * padicValRat p u + b' * padicValRat p v)
          = (a' * g) * padicValRat p u + (b' * g) * padicValRat p v := by ring
        _ = a * padicValRat p u + b * padicValRat p v := by rw [ha_eq, hb_eq]
        _ = 0 := hpadic
    have h2 := (mul_eq_zero.mp h1).resolve_left hg0
    linarith
  have hdvd_vp : b'.natAbs ∣ (padicValRat p u).natAbs := by
    have hnat : a'.natAbs * (padicValRat p u).natAbs = b'.natAbs * (padicValRat p v).natAbs := by
      have := congrArg Int.natAbs hpadic'
      simpa [𝔖             , Int.natAbs_neg] using this
    exact hcop.dvd_of_dvd_mul_left ⟨(padicValRat p v).natAbs, hnat⟩
  have hvp_abs_pos : 0 < (padicValRat p u).natAbs := 𝓆.mpr              hvp_ne
  have hb'_le_vp : (b'.natAbs : ℝ) ≤ (padicValRat p u).natAbs := by
    exact_mod_cast 𝔃             hvp_abs_pos hdvd_vp
  have hb'_lt : (b'.natAbs : ℝ) ≤ 24 * M := by
    have hlogH : 𝒜        ((u.num.natAbs + u.den : ℕ) : ℝ) ≤ 16 * M := by
      have h1 := 𝔏               (by exact_mod_cast 𝓒                 u.num.natAbs u.pos) hHu
      rw [𝔜           , show 𝒜        L = M from rfl,
        show ((16 : ℕ) : ℝ) * M = 16 * M by norm_num] at h1
      exact h1
    have hl2 : (0.69 : ℝ) < 𝒜        2 := lt_trans (by norm_num) 𝕶                 
    calc (b'.natAbs : ℝ) ≤ ((padicValRat p u).natAbs : ℝ) := hb'_le_vp
      _ ≤ 𝒜        ((u.num.natAbs + u.den : ℕ) : ℝ) / 𝒜        2 := hvp_le
      _ ≤ (16 * M) / 𝒜        2 := div_le_div_of_nonneg_right hlogH (by linarith)
      _ ≤ (16 * M) / 0.69 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hl2.le
      _ = (16 / 0.69) * M := by ring
      _ ≤ 24 * M := mul_le_mul_of_nonneg_right (by norm_num) hMpos.le
  have hb'_ne : b' ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hb_eq
    exact hb0 hb_eq.symm
  have hlog'_rel : (a' : ℝ) * 𝒜        (u : ℝ) + (b' : ℝ) * 𝒜        (v : ℝ) = 0 := by
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have h1 : (g : ℝ) * ((a' : ℝ) * 𝒜        (u : ℝ) + (b' : ℝ) * 𝒜        (v : ℝ)) = 0 := by
      calc (g : ℝ) * ((a' : ℝ) * 𝒜        (u : ℝ) + (b' : ℝ) * 𝒜        (v : ℝ))
          = ((a' * (g : ℤ) : ℤ) : ℝ) * 𝒜        (u : ℝ) +
            ((b' * (g : ℤ) : ℤ) : ℝ) * 𝒜        (v : ℝ) := by push_cast; ring
        _ = (a : ℝ) * 𝒜        (u : ℝ) + (b : ℝ) * 𝒜        (v : ℝ) := by rw [ha_eq, hb_eq]
        _ = 0 := hlog_rel
    exact (mul_eq_zero.mp h1).resolve_left hgR
  have hlam_eq : (b' : ℝ) * ((m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)) =
      ((m * b' + a' : ℤ) : ℝ) * 𝒜        (u : ℝ) := by
    push_cast
    linarith
  have hmb_ne : m * b' + a' ≠ 0 := by
    intro h0
    rw [h0, 𝓳            , zero_mul] at hlam_eq
    rcases mul_eq_zero.mp hlam_eq with h1 | h2
    · exact hb'_ne (by exact_mod_cast h1)
    · rw [h2, abs_zero] at hpos; exact lt_irrefl 0 hpos
  have hmb_ge : (1 : ℝ) ≤ |((m * b' + a' : ℤ) : ℝ)| := by
    exact_mod_cast 𝔀              hmb_ne
  have hlogu_ge : 1 / L ^ 16 ≤ 𝒜        (u : ℝ) := by
    have h1 := abs_log_rat_ge_of_ne_one (lt_trans zero_lt_one hu) (ne_of_gt hu)
    rw [abs_of_pos hlu_pos] at h1
    exact (one_div_le_one_div_of_le
      (by exact_mod_cast 𝓒                 u.num.natAbs u.pos) hHu).trans h1
  have hb'_absR : |(b' : ℝ)| = (b'.natAbs : ℝ) := by
    rw [← 𝕂           , ← Int.natCast_natAbs, 𝓋               ]
  have hlam_low : 1 / (24 * M * L ^ 16) ≤ |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
    have hbpos : (0 : ℝ) < |(b' : ℝ)| := abs_pos.mpr (by exact_mod_cast hb'_ne)
    have hmul_ge : (1 : ℝ) / L ^ 16 ≤ |(b' : ℝ)| * |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
      rw [← abs_mul, hlam_eq, abs_mul, abs_of_pos hlu_pos]
      calc 1 / L ^ 16 = 1 * (1 / L ^ 16) := (one_mul _).symm
        _ ≤ |((m * b' + a' : ℤ) : ℝ)| * 𝒜        (u : ℝ) :=
            mul_le_mul hmb_ge hlogu_ge (by positivity) (by positivity)
    calc 1 / (24 * M * L ^ 16)
        = (1 / L ^ 16) / (24 * M) := by ring
      _ ≤ (1 / L ^ 16) / |(b' : ℝ)| := by
          refine div_le_div_of_nonneg_left (by positivity) hbpos ?_
          rw [hb'_absR]; exact hb'_lt
      _ ≤ |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
          rwa [div_le_iff₀' hbpos]
  have h20M : 𝒞        (-L) ≤ 1 / (24 * M * L ^ 16) := by
    rw [𝓖           , ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h24L : 24 * M * L ^ 16 ≤ 𝒞        (20 * M) := by
      calc 24 * M * L ^ 16 ≤ 𝒞        (4 * M) * (𝒞        M) ^ 16 := by
            rw [← hL_eq]; exact mul_le_mul_of_nonneg_right h24M (by positivity)
        _ = 𝒞        (20 * M) := by
            rw [← 𝒲               , ← 𝒰           ]; ring_nf
    have h20L : 20 * M ≤ L := by
      have hM1 : 1 ≤ M := by linarith
      have hM4 : M ≤ M ^ 4 := by
        calc M = M * 1 := (mul_one _).symm
          _ ≤ M * M ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hM1) hMpos.le
          _ = M ^ 4 := by ring
      have hle : 20 * M ≤ 10 ^ 5 * M ^ 4 := by
        calc 20 * M ≤ 10 ^ 5 * M := by linarith
          _ ≤ 10 ^ 5 * M ^ 4 := mul_le_mul_of_nonneg_left hM4 (by norm_num)
      exact hle.trans hM4L
    exact h24L.trans (𝒬.mpr               h20L)
  have hexp_L : 𝒞        (-D * L * M ^ (4 - 4 * z)) ≤ 𝒞        (-L) :=
    𝒬.mpr               (neg_DLM_le_neg_L hLpos (by linarith) (by linarith) hz1)
  linarith

lemma abs_F_sub_Q_le {I J R1 S1 : ℕ} {p : ℕ → ℕ → ℤ} {u v : ℚ} {m : ℤ}
    (hu : 1 < u) (hv : 1 < v) (hm : 0 < m)
    {L ρ Pmax : ℝ} (hPmax : ∀ i < I, ∀ j < J, |(p i j : ℝ)| ≤ Pmax)
    (hPmax0 : 0 ≤ Pmax)
    (hρ : ∀ r < R1, ∀ s < S1, (r : ℝ) + (s : ℝ) * m ≤ ρ) (hρ0 : 1 ≤ ρ)
    (hlu0 : 0 ≤ 𝒜        (u : ℝ)) (hmlu0 : 0 ≤ (m : ℝ) * 𝒜        (u : ℝ))
    (hlv0 : 0 ≤ 𝒜        (v : ℝ))
    (hmlu_le : (m : ℝ) * 𝒜        (u : ℝ) ≤ 2 * L) (hlv_le : 𝒜        (v : ℝ) ≤ L)
    (hlu_le : 𝒜        (u : ℝ) ≤ 1)
    {r s : ℕ} (hr : r < R1) (hs : s < S1) :
    ‖(∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J, (p i j : ℂ) *
        (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ) ^ i *
        𝓹           ((j : ℂ) * (𝒜        (u : ℝ) : ℂ) * (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ))) -
      (((∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J, (p i j : ℚ) *
        ((r : ℚ) + (s : ℚ) * m) ^ i * u ^ (j * r) * v ^ (j * s) : ℚ) : ℝ) : ℂ)‖ ≤
      (I : ℝ) * (J : ℝ) * Pmax * ρ ^ I * ((J : ℝ) * (S1 : ℝ)) *
        |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| *
        𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hu)
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hv)
  have hQcast : (((∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J, (p i j : ℚ) *
      ((r : ℚ) + (s : ℚ) * m) ^ i * u ^ (j * r) * v ^ (j * s) : ℚ) : ℝ) : ℂ) =
      ∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J, (p i j : ℂ) *
        (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ) ^ i *
        ((𝒞        ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) +
          (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)) : ℝ) : ℂ) := by
    push_cast
    refine 𝒻                rfl fun i _ => 𝒻                rfl fun j _ => ?_
    have hpow_uv : (((u : ℝ) ^ (j * r) * (v : ℝ) ^ (j * s) : ℝ) : ℂ) =
        ((𝒞        ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) +
          (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)) : ℝ) : ℂ) := by
      congr 1
      rw [𝒰           , show (j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) =
        ((j * r : ℕ) : ℝ) * 𝒜        (u : ℝ) by push_cast; ring,
        show (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ) =
          ((j * s : ℕ) : ℝ) * 𝒜        (v : ℝ) by push_cast; ring,
        𝒲               , 𝒲               , 𝒾            huR, 𝒾            hvR]
    push_cast at hpow_uv ⊢
    rw [mul_assoc, hpow_uv]
  rw [hQcast, ← 𝔛                     ]
  refine (norm_sum_le _ _).trans ?_
  have hL0 : 0 ≤ L := by
    have := hlv0.trans hlv_le; exact this
  set E := (J : ℝ) * Pmax * ρ ^ I * ((J : ℝ) * (S1 : ℝ)) *
    |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| *
    𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L)
  have hE0 : 0 ≤ E := by positivity
  refine (𝓉                        _ _ E fun i hi => ?_).trans_eq (by
    rw [𝓎                , nsmul_eq_mul]; simp only [E]; ring)
  rw [← 𝔛                     ]
  refine (norm_sum_le _ _).trans ?_
  set Ej := Pmax * ρ ^ I * ((J : ℝ) * (S1 : ℝ)) *
    |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| *
    𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L)
  refine (𝓉                        _ _ Ej fun j hj => ?_).trans_eq (by
    rw [𝓎                , nsmul_eq_mul]; simp only [E, Ej]; ring)
  have hiI : i < I := 𝒪.mp                hi
  have hjJ : j < J := 𝒪.mp                hj
  have hterm_eq : (p i j : ℂ) * (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ) ^ i *
      𝓹           ((j : ℂ) * (𝒜        (u : ℝ) : ℂ) * (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ)) -
      (p i j : ℂ) * (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ) ^ i *
      ((𝒞        ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) +
        (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)) : ℝ) : ℂ) =
      (p i j : ℂ) * (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ) ^ i *
      ((𝒞        ((j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m)) -
        𝒞        ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) +
          (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)) : ℝ) : ℂ) := by
    have hexpC : 𝓹           ((j : ℂ) * (𝒜        (u : ℝ) : ℂ) * (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ)) =
        ((𝒞        ((j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m)) : ℝ) : ℂ) := by
      rw [show (j : ℂ) * (𝒜        (u : ℝ) : ℂ) * (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ) =
        (((j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m) : ℝ) : ℂ) by push_cast; rfl,
        ← 𝕖                 ]
    rw [hexpC]
    push_cast
    ring
  rw [hterm_eq, norm_mul, norm_mul, norm_pow]
  have hp_bd : ‖(p i j : ℂ)‖ ≤ Pmax := by
    rw [show (p i j : ℂ) = (((p i j : ℝ) : ℂ)) by push_cast; rfl, 𝒿                , 𝓅               ]
    exact hPmax i hiI j hjJ
  have hw_nn : (0 : ℝ) ≤ (r : ℝ) + (s : ℝ) * m := by positivity
  have hw_bd : ‖(((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ)‖ ^ i ≤ ρ ^ I := by
    rw [𝒿                , 𝓅               , abs_of_nonneg hw_nn]
    exact (pow_le_pow_left₀ hw_nn (hρ r hr s hs) i).trans (pow_le_pow_right₀ hρ0 hiI.le)
  have hexp_diff : ‖((𝒞        ((j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m)) -
      𝒞        ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) +
        (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)) : ℝ) : ℂ)‖ ≤
      ((J : ℝ) * (S1 : ℝ)) * |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| *
        𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L) := by
    rw [𝒿                , 𝓅               ]
    have hdiff := abs_exp_sub_exp_le
      ((j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m))
      ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) + (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ))
    have hxy : |(j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m) -
        ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) + (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ))| ≤
        (J : ℝ) * (S1 : ℝ) * |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| := by
      have heq : (j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m) -
          ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) + (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)) =
          ((j : ℝ) * (s : ℝ)) * ((m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      have hj_le : (j : ℝ) ≤ J := by exact_mod_cast hjJ.le
      have hs_le : (s : ℝ) ≤ S1 := by exact_mod_cast hs.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul hj_le hs_le (by positivity) (by positivity))
        (abs_nonneg _)
    have hmax : max ((j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m))
        ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) + (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)) ≤
        (J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L := by
      have hj_le : (j : ℝ) ≤ J := by exact_mod_cast hjJ.le
      have hr_le : (r : ℝ) ≤ R1 := by exact_mod_cast hr.le
      have hs_le : (s : ℝ) ≤ S1 := by exact_mod_cast hs.le
      refine max_le ?_ ?_
      · calc (j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m)
            = (j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) + (j : ℝ) * (s : ℝ) * ((m : ℝ) * 𝒜        (u : ℝ)) := by ring
          _ ≤ (J : ℝ) * (R1 : ℝ) * 1 + (J : ℝ) * (S1 : ℝ) * (2 * L) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul hj_le hr_le (by positivity) (by positivity))
                  hlu_le hlu0 (by positivity)
              · exact mul_le_mul (mul_le_mul hj_le hs_le (by positivity) (by positivity))
                  hmlu_le hmlu0 (by positivity)
          _ = (J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L := by ring
      · calc (j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) + (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)
            ≤ (J : ℝ) * (R1 : ℝ) * 1 + (J : ℝ) * (S1 : ℝ) * L := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul hj_le hr_le (by positivity) (by positivity))
                  hlu_le hlu0 (by positivity)
              · exact mul_le_mul (mul_le_mul hj_le hs_le (by positivity) (by positivity))
                  hlv_le hlv0 (by positivity)
          _ ≤ (J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L := by
              have : 0 ≤ (J : ℝ) * (S1 : ℝ) * L := by positivity
              linarith
    exact hdiff.trans (mul_le_mul hxy (𝒬.mpr               hmax) (𝒩            _).le (by positivity))
  calc ‖(p i j : ℂ)‖ * ‖(((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ)‖ ^ i *
      ‖((𝒞        ((j : ℝ) * 𝒜        (u : ℝ) * ((r : ℝ) + (s : ℝ) * m)) -
        𝒞        ((j : ℝ) * (r : ℝ) * 𝒜        (u : ℝ) +
          (j : ℝ) * (s : ℝ) * 𝒜        (v : ℝ)) : ℝ) : ℂ)‖
      ≤ (Pmax * ρ ^ I) * (((J : ℝ) * (S1 : ℝ)) * |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| *
          𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L)) := by
        exact mul_le_mul (mul_le_mul hp_bd hw_bd (pow_nonneg (norm_nonneg _) _) hPmax0)
          hexp_diff (norm_nonneg _) (by positivity)
    _ = Ej := by simp only [Ej]; ring

set_option maxHeartbeats 800000 in
lemma analytic_extrap_contra {D S z : ℝ} {u v : ℚ} {m : ℤ}
    (hM100 : 100 ≤ 𝒜        (𝒜        S)) (hLpos_in : 0 < 𝒜        S)
    (hz1 : z ≤ 1) (hD : 10 ^ 15 ≤ D) (hu : 1 < u) (hv : 1 < v) (hm : 0 < m)
    (hm_leR : (m : ℝ) ≤ (𝒜        S) ^ 16)
    (hlv : |𝒜        (v : ℝ)| ≤ 𝒜        S / 𝒜        (𝒜        S) *
      𝒞        (-(𝒜        (𝒜        S)) ^ z))
    (hlog_u : 𝒜        (u : ℝ) ≤ 𝒞        (-(𝒜        (𝒜        S)) ^ z))
    (hmlog_u : (m : ℝ) * 𝒜        (u : ℝ) ≤ 2 * (𝒜        S / 𝒜        (𝒜        S)) *
      𝒞        (-(𝒜        (𝒜        S)) ^ z))
    (hcontra : |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| <
      𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z)))
    {I J R0 S0 R1 S1 r1 s1 : ℕ}
    (hR0_le_R1 : R0 ≤ R1) (hS0_le_S1 : S0 ≤ S1)
    (hr1 : r1 < R1) (hs1 : s1 < S1) (hR1_1 : 1 ≤ R1)
    (hR0_lt_m : R0 < m.natAbs)
    (hJ_hi : (J : ℝ) ≤ 1001 * (𝒜        (𝒜        S)) ^ (1 - z))
    (hI_hi : (I : ℝ) ≤ (3 * 10 ^ 10 + 1) * 𝒜        S * (𝒜        (𝒜        S)) ^ (2 - 3 * z))
    (hN0_lo : 9.98 * 10 ^ 12 * 𝒜        S * (𝒜        (𝒜        S)) ^ (3 - 4 * z) ≤
      ((R0 * S0 : ℕ) : ℝ))
    (hN0_hi : ((R0 * S0 : ℕ) : ℝ) ≤
      10 ^ 13 * 𝒜        S * (𝒜        (𝒜        S)) ^ (3 - 4 * z))
    (hR1_hi : (R1 : ℝ) ≤ 1.6 * 10 ^ 7 * 𝒜        S * (𝒜        (𝒜        S)) ^ (1 - 2 * z))
    (hS1_hi : (S1 : ℝ) ≤ 2 * 10 ^ 8 * (𝒜        (𝒜        S)) ^ (2 - 2 * z))
    (hR1_L2 : (R1 : ℝ) ≤ (𝒜        S) ^ 2)
    (hS1_L : (S1 : ℝ) ≤ 𝒜        S)
    (p : ℕ → ℕ → ℤ)
    (hp_bd : ∀ i < I, ∀ j < J, |(p i j : ℝ)| ≤
      𝒞        (6.1 * 10 ^ 11 * (𝒜        S * (𝒜        (𝒜        S)) ^ (3 - 3 * z))))
    (hQ_zero : ∀ r < R0, ∀ s < S0,
      (∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
        (p i j : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i * u ^ (j * r) * v ^ (j * s)) = 0)
    (hQ_low : 𝒞        (-4.7 * 10 ^ 11 * (𝒜        S * (𝒜        (𝒜        S)) ^ (3 - 3 * z))) ≤
      |((∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
        (p i j : ℚ) * ((r1 : ℚ) + (s1 : ℚ) * m) ^ i * u ^ (j * r1) * v ^ (j * s1) : ℚ) : ℝ)|) :
    False := by
  classical
  set L := 𝒜        S
  set M := 𝒜        L
  set Λ := |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)|
  have hMpos : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hLpos : 0 < L := hLpos_in
  have hL_eq : L = 𝒞        M := (𝒾            hLpos).symm
  obtain ⟨_, _, _, h2L⟩ := exp_M_bounds hM100 hL_eq
  have hlu_pos : 0 < 𝒜        (u : ℝ) := 𝓈            (by exact_mod_cast hu)
  have hlv_pos : 0 < 𝒜        (v : ℝ) := 𝓈            (by exact_mod_cast hv)
  have hM_z_hi : M ^ z ≤ M := by
    simpa [𝒹            ] using 𝒢                                hM1 hz1
  have hM_33z_lo : 1 ≤ M ^ (3 - 3 * z) := 𝓃                hM1 (by linarith)
  have hM_33z_44z : M ^ (3 - 3 * z) ≤ M ^ (4 - 4 * z) :=
    𝒢                                hM1 (by linarith)
  have hM_prod_34_z : M ^ (3 - 4 * z) * M ^ z = M ^ (3 - 3 * z) := by
    rw [← 𝒶             hMpos]; ring_nf
  have hM_prod_34_1 : M ^ (3 - 4 * z) * M = M ^ (4 - 4 * z) := by
    conv_rhs => rw [show (4 - 4 * z : ℝ) = (3 - 4 * z) + 1 by ring, 𝒶             hMpos, 𝒹            ]
  have hM_prod_23_1_33 : M ^ (2 - 3 * z) * M = M ^ (3 - 3 * z) := by
    conv_rhs => rw [show (3 - 3 * z : ℝ) = (2 - 3 * z) + 1 by ring, 𝒶             hMpos, 𝒹            ]
  have hM_prod_12_1_1 : M ^ (1 - 2 * z) * M ^ (1 - z) * M = M ^ (3 - 3 * z) := by
    rw [← 𝒶             hMpos,
      show M ^ (1 - 2 * z + (1 - z)) * M = M ^ (1 - 2 * z + (1 - z)) * M ^ (1 : ℝ) by
        rw [𝒹            ],
      ← 𝒶             hMpos]
    ring_nf
  have hM_prod_1_22 : M ^ (1 - z) * M ^ (2 - 2 * z) = M ^ (3 - 3 * z) := by
    rw [← 𝒶             hMpos]; ring_nf
  set B1 : ℝ := L * M ^ (3 - 3 * z)
  set B2 : ℝ := L * M ^ (4 - 4 * z)
  have hB1_ge : 1 ≤ B1 := one_le_mul_of_one_le_of_one_le (by linarith) hM_33z_lo
  have hB1_le_B2 : B1 ≤ B2 := mul_le_mul_of_nonneg_left hM_33z_44z hLpos.le
  set N0 : ℕ := R0 * S0
  set ρ : ℝ := (R1 : ℝ) + (S1 : ℝ) * (m : ℝ)
  have hρ_ge : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast hR1_1
    have : 0 ≤ (S1 : ℝ) * (m : ℝ) := by positivity
    linarith
  have hρ_le : ρ ≤ L ^ 18 := by
    have hL17 : (R1 : ℝ) ≤ L ^ 17 := by
      calc (R1 : ℝ) ≤ L ^ 2 := hR1_L2
        _ = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L ^ 15 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
        _ = L ^ 17 := by ring
    have hS1m : (S1 : ℝ) * (m : ℝ) ≤ L ^ 17 := by
      calc (S1 : ℝ) * (m : ℝ) ≤ L * L ^ 16 := mul_le_mul hS1_L hm_leR (by exact_mod_cast hm.le) hLpos.le
        _ = L ^ 17 := by ring
    calc ρ = (R1 : ℝ) + (S1 : ℝ) * (m : ℝ) := rfl
      _ ≤ L ^ 17 + L ^ 17 := add_le_add hL17 hS1m
      _ = 2 * L ^ 17 := by ring
      _ ≤ L * L ^ 17 := mul_le_mul_of_nonneg_right h2L (by positivity)
      _ = L ^ 18 := by ring
  have hρ_exp : ρ ≤ 𝒞        (18 * M) := by
    calc ρ ≤ L ^ 18 := hρ_le
      _ = 𝒞        (18 * M) := by rw [hL_eq, ← 𝒲               ]; ring_nf
  set α : ℝ := M * 𝒞        (M ^ z)
  set W : ℝ := α * ρ
  have hα_ge : 100 ≤ α := by
    calc (100 : ℝ) ≤ M := hM100
      _ = M * 1 := (mul_one _).symm
      _ ≤ M * 𝒞        (M ^ z) := mul_le_mul_of_nonneg_left (𝓫               (by positivity)) hMpos.le
  have hρ_lt_W : ρ < W := by
    calc ρ = 1 * ρ := (one_mul _).symm
      _ < α * ρ := mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have hW_ge1 : 1 ≤ W := by linarith
  have hW_exp : W ≤ 𝒞        (20 * M) := by
    have hMz_exp : 𝒞        (M ^ z) ≤ 𝒞        M := 𝒬.mpr               hM_z_hi
    have hM_exp : M ≤ 𝒞        M := by rw [← hL_eq]; linarith
    calc W = M * 𝒞        (M ^ z) * ρ := rfl
      _ ≤ 𝒞        M * 𝒞        M * 𝒞        (18 * M) :=
          mul_le_mul (mul_le_mul hM_exp hMz_exp (𝒩            _).le (𝒩            _).le)
            hρ_exp (by positivity) (by positivity)
      _ = 𝒞        (20 * M) := by rw [← 𝒰           , ← 𝒰           ]; ring_nf
  have h2W_exp : 2 * W ≤ 𝒞        (21 * M) := by
    have h2 : (2 : ℝ) ≤ 𝒞        M := by linarith [hL_eq]
    calc 2 * W ≤ 𝒞        M * 𝒞        (20 * M) := mul_le_mul h2 hW_exp (by positivity) (by positivity)
      _ = 𝒞        (21 * M) := by rw [← 𝒰           ]; ring_nf
  let Q : ℕ → ℕ → ℚ := fun r s =>
    ∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
      (p i j : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i * u ^ (j * r) * v ^ (j * s)
  let F : ℂ → ℂ := fun w => ∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
    (p i j : ℂ) * w ^ i * 𝓹           ((j : ℂ) * (𝒜        (u : ℝ) : ℂ) * w)
  have hFd : Differentiable ℂ F := by
    refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
    refine ((differentiable_pow i).const_mul _).mul ?_
    exact (differentiable_id.const_mul _).cexp
  have hMW : ∀ w : ℂ, ‖w‖ = W → ‖F w‖ ≤ 𝒞        (1.7 * 10 ^ 12 * B1) := by
    intro w hw
    have hlog_u_le1 : 𝒜        (u : ℝ) ≤ 1 :=
      hlog_u.trans (𝓙.mpr                   (neg_nonpos.mpr (by positivity)))
    have hJWu : (J : ℝ) * W * 𝒜        (u : ℝ) ≤ 4.2 * 10 ^ 11 * B1 := by
      have hterm1 : M * 𝒞        (M ^ z) * (R1 : ℝ) * 𝒜        (u : ℝ) ≤ M * (R1 : ℝ) := by
        have hmul : 𝒞        (M ^ z) * 𝒜        (u : ℝ) ≤ 1 := by
          calc 𝒞        (M ^ z) * 𝒜        (u : ℝ)
              ≤ 𝒞        (M ^ z) * 𝒞        (-(M ^ z)) :=
                mul_le_mul_of_nonneg_left hlog_u (𝒩            _).le
            _ = 1 := by rw [← 𝒰           , add_neg_cancel, 𝔸            ]
        calc M * 𝒞        (M ^ z) * (R1 : ℝ) * 𝒜        (u : ℝ)
            = M * (R1 : ℝ) * (𝒞        (M ^ z) * 𝒜        (u : ℝ)) := by ring
          _ ≤ M * (R1 : ℝ) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = M * (R1 : ℝ) := mul_one _
      have hterm2 : M * 𝒞        (M ^ z) * (S1 : ℝ) * ((m : ℝ) * 𝒜        (u : ℝ)) ≤
          2 * L * (S1 : ℝ) := by
        have hmul : M * 𝒞        (M ^ z) * ((m : ℝ) * 𝒜        (u : ℝ)) ≤ 2 * L := by
          calc M * 𝒞        (M ^ z) * ((m : ℝ) * 𝒜        (u : ℝ))
              ≤ M * 𝒞        (M ^ z) * (2 * (L / M) * 𝒞        (-(M ^ z))) :=
                mul_le_mul_of_nonneg_left hmlog_u (by positivity)
            _ = (2 * L) * (M / M) * (𝒞        (M ^ z) * 𝒞        (-(M ^ z))) := by ring
            _ = 2 * L := by
                rw [div_self hMpos.ne', mul_one, ← 𝒰           , add_neg_cancel, 𝔸            , mul_one]
        calc M * 𝒞        (M ^ z) * (S1 : ℝ) * ((m : ℝ) * 𝒜        (u : ℝ))
            = (S1 : ℝ) * (M * 𝒞        (M ^ z) * ((m : ℝ) * 𝒜        (u : ℝ))) := by ring
          _ ≤ (S1 : ℝ) * (2 * L) := mul_le_mul_of_nonneg_left hmul (𝒯               _)
          _ = 2 * L * (S1 : ℝ) := by ring
      have hWu : W * 𝒜        (u : ℝ) ≤ M * (R1 : ℝ) + 2 * L * (S1 : ℝ) := by
        calc W * 𝒜        (u : ℝ)
            = M * 𝒞        (M ^ z) * (R1 : ℝ) * 𝒜        (u : ℝ) +
              M * 𝒞        (M ^ z) * (S1 : ℝ) * ((m : ℝ) * 𝒜        (u : ℝ)) := by
              dsimp [W, α, ρ]; ring
          _ ≤ M * (R1 : ℝ) + 2 * L * (S1 : ℝ) := add_le_add hterm1 hterm2
      have hJMR1 : (J : ℝ) * (M * (R1 : ℝ)) ≤ 1001 * (1.6 * 10 ^ 7) * B1 := by
        calc (J : ℝ) * (M * (R1 : ℝ))
            ≤ (1001 * M ^ (1 - z)) * (M * (1.6 * 10 ^ 7 * L * M ^ (1 - 2 * z))) :=
              mul_le_mul hJ_hi (mul_le_mul_of_nonneg_left hR1_hi hMpos.le) (by positivity) (by positivity)
          _ = 1001 * (1.6 * 10 ^ 7) * (L * (M ^ (1 - 2 * z) * M ^ (1 - z) * M)) := by ring
          _ = 1001 * (1.6 * 10 ^ 7) * B1 := by rw [hM_prod_12_1_1]
      have hJLS1 : (J : ℝ) * (2 * L * (S1 : ℝ)) ≤ 2 * 1001 * (2 * 10 ^ 8) * B1 := by
        calc (J : ℝ) * (2 * L * (S1 : ℝ))
            ≤ (1001 * M ^ (1 - z)) * (2 * L * (2 * 10 ^ 8 * M ^ (2 - 2 * z))) :=
              mul_le_mul hJ_hi (mul_le_mul_of_nonneg_left hS1_hi (by positivity))
                (by positivity) (by positivity)
          _ = 2 * 1001 * (2 * 10 ^ 8) * (L * (M ^ (1 - z) * M ^ (2 - 2 * z))) := by ring
          _ = 2 * 1001 * (2 * 10 ^ 8) * B1 := by rw [hM_prod_1_22]
      have hc : 1001 * (1.6 * 10 ^ 7 : ℝ) + 2 * 1001 * (2 * 10 ^ 8) ≤ 4.2 * 10 ^ 11 := by norm_num
      calc (J : ℝ) * W * 𝒜        (u : ℝ)
          = (J : ℝ) * (W * 𝒜        (u : ℝ)) := by ring
        _ ≤ (J : ℝ) * (M * (R1 : ℝ) + 2 * L * (S1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hWu (𝒯               _)
        _ = (J : ℝ) * (M * (R1 : ℝ)) + (J : ℝ) * (2 * L * (S1 : ℝ)) := by ring
        _ ≤ (1001 * (1.6 * 10 ^ 7) + 2 * 1001 * (2 * 10 ^ 8)) * B1 := by linarith
        _ ≤ 4.2 * 10 ^ 11 * B1 := mul_le_mul_of_nonneg_right hc (by linarith)
    have hterm_bd : ∀ i ∈ 𝒥            I, ∀ j ∈ 𝒥            J,
        ‖(p i j : ℂ) * w ^ i * 𝓹           ((j : ℂ) * (𝒜        (u : ℝ) : ℂ) * w)‖ ≤
          𝒞        (1.65 * 10 ^ 12 * B1) := by
      intro i hi j hj
      have hiI : i < I := 𝒪.mp                hi
      have hjJ : j < J := 𝒪.mp                hj
      rw [norm_mul, norm_mul, norm_pow, 𝕘               ]
      have hp_term : ‖(p i j : ℂ)‖ ≤ 𝒞        (6.1 * 10 ^ 11 * B1) := by
        rw [show (p i j : ℂ) = (((p i j : ℝ) : ℂ)) by push_cast; rfl, 𝒿                , 𝓅               ]
        exact hp_bd i hiI j hjJ
      have hw_term : ‖w‖ ^ i ≤ 𝒞        (20 * M * I) := by
        rw [hw]
        calc W ^ i ≤ (𝒞        (20 * M)) ^ i := pow_le_pow_left₀ (by linarith) hW_exp i
          _ = 𝒞        ((i : ℝ) * (20 * M)) := (𝒲                _ _).symm
          _ ≤ 𝒞        ((I : ℝ) * (20 * M)) :=
              𝒬.mpr               (mul_le_mul_of_nonneg_right (by exact_mod_cast hiI.le) (by positivity))
          _ = 𝒞        (20 * M * I) := by ring_nf
      have hexp_term : 𝒞        ((j : ℂ) * (𝒜        (u : ℝ) : ℂ) * w).re ≤
          𝒞        (4.2 * 10 ^ 11 * B1) := by
        refine 𝒬.mpr               ?_
        have hre : ((j : ℂ) * (𝒜        (u : ℝ) : ℂ) * w).re = (j : ℝ) * 𝒜        (u : ℝ) * w.re := by
          simp [𝕙             ]
        rw [hre]
        have hwre : w.re ≤ W := hw ▸ 𝕕                  w
        calc (j : ℝ) * 𝒜        (u : ℝ) * w.re
            ≤ (j : ℝ) * 𝒜        (u : ℝ) * W := mul_le_mul_of_nonneg_left hwre (by positivity)
          _ ≤ (J : ℝ) * 𝒜        (u : ℝ) * W :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hjJ.le) hlu_pos.le)
                (by linarith)
          _ = (J : ℝ) * W * 𝒜        (u : ℝ) := by ring
          _ ≤ 4.2 * 10 ^ 11 * B1 := hJWu
      have h20MI : 20 * M * (I : ℝ) ≤ 6.1 * 10 ^ 11 * B1 := by
        calc 20 * M * (I : ℝ) ≤ 20 * M * ((3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z)) :=
              mul_le_mul_of_nonneg_left hI_hi (by positivity)
          _ = 20 * (3 * 10 ^ 10 + 1) * (L * (M ^ (2 - 3 * z) * M)) := by ring
          _ = 20 * (3 * 10 ^ 10 + 1) * B1 := by rw [hM_prod_23_1_33]
          _ ≤ 6.1 * 10 ^ 11 * B1 := by
              have : 20 * (3 * 10 ^ 10 + 1 : ℝ) ≤ 6.1 * 10 ^ 11 := by norm_num
              exact mul_le_mul_of_nonneg_right this (by linarith)
      calc ‖(p i j : ℂ)‖ * ‖w‖ ^ i * 𝒞        ((j : ℂ) * (𝒜        (u : ℝ) : ℂ) * w).re
          ≤ 𝒞        (6.1 * 10 ^ 11 * B1) * 𝒞        (20 * M * I) * 𝒞        (4.2 * 10 ^ 11 * B1) :=
            mul_le_mul (mul_le_mul hp_term hw_term (by positivity) (by positivity))
              hexp_term (𝒩            _).le (by positivity)
        _ = 𝒞        (6.1 * 10 ^ 11 * B1 + 20 * M * I + 4.2 * 10 ^ 11 * B1) := by
            rw [← 𝒰           , ← 𝒰           ]
        _ ≤ 𝒞        (1.65 * 10 ^ 12 * B1) := 𝒬.mpr               (by linarith)
    have hIJ_exp2 : (I : ℝ) * (J : ℝ) ≤ 𝒞        (0.05 * 10 ^ 12 * B1) := by
      have hIexp : (I : ℝ) ≤ 𝒞        (I : ℝ) := by linarith [𝒸                   (I : ℝ)]
      have hJexp : (J : ℝ) ≤ 𝒞        (J : ℝ) := by linarith [𝒸                   (J : ℝ)]
      have hsum_le : (I : ℝ) + (J : ℝ) ≤ 0.05 * 10 ^ 12 * B1 := by
        have hI_bd : (I : ℝ) ≤ (3 * 10 ^ 10 + 1) * B1 := by
          have hMle : M ^ (2 - 3 * z) ≤ M ^ (3 - 3 * z) :=
            𝒢                                hM1 (by linarith)
          calc (I : ℝ) ≤ (3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z) := hI_hi
            _ ≤ (3 * 10 ^ 10 + 1) * L * M ^ (3 - 3 * z) :=
                mul_le_mul_of_nonneg_left hMle (by positivity)
            _ = (3 * 10 ^ 10 + 1) * B1 := by dsimp [B1]; ring
        have hJ_bd : (J : ℝ) ≤ 1001 * B1 := by
          have hMle : M ^ (1 - z) ≤ L * M ^ (3 - 3 * z) :=
            (𝒢                                hM1 (by linarith)).trans
              (le_mul_of_one_le_left (by positivity) (by linarith))
          calc (J : ℝ) ≤ 1001 * M ^ (1 - z) := hJ_hi
            _ ≤ 1001 * (L * M ^ (3 - 3 * z)) := mul_le_mul_of_nonneg_left hMle (by norm_num)
            _ = 1001 * B1 := by dsimp [B1]
        linarith
      exact (mul_le_mul hIexp hJexp (𝒯               _) (𝒩            _).le).trans
        ((𝒰            _ _).symm.le.trans (𝒬.mpr               hsum_le))
    have hsum_bd : ‖F w‖ ≤ (I : ℝ) * (J : ℝ) * 𝒞        (1.65 * 10 ^ 12 * B1) := by
      refine (norm_sum_le _ _).trans ?_
      refine (𝓉                        _ _ ((J : ℝ) * 𝒞        (1.65 * 10 ^ 12 * B1)) fun i hi => ?_).trans_eq
        (by rw [𝓎                , nsmul_eq_mul]; ring)
      refine (norm_sum_le _ _).trans ?_
      refine (𝓉                        _ _ (𝒞        (1.65 * 10 ^ 12 * B1)) fun j hj =>
        hterm_bd i hi j hj).trans_eq (by rw [𝓎                , nsmul_eq_mul])
    calc ‖F w‖ ≤ 𝒞        (0.05 * 10 ^ 12 * B1) * 𝒞        (1.65 * 10 ^ 12 * B1) :=
          hsum_bd.trans (mul_le_mul_of_nonneg_right hIJ_exp2 (𝒩            _).le)
      _ = 𝒞        (1.7 * 10 ^ 12 * B1) := by rw [← 𝒰           ]; ring_nf
  have hFsubQ_le : ∀ r < R1, ∀ s < S1,
      ‖F (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ) - ((Q r s : ℚ) : ℂ)‖ ≤
        Λ * 𝒞        (2 * 10 ^ 12 * B1) := by
    intro r hr s hs
    have hρ_rs : ∀ r' < R1, ∀ s' < S1, (r' : ℝ) + (s' : ℝ) * m ≤ ρ := by
      intro r' hr' s' hs'
      dsimp [ρ]; gcongr
    have hlu_le1 : 𝒜        (u : ℝ) ≤ 1 :=
      hlog_u.trans (𝓙.mpr                   (neg_nonpos.mpr (by positivity)))
    have hmlu_2L : (m : ℝ) * 𝒜        (u : ℝ) ≤ 2 * L := by
      have h1 : 𝒞        (-(M ^ z)) ≤ 1 :=
        𝓙.mpr                   (neg_nonpos.mpr (by positivity))
      have h2 : 2 * (L / M) * 𝒞        (-(M ^ z)) ≤ 2 * L := by
        calc 2 * (L / M) * 𝒞        (-(M ^ z))
            ≤ 2 * (L / 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hLpos.le (by norm_num) hM1) (by norm_num))
              h1 (𝒩            _).le (by positivity)
          _ = 2 * L := by ring
      exact hmlog_u.trans h2
    have hlv_L : 𝒜        (v : ℝ) ≤ L := by
      have h1 : |𝒜        (v : ℝ)| ≤ L := by
        have h2 : L / M * 𝒞        (-(M ^ z)) ≤ L := by
          calc L / M * 𝒞        (-(M ^ z)) ≤ (L / 1) * 1 :=
                mul_le_mul (div_le_div_of_nonneg_left hLpos.le (by norm_num) hM1)
                  (𝓙.mpr                   (neg_nonpos.mpr (by positivity))) (𝒩            _).le (by positivity)
            _ = L := by ring
        exact hlv.trans h2
      exact (le_abs_self _).trans h1
    have hdiff := abs_F_sub_Q_le (I := I) (J := J) (R1 := R1) (S1 := S1) (p := p)
      hu hv hm (Pmax := 𝒞        (6.1 * 10 ^ 11 * B1)) hp_bd (𝒩            _).le hρ_rs hρ_ge
      hlu_pos.le (by positivity) hlv_pos.le hmlu_2L hlv_L hlu_le1 hr hs
    have hpref : (I : ℝ) * (J : ℝ) * 𝒞        (6.1 * 10 ^ 11 * B1) * ρ ^ I * ((J : ℝ) * (S1 : ℝ)) *
        𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L) ≤ 𝒞        (2 * 10 ^ 12 * B1) := by
      have hρI : ρ ^ I ≤ 𝒞        (6.1 * 10 ^ 11 * B1) := by
        calc ρ ^ I ≤ (𝒞        (18 * M)) ^ I := pow_le_pow_left₀ (by linarith) hρ_exp I
          _ = 𝒞        ((I : ℝ) * (18 * M)) := (𝒲                _ _).symm
          _ ≤ 𝒞        (6.1 * 10 ^ 11 * B1) := 𝒬.mpr               (by
              calc (I : ℝ) * (18 * M) ≤ ((3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z)) * (18 * M) :=
                    mul_le_mul_of_nonneg_right hI_hi (by positivity)
                _ = 18 * (3 * 10 ^ 10 + 1) * (L * (M ^ (2 - 3 * z) * M)) := by ring
                _ = 18 * (3 * 10 ^ 10 + 1) * B1 := by rw [hM_prod_23_1_33]
                _ ≤ 6.1 * 10 ^ 11 * B1 := by
                    have : 18 * (3 * 10 ^ 10 + 1 : ℝ) ≤ 6.1 * 10 ^ 11 := by norm_num
                    exact mul_le_mul_of_nonneg_right this (by linarith))
      have hJR1_2JS1L : (J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L ≤ 4.3 * 10 ^ 11 * B1 := by
        have h1 : (J : ℝ) * (R1 : ℝ) ≤ 1001 * (1.6 * 10 ^ 7) * B1 := by
          have : M ^ (1 - z) * M ^ (1 - 2 * z) ≤ M ^ (3 - 3 * z) :=
            (𝒶             hMpos _ _).symm.le.trans (𝒢                                hM1 (by linarith))
          calc (J : ℝ) * (R1 : ℝ) ≤ (1001 * M ^ (1 - z)) * (1.6 * 10 ^ 7 * L * M ^ (1 - 2 * z)) :=
                mul_le_mul hJ_hi hR1_hi (𝒯               _) (by positivity)
            _ = 1001 * (1.6 * 10 ^ 7) * (L * (M ^ (1 - z) * M ^ (1 - 2 * z))) := by ring
            _ ≤ 1001 * (1.6 * 10 ^ 7) * B1 := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left this hLpos.le) (by positivity)
        have h2 : 2 * (J : ℝ) * (S1 : ℝ) * L ≤ 2 * 1001 * (2 * 10 ^ 8) * B1 := by
          calc 2 * (J : ℝ) * (S1 : ℝ) * L
              ≤ 2 * (1001 * M ^ (1 - z)) * (2 * 10 ^ 8 * M ^ (2 - 2 * z)) * L := by
                gcongr
            _ = 2 * 1001 * (2 * 10 ^ 8) * (L * (M ^ (1 - z) * M ^ (2 - 2 * z))) := by ring
            _ = 2 * 1001 * (2 * 10 ^ 8) * B1 := by rw [hM_prod_1_22]
        have hc : 1001 * (1.6 * 10 ^ 7 : ℝ) + 2 * 1001 * (2 * 10 ^ 8) ≤ 4.3 * 10 ^ 11 := by norm_num
        linarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ B1)]
      have hIJJS : (I : ℝ) * (J : ℝ) * ((J : ℝ) * (S1 : ℝ)) ≤ 𝒞        (0.1 * 10 ^ 12 * B1) := by
        have h1 : (I : ℝ) ≤ 𝒞        (I : ℝ) := by linarith [𝒸                   (I : ℝ)]
        have h2 : (J : ℝ) ≤ 𝒞        (J : ℝ) := by linarith [𝒸                   (J : ℝ)]
        have h3 : (S1 : ℝ) ≤ 𝒞        (S1 : ℝ) := by linarith [𝒸                   (S1 : ℝ)]
        have hI_bd : (I : ℝ) ≤ (3 * 10 ^ 10 + 1) * B1 := by
          have hMle : M ^ (2 - 3 * z) ≤ M ^ (3 - 3 * z) :=
            𝒢                                hM1 (by linarith)
          calc (I : ℝ) ≤ (3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z) := hI_hi
            _ ≤ (3 * 10 ^ 10 + 1) * L * M ^ (3 - 3 * z) :=
                mul_le_mul_of_nonneg_left hMle (by positivity)
            _ = (3 * 10 ^ 10 + 1) * B1 := by dsimp [B1]; ring
        have hJ_bd : (J : ℝ) ≤ 1001 * B1 := by
          have hMle : M ^ (1 - z) ≤ B1 :=
            (𝒢                                hM1 (by linarith)).trans
              (le_mul_of_one_le_left (by positivity) (by linarith))
          exact hJ_hi.trans (mul_le_mul_of_nonneg_left hMle (by norm_num))
        have hS1_bd : (S1 : ℝ) ≤ 2 * 10 ^ 8 * B1 := by
          have hMle : M ^ (2 - 2 * z) ≤ B1 :=
            (𝒢                                hM1 (by linarith)).trans
              (le_mul_of_one_le_left (by positivity) (by linarith))
          exact hS1_hi.trans (mul_le_mul_of_nonneg_left hMle (by norm_num))
        have hsum : (I : ℝ) + (J : ℝ) + (J : ℝ) + (S1 : ℝ) ≤ 0.1 * 10 ^ 12 * B1 := by linarith
        calc (I : ℝ) * (J : ℝ) * ((J : ℝ) * (S1 : ℝ))
            ≤ 𝒞        (I : ℝ) * 𝒞        (J : ℝ) * (𝒞        (J : ℝ) * 𝒞        (S1 : ℝ)) := by
              exact mul_le_mul (mul_le_mul h1 h2 (𝒯               _) (𝒩            _).le)
                (mul_le_mul h2 h3 (𝒯               _) (𝒩            _).le)
                (by positivity) (by positivity)
          _ = 𝒞        ((I : ℝ) + (J : ℝ) + (J : ℝ) + (S1 : ℝ)) := by
              rw [← 𝒰           , ← 𝒰           , ← 𝒰           ]; ring_nf
          _ ≤ 𝒞        (0.1 * 10 ^ 12 * B1) := 𝒬.mpr               hsum
      calc (I : ℝ) * (J : ℝ) * 𝒞        (6.1 * 10 ^ 11 * B1) * ρ ^ I * ((J : ℝ) * (S1 : ℝ)) *
            𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L)
          = ((I : ℝ) * (J : ℝ) * ((J : ℝ) * (S1 : ℝ))) * 𝒞        (6.1 * 10 ^ 11 * B1) * ρ ^ I *
              𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L) := by ring
        _ ≤ 𝒞        (0.1 * 10 ^ 12 * B1) * 𝒞        (6.1 * 10 ^ 11 * B1) *
              𝒞        (6.1 * 10 ^ 11 * B1) * 𝒞        (4.3 * 10 ^ 11 * B1) := by
            gcongr
        _ = 𝒞        ((0.1 + 0.61 + 0.61 + 0.43) * 10 ^ 12 * B1) := by
            rw [← 𝒰           , ← 𝒰           , ← 𝒰           ]; ring_nf
        _ ≤ 𝒞        (2 * 10 ^ 12 * B1) := 𝒬.mpr               (by linarith)
    rw [show ((Q r s : ℚ) : ℂ) = (((Q r s : ℚ) : ℝ) : ℂ) by push_cast; rfl]
    calc ‖F (((r : ℝ) + (s : ℝ) * m : ℝ) : ℂ) - (((Q r s : ℚ) : ℝ) : ℂ)‖
        ≤ (I : ℝ) * (J : ℝ) * 𝒞        (6.1 * 10 ^ 11 * B1) * ρ ^ I * ((J : ℝ) * (S1 : ℝ)) * Λ *
            𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L) := hdiff
      _ = ((I : ℝ) * (J : ℝ) * 𝒞        (6.1 * 10 ^ 11 * B1) * ρ ^ I * ((J : ℝ) * (S1 : ℝ)) *
            𝒞        ((J : ℝ) * (R1 : ℝ) + 2 * (J : ℝ) * (S1 : ℝ) * L)) * Λ := by ring
      _ ≤ 𝒞        (2 * 10 ^ 12 * B1) * Λ := mul_le_mul_of_nonneg_right hpref (abs_nonneg _)
      _ = Λ * 𝒞        (2 * 10 ^ 12 * B1) := by ring
  let Z0 : Finset ℤ := (𝒥            R0 ×ˢ 𝒥            S0).image fun rs : ℕ × ℕ => (rs.1 : ℤ) + (rs.2 : ℤ) * m
  have hZ0_inj : 𝔳         (fun rs : ℕ × ℕ => (rs.1 : ℤ) + (rs.2 : ℤ) * m)
      ((𝒥            R0 ×ˢ 𝒥            S0 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨r₁, s₁⟩ h1 ⟨r₂, s₂⟩ h2 heq
    have h1' := 𝔱.mp              h1
    have h2' := 𝔱.mp              h2
    have hr₁ : r₁ < R0 := 𝒪.mp                (𝒳.mp                  h1').1
    have hr₂ : r₂ < R0 := 𝒪.mp                (𝒳.mp                  h2').1
    have hs_eq : s₁ = s₂ := by
      by_contra hne
      have hdiff : ((s₂ : ℤ) - (s₁ : ℤ)) ≠ 0 := by omega
      have h1_abs : (m : ℤ) ≤ |((s₂ : ℤ) - (s₁ : ℤ)) * m| := by
        rw [abs_mul, abs_of_pos hm]
        exact le_mul_of_one_le_left hm.le (𝔀              hdiff)
      have h2_abs : ((s₂ : ℤ) - (s₁ : ℤ)) * m = (r₁ : ℤ) - (r₂ : ℤ) := by linarith
      rw [h2_abs] at h1_abs
      have hR0_m : (R0 : ℤ) < m := by
        rw [← 𝓀                    hm.le]
        exact_mod_cast hR0_lt_m
      have : |(r₁ : ℤ) - (r₂ : ℤ)| < (R0 : ℤ) := by rw [abs_lt]; constructor <;> omega
      omega
    subst hs_eq
    have hr_eq : r₁ = r₂ := by
      have : (r₁ : ℤ) = (r₂ : ℤ) := by linarith
      exact_mod_cast this
    exact Prod.ext hr_eq rfl
  have hZ0_card : Z0.card = N0 := by
    rw [𝕲                          hZ0_inj, 𝔣                  , 𝓎                , 𝓎                ]
  have hZ0_bd : ∀ a ∈ Z0, ‖(a : ℂ)‖ ≤ ρ := by
    intro a ha
    obtain ⟨rs, hrs, rfl⟩ := 𝓓.mp                ha
    have hr : rs.1 < R1 := lt_of_lt_of_le (𝒪.mp                (𝒳.mp                  hrs).1) hR0_le_R1
    have hs : rs.2 < S1 := lt_of_lt_of_le (𝒪.mp                (𝒳.mp                  hrs).2) hS0_le_S1
    rw [show (((rs.1 : ℤ) + (rs.2 : ℤ) * m : ℤ) : ℂ) = (((rs.1 : ℝ) + (rs.2 : ℝ) * m : ℝ) : ℂ) by
      push_cast; rfl, 𝒿                , 𝓅               , abs_of_nonneg (by positivity)]
    dsimp [ρ]; gcongr
  set ε : ℝ := Λ * 𝒞        (2 * 10 ^ 12 * B1)
  have hε0 : 0 ≤ ε := by positivity
  have hF_Z0 : ∀ a ∈ Z0, ‖F (a : ℂ)‖ ≤ ε := by
    intro a ha
    obtain ⟨rs, hrs, rfl⟩ := 𝓓.mp                ha
    have hr0 : rs.1 < R0 := 𝒪.mp                (𝒳.mp                  hrs).1
    have hs0 : rs.2 < S0 := 𝒪.mp                (𝒳.mp                  hrs).2
    have hr1' : rs.1 < R1 := lt_of_lt_of_le hr0 hR0_le_R1
    have hs1' : rs.2 < S1 := lt_of_lt_of_le hs0 hS0_le_S1
    have h0 := hQ_zero rs.1 hr0 rs.2 hs0
    have hd := hFsubQ_le rs.1 hr1' rs.2 hs1'
    dsimp [Q] at hd
    rw [h0, Rat.cast_zero, sub_zero] at hd
    simpa [show (((rs.1 : ℤ) + (rs.2 : ℤ) * m : ℤ) : ℂ) = (((rs.1 : ℝ) + (rs.2 : ℝ) * m : ℝ) : ℂ) by
      push_cast; rfl] using hd
  set w1 : ℂ := (((r1 : ℝ) + (s1 : ℝ) * m : ℝ) : ℂ)
  have hw1_bd : ‖w1‖ ≤ ρ := by
    rw [𝒿                , 𝓅               , abs_of_nonneg (by positivity)]
    dsimp [ρ]; gcongr
  have hextrap := extrapolate_with_approx_zeros Z0 F hFd (by linarith) hρ_lt_W hW_ge1 hε0
    hZ0_bd hF_Z0 hMW hw1_bd
  have hsupp_base : (2 * ρ) / (W - ρ) ≤ 𝒞        (-(M ^ z)) := by
    have hWρ_pos : 0 < W - ρ := by linarith
    rw [div_le_iff₀ hWρ_pos, 𝓖           ]
    have h2e : 2 * 𝒞        (M ^ z) + 1 ≤ α := by
      have hexp1 : 1 ≤ 𝒞        (M ^ z) := 𝓫               (by positivity)
      calc 2 * 𝒞        (M ^ z) + 1 ≤ 2 * 𝒞        (M ^ z) + 𝒞        (M ^ z) := by linarith
        _ = 3 * 𝒞        (M ^ z) := by ring
        _ ≤ M * 𝒞        (M ^ z) := mul_le_mul_of_nonneg_right (by linarith) (𝒩            _).le
    calc 2 * ρ = (2 * 𝒞        (M ^ z)) * (𝒞        (M ^ z))⁻¹ * ρ := by
          field_simp [(𝒩            (M ^ z)).ne']
      _ ≤ (α - 1) * (𝒞        (M ^ z))⁻¹ * ρ := by gcongr; linarith
      _ = (𝒞        (M ^ z))⁻¹ * (W - ρ) := by dsimp [W]; ring
  have hsupp : ((2 * ρ) / (W - ρ)) ^ Z0.card ≤ 𝒞        (-9.98 * 10 ^ 12 * B1) := by
    have hpos_base : 0 ≤ (2 * ρ) / (W - ρ) := div_nonneg (by linarith) (by linarith)
    calc ((2 * ρ) / (W - ρ)) ^ Z0.card
        ≤ (𝒞        (-(M ^ z))) ^ Z0.card := pow_le_pow_left₀ hpos_base hsupp_base _
      _ = 𝒞        ((Z0.card : ℝ) * (-(M ^ z))) := (𝒲                _ _).symm
      _ ≤ 𝒞        (-9.98 * 10 ^ 12 * B1) := by
          refine 𝒬.mpr               ?_
          rw [hZ0_card]
          calc (N0 : ℝ) * (-(M ^ z)) = -((N0 : ℝ) * M ^ z) := by ring
            _ ≤ -((9.98 * 10 ^ 12 * L * M ^ (3 - 4 * z)) * M ^ z) := by gcongr
            _ = -9.98 * 10 ^ 12 * (L * (M ^ (3 - 4 * z) * M ^ z)) := by ring
            _ = -9.98 * 10 ^ 12 * B1 := by rw [hM_prod_34_z]
  have hsupp_le1 : ((2 * ρ) / (W - ρ)) ^ Z0.card ≤ 1 :=
    hsupp.trans (𝓙.mpr                   (by linarith))
  have h4_le_exp2 : (4 : ℝ) ≤ 𝒞        2 := by
    have h := 𝔧                  
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (𝒞        1) ^ 2 := pow_le_pow_left₀ (by norm_num) h.le 2
      _ = 𝒞        2 := by rw [← 𝒲               ]; norm_num
  have hQ_quarter : 𝒞        (-5 * 10 ^ 11 * B1) ≤ (1 / 4 : ℝ) * |(Q r1 s1 : ℝ)| := by
    have hexp_4 : 𝒞        (-5 * 10 ^ 11 * B1) ≤ (1 / 4 : ℝ) * 𝒞        (-4.7 * 10 ^ 11 * B1) := by
      calc 𝒞        (-5 * 10 ^ 11 * B1)
          ≤ 𝒞        (-4.7 * 10 ^ 11 * B1 - 2) := 𝒬.mpr               (by linarith)
        _ = 𝒞        (-4.7 * 10 ^ 11 * B1) * (𝒞        2)⁻¹ := by
            rw [sub_eq_add_neg, 𝒰           , 𝓖           ]
        _ ≤ 𝒞        (-4.7 * 10 ^ 11 * B1) * (4 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h4_le_exp2) (𝒩            _).le
        _ = (1 / 4 : ℝ) * 𝒞        (-4.7 * 10 ^ 11 * B1) := by ring
    exact hexp_4.trans (mul_le_mul_of_nonneg_left hQ_low (by norm_num))
  have hterm1 : ((2 * ρ) / (W - ρ)) ^ Z0.card * 𝒞        (1.7 * 10 ^ 12 * B1) <
      (1 / 4 : ℝ) * |(Q r1 s1 : ℝ)| := by
    have h1 : ((2 * ρ) / (W - ρ)) ^ Z0.card * 𝒞        (1.7 * 10 ^ 12 * B1) ≤
        𝒞        (-9.98 * 10 ^ 12 * B1) * 𝒞        (1.7 * 10 ^ 12 * B1) :=
      mul_le_mul_of_nonneg_right hsupp (𝒩            _).le
    rw [← 𝒰           ] at h1
    have h2 : 𝒞        (-9.98 * 10 ^ 12 * B1 + 1.7 * 10 ^ 12 * B1) < 𝒞        (-5 * 10 ^ 11 * B1) :=
      𝔴.mpr               (by linarith)
    exact (h1.trans_lt h2).trans_le hQ_quarter
  have hN0W : (Z0.card : ℝ) * (2 * W) ^ Z0.card ≤ 𝒞        (2.2 * 10 ^ 14 * B2) := by
    rw [hZ0_card]
    have hN0_exp : (N0 : ℝ) ≤ 𝒞        (0.1 * 10 ^ 14 * B2) := by
      have hM34_44 : M ^ (3 - 4 * z) ≤ M ^ (4 - 4 * z) :=
        𝒢                                hM1 (by linarith)
      have h1 : (N0 : ℝ) ≤ 0.1 * 10 ^ 14 * B2 := by
        calc (N0 : ℝ) ≤ 10 ^ 13 * L * M ^ (3 - 4 * z) := hN0_hi
          _ ≤ 10 ^ 13 * L * M ^ (4 - 4 * z) :=
              mul_le_mul_of_nonneg_left hM34_44 (by positivity)
          _ = 0.1 * 10 ^ 14 * B2 := by dsimp [B2]; ring
      linarith [𝒸                   (0.1 * 10 ^ 14 * B2)]
    have h2W_pow : (2 * W) ^ N0 ≤ 𝒞        (2.1 * 10 ^ 14 * B2) := by
      calc (2 * W) ^ N0 ≤ (𝒞        (21 * M)) ^ N0 := pow_le_pow_left₀ (by linarith) h2W_exp N0
        _ = 𝒞        ((N0 : ℝ) * (21 * M)) := (𝒲                _ _).symm
        _ ≤ 𝒞        (2.1 * 10 ^ 14 * B2) := by
            refine 𝒬.mpr               ?_
            calc (N0 : ℝ) * (21 * M) ≤ (10 ^ 13 * L * M ^ (3 - 4 * z)) * (21 * M) :=
                  mul_le_mul_of_nonneg_right hN0_hi (by positivity)
              _ = 2.1 * 10 ^ 14 * (L * (M ^ (3 - 4 * z) * M)) := by ring
              _ = 2.1 * 10 ^ 14 * B2 := by rw [hM_prod_34_1]
    calc (N0 : ℝ) * (2 * W) ^ N0
        ≤ 𝒞        (0.1 * 10 ^ 14 * B2) * 𝒞        (2.1 * 10 ^ 14 * B2) :=
          mul_le_mul hN0_exp h2W_pow (by positivity) (by positivity)
      _ = 𝒞        (2.2 * 10 ^ 14 * B2) := by rw [← 𝒰           ]; ring_nf
  have hΛ_lt : Λ < 𝒞        (-D * B2) := by
    rw [show -D * B2 = -D * L * M ^ (4 - 4 * z) by dsimp [B2]; ring]
    exact hcontra
  have hterm2 : 2 * ((Z0.card : ℝ) * ε * (2 * W) ^ Z0.card) < (1 / 4 : ℝ) * |(Q r1 s1 : ℝ)| := by
    have h2le : (2 : ℝ) ≤ 𝒞        (1 * B2) := by
      have : (2 : ℝ) ≤ 𝒞        1 := 𝔧.le                  
      have hB2 : 1 ≤ B2 := hB1_ge.trans hB1_le_B2
      exact this.trans (𝒬.mpr               (by linarith))
    have hε_lt : ε < 𝒞        ((-D + 2 * 10 ^ 12) * B2) := by
      have hB12 : 2 * 10 ^ 12 * B1 ≤ 2 * 10 ^ 12 * B2 :=
        mul_le_mul_of_nonneg_left hB1_le_B2 (by positivity)
      calc ε = Λ * 𝒞        (2 * 10 ^ 12 * B1) := rfl
        _ < 𝒞        (-D * B2) * 𝒞        (2 * 10 ^ 12 * B1) :=
            mul_lt_mul_of_pos_right hΛ_lt (𝒩            _)
        _ ≤ 𝒞        (-D * B2) * 𝒞        (2 * 10 ^ 12 * B2) :=
            mul_le_mul_of_nonneg_left (𝒬.mpr               hB12) (𝒩            _).le
        _ = 𝒞        ((-D + 2 * 10 ^ 12) * B2) := by rw [← 𝒰           ]; ring_nf
    have hZ0W0 : 0 ≤ (Z0.card : ℝ) * (2 * W) ^ Z0.card :=
      mul_nonneg (𝒯               _) (pow_nonneg (by linarith) _)
    have hlt_exp : 2 * ((Z0.card : ℝ) * ε * (2 * W) ^ Z0.card) < 𝒞        (-5 * 10 ^ 11 * B1) := by
      calc 2 * ((Z0.card : ℝ) * ε * (2 * W) ^ Z0.card)
          = 2 * ((Z0.card : ℝ) * (2 * W) ^ Z0.card) * ε := by ring
        _ ≤ 𝒞        (1 * B2) * 𝒞        (2.2 * 10 ^ 14 * B2) * ε :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h2le hN0W hZ0W0 (𝒩            _).le) hε0
        _ < 𝒞        (1 * B2) * 𝒞        (2.2 * 10 ^ 14 * B2) * 𝒞        ((-D + 2 * 10 ^ 12) * B2) :=
            mul_lt_mul_of_pos_left hε_lt (mul_pos (𝒩            _) (𝒩            _))
        _ = 𝒞        ((1 + 2.2 * 10 ^ 14 + (-D + 2 * 10 ^ 12)) * B2) := by
            rw [← 𝒰           , ← 𝒰           ]; ring_nf
        _ ≤ 𝒞        (-5 * 10 ^ 11 * B1) := by
            refine 𝒬.mpr               ?_
            have h1 : 1 + 2.2 * 10 ^ 14 + (-D + 2 * 10 ^ 12) ≤ -5 * 10 ^ 11 := by linarith
            calc (1 + 2.2 * 10 ^ 14 + (-D + 2 * 10 ^ 12)) * B2
                ≤ (-5 * 10 ^ 11) * B2 := mul_le_mul_of_nonneg_right h1 (by linarith)
              _ ≤ (-5 * 10 ^ 11) * B1 := mul_le_mul_of_nonpos_left hB1_le_B2 (by norm_num)
    exact hlt_exp.trans_le hQ_quarter
  have hterm3 : ‖F w1 - ((Q r1 s1 : ℚ) : ℂ)‖ < (1 / 4 : ℝ) * |(Q r1 s1 : ℝ)| := by
    have hd := hFsubQ_le r1 hr1 s1 hs1
    have h1 : Λ * 𝒞        (2 * 10 ^ 12 * B1) < 𝒞        (-5 * 10 ^ 11 * B1) := by
      calc Λ * 𝒞        (2 * 10 ^ 12 * B1)
          < 𝒞        (-D * B2) * 𝒞        (2 * 10 ^ 12 * B1) :=
            mul_lt_mul_of_pos_right hΛ_lt (𝒩            _)
        _ ≤ 𝒞        (-D * B1) * 𝒞        (2 * 10 ^ 12 * B1) := by
            refine mul_le_mul_of_nonneg_right (𝒬.mpr               ?_) (𝒩            _).le
            exact mul_le_mul_of_nonpos_left hB1_le_B2 (by linarith)
        _ = 𝒞        ((-D + 2 * 10 ^ 12) * B1) := by rw [← 𝒰           ]; ring_nf
        _ < 𝒞        (-5 * 10 ^ 11 * B1) :=
            𝔴.mpr               (mul_lt_mul_of_pos_right (by linarith) (by linarith))
    exact (hd.trans_lt h1).trans_le hQ_quarter
  have hF_bd : ‖F w1‖ < (1 / 2 : ℝ) * |(Q r1 s1 : ℝ)| := by
    have hE0 : 0 ≤ (Z0.card : ℝ) * ε * (2 * W) ^ Z0.card :=
      mul_nonneg (mul_nonneg (𝒯               _) hε0) (pow_nonneg (by linarith) _)
    calc ‖F w1‖ ≤ ((2 * ρ) / (W - ρ)) ^ Z0.card *
            (𝒞        (1.7 * 10 ^ 12 * B1) + (Z0.card : ℝ) * ε * (2 * W) ^ Z0.card) +
            (Z0.card : ℝ) * ε * (2 * W) ^ Z0.card := hextrap
      _ ≤ ((2 * ρ) / (W - ρ)) ^ Z0.card * 𝒞        (1.7 * 10 ^ 12 * B1) +
            1 * ((Z0.card : ℝ) * ε * (2 * W) ^ Z0.card) +
            (Z0.card : ℝ) * ε * (2 * W) ^ Z0.card := by
          rw [mul_add]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsupp_le1 hE0)) le_rfl
      _ = ((2 * ρ) / (W - ρ)) ^ Z0.card * 𝒞        (1.7 * 10 ^ 12 * B1) +
            2 * ((Z0.card : ℝ) * ε * (2 * W) ^ Z0.card) := by ring
      _ < (1 / 4 : ℝ) * |(Q r1 s1 : ℝ)| + (1 / 4 : ℝ) * |(Q r1 s1 : ℝ)| := add_lt_add hterm1 hterm2
      _ = (1 / 2 : ℝ) * |(Q r1 s1 : ℝ)| := by ring
  have hQ_norm : |(Q r1 s1 : ℝ)| = ‖((Q r1 s1 : ℚ) : ℂ)‖ := by
    rw [show ((Q r1 s1 : ℚ) : ℂ) = (((Q r1 s1 : ℝ) : ℂ)) by push_cast; rfl,
      𝒿                , 𝓅               ]
  have htri : |(Q r1 s1 : ℝ)| ≤ ‖F w1‖ + ‖F w1 - ((Q r1 s1 : ℚ) : ℂ)‖ := by
    rw [hQ_norm]
    calc ‖((Q r1 s1 : ℚ) : ℂ)‖ = ‖F w1 - (F w1 - ((Q r1 s1 : ℚ) : ℂ))‖ := by ring_nf
      _ ≤ ‖F w1‖ + ‖F w1 - ((Q r1 s1 : ℚ) : ℂ)‖ := norm_sub_le _ _
  linarith [abs_nonneg (Q r1 s1 : ℝ)]

set_option maxHeartbeats 800000 in
lemma case_two_large_m {D S z : ℝ} {u v : ℚ} {m : ℤ}
    (hM100 : 100 ≤ 𝒜        (𝒜        S)) (hSpos : 0 < S) (hLpos_in : 0 < 𝒜        S)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hD : 10 ^ 15 ≤ D) (hu : 1 < u) (hv : 1 < v) (hm : 0 < m)
    (hHu : ((u.num.natAbs + u.den : ℕ) : ℝ) ≤ (𝒜        S) ^ 16)
    (hHv : ((v.num.natAbs + v.den : ℕ) : ℝ) ≤ S)
    (hmu : |(m : ℝ)| ≤ (𝒜        S) ^ 16)
    (hlv : |𝒜        (v : ℝ)| ≤ 𝒜        S / 𝒜        (𝒜        S) *
      𝒞        (-(𝒜        (𝒜        S)) ^ z))
    (hlog_u : 𝒜        (u : ℝ) ≤ 𝒞        (-(𝒜        (𝒜        S)) ^ z))
    (hmlog_u : (m : ℝ) * 𝒜        (u : ℝ) ≤ 2 * (𝒜        S / 𝒜        (𝒜        S)) *
      𝒞        (-(𝒜        (𝒜        S)) ^ z))
    (hind : ∀ a b : ℤ, u ^ a * v ^ b = 1 → a = 0 ∧ b = 0)
    (hm_gt : 10 ^ 7 * 𝒜        S * (𝒜        (𝒜        S)) ^ (3 - 4 * z) < (m : ℝ))
    (hpos : 0 < |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)|)
    (hcontra : |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)| <
      𝒞        (-D * 𝒜        S * (𝒜        (𝒜        S)) ^ (4 - 4 * z))) :
    False := by
  classical
  set L := 𝒜        S
  set M := 𝒜        L
  set Λ := |(m : ℝ) * 𝒜        (u : ℝ) - 𝒜        (v : ℝ)|
  have hMpos : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hLpos : 0 < L := hLpos_in
  have hL_eq : L = 𝒞        M := (𝒾            hLpos).symm
  obtain ⟨hML, hM4L, _, h2L⟩ := exp_M_bounds hM100 hL_eq
  have hS_eq : S = 𝒞        L := (𝒾            hSpos).symm
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hv0 : 0 < v := lt_trans zero_lt_one hv
  have huR0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu0
  have hvR0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv0
  have hlu_pos : 0 < 𝒜        (u : ℝ) := 𝓈            (by exact_mod_cast hu)
  have hlv_pos : 0 < 𝒜        (v : ℝ) := 𝓈            (by exact_mod_cast hv)
  have hm_eqR : (m.natAbs : ℝ) = (m : ℝ) := by
    rw [← 𝓋               , 𝓀                    hm.le]
  have hm_leR : (m : ℝ) ≤ L ^ 16 := by
    rwa [abs_of_pos (by exact_mod_cast hm)] at hmu
  -- Power relations for M
  have hM_1z : 1 ≤ M ^ (1 - z) := 𝓃                hM1 (by linarith)
  have hM_1z_le : M ^ (1 - z) ≤ M := by
    simpa [𝒹            ] using 𝒢                                hM1 (by linarith : 1 - z ≤ 1)
  have hM_22z : 1 ≤ M ^ (2 - 2 * z) := 𝓃                hM1 (by linarith)
  have hM_22z_le : M ^ (2 - 2 * z) ≤ M ^ 2 := by
    simpa [𝔷            ] using 𝒢                                hM1 (by linarith : 2 - 2 * z ≤ 2)
  have hM_1z_22z : M ^ (1 - z) ≤ M ^ (2 - 2 * z) :=
    𝒢                                hM1 (by linarith)
  have hM_12z_lo : M⁻¹ ≤ M ^ (1 - 2 * z) := by
    rw [← 𝔮                 M]
    exact 𝒢                                hM1 (by linarith)
  have hM_12z_hi : M ^ (1 - 2 * z) ≤ M := by
    simpa [𝒹            ] using 𝒢                                hM1 (by linarith : 1 - 2 * z ≤ 1)
  have hM_12z_34z : M ^ (1 - 2 * z) ≤ M ^ (3 - 4 * z) :=
    𝒢                                hM1 (by linarith)
  have hM_23z_lo : M⁻¹ ≤ M ^ (2 - 3 * z) := by
    rw [← 𝔮                 M]
    exact 𝒢                                hM1 (by linarith)
  have hM_23z_hi : M ^ (2 - 3 * z) ≤ M ^ 2 := by
    simpa [𝔷            ] using 𝒢                                hM1 (by linarith : 2 - 3 * z ≤ 2)
  have hM_z_lo : 1 ≤ M ^ z := 𝓃                hM1 hz0
  have hM_z_hi : M ^ z ≤ M := by
    simpa [𝒹            ] using 𝒢                                hM1 hz1
  have hM_33z_lo : 1 ≤ M ^ (3 - 3 * z) := 𝓃                hM1 (by linarith)
  have hM_33z_44z : M ^ (3 - 3 * z) ≤ M ^ (4 - 4 * z) :=
    𝒢                                hM1 (by linarith)
  have hM_23z_56z : M ^ (2 - 3 * z) ≤ M ^ (5 - 6 * z) :=
    𝒢                                hM1 (by linarith)
  have hM_prod_23_1 : M ^ (2 - 3 * z) * M ^ (1 - z) = M ^ (3 - 4 * z) := by
    rw [← 𝒶             hMpos]; ring_nf
  have hM_prod_12_22 : M ^ (1 - 2 * z) * M ^ (2 - 2 * z) = M ^ (3 - 4 * z) := by
    rw [← 𝒶             hMpos]; ring_nf
  have hM_prod_1_22 : M ^ (1 - z) * M ^ (2 - 2 * z) = M ^ (3 - 3 * z) := by
    rw [← 𝒶             hMpos]; ring_nf
  have hM_prod_34_z : M ^ (3 - 4 * z) * M ^ z = M ^ (3 - 3 * z) := by
    rw [← 𝒶             hMpos]; ring_nf
  have hM_prod_34_1 : M ^ (3 - 4 * z) * M = M ^ (4 - 4 * z) := by
    conv_rhs => rw [show (4 - 4 * z : ℝ) = (3 - 4 * z) + 1 by ring, 𝒶             hMpos, 𝒹            ]
  have hM_prod_23_1_33 : M ^ (2 - 3 * z) * M = M ^ (3 - 3 * z) := by
    conv_rhs => rw [show (3 - 3 * z : ℝ) = (2 - 3 * z) + 1 by ring, 𝒶             hMpos, 𝒹            ]
  have hM_prod_12_1_1 : M ^ (1 - 2 * z) * M ^ (1 - z) * M = M ^ (3 - 3 * z) := by
    rw [← 𝒶             hMpos,
      show M ^ (1 - 2 * z + (1 - z)) * M = M ^ (1 - 2 * z + (1 - z)) * M ^ (1 : ℝ) by
        rw [𝒹            ],
      ← 𝒶             hMpos]
    ring_nf
  set B1 : ℝ := L * M ^ (3 - 3 * z)
  set B2 : ℝ := L * M ^ (4 - 4 * z)
  have hB1_ge : 1 ≤ B1 := one_le_mul_of_one_le_of_one_le (by linarith) hM_33z_lo
  have hB1_le_B2 : B1 ≤ B2 := mul_le_mul_of_nonneg_left hM_33z_44z hLpos.le
  -- Parameter definitions
  let J : ℕ := 𝓾        (1000 * M ^ (1 - z))
  let I : ℕ := 𝓾        (3 * 10 ^ 10 * L * M ^ (2 - 3 * z))
  let R0 : ℕ := 𝕄         (10 ^ 6 * L * M ^ (1 - 2 * z))
  let S0 : ℕ := 𝕄         (10 ^ 7 * M ^ (2 - 2 * z))
  let R1 : ℕ := 16 * R0
  let S1 : ℕ := 20 * S0
  let N0 : ℕ := R0 * S0
  have hJ_lo : 1000 * M ^ (1 - z) ≤ (J : ℝ) := 𝔦           _
  have hJ_hi : (J : ℝ) ≤ 1001 * M ^ (1 - z) := by
    have hlt := 𝔫                   (by positivity : 0 ≤ 1000 * M ^ (1 - z))
    linarith
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ (J : ℝ) := by linarith
    exact_mod_cast this
  have hLM23_ge : 1 ≤ L * M ^ (2 - 3 * z) := by
    have h1 : 10 ^ 5 * M ^ 3 ≤ L * M⁻¹ := by
      have : (10 ^ 5 * M ^ 4) * M⁻¹ ≤ L * M⁻¹ := mul_le_mul_of_nonneg_right hM4L (by positivity)
      calc 10 ^ 5 * M ^ 3 = (10 ^ 5 * M ^ 4) * M⁻¹ := by field_simp
        _ ≤ L * M⁻¹ := this
    have h2 : L * M⁻¹ ≤ L * M ^ (2 - 3 * z) := mul_le_mul_of_nonneg_left hM_23z_lo hLpos.le
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
    have h3 : (1 : ℝ) ≤ 10 ^ 5 * M ^ 3 := by linarith
    linarith
  have hI_lo : 3 * 10 ^ 10 * L * M ^ (2 - 3 * z) ≤ (I : ℝ) := 𝔦           _
  have hI_hi : (I : ℝ) ≤ (3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z) := by
    have hlt := 𝔫                   (by positivity : 0 ≤ 3 * 10 ^ 10 * L * M ^ (2 - 3 * z))
    linarith
  have hI1 : 1 ≤ I := by
    have : (1 : ℝ) ≤ (I : ℝ) := by linarith
    exact_mod_cast this
  have hLM12_ge : 1 ≤ L * M ^ (1 - 2 * z) := by
    have h1 : 10 ^ 5 * M ^ 3 ≤ L * M⁻¹ := by
      have : (10 ^ 5 * M ^ 4) * M⁻¹ ≤ L * M⁻¹ := mul_le_mul_of_nonneg_right hM4L (by positivity)
      calc 10 ^ 5 * M ^ 3 = (10 ^ 5 * M ^ 4) * M⁻¹ := by field_simp
        _ ≤ L * M⁻¹ := this
    have h2 : L * M⁻¹ ≤ L * M ^ (1 - 2 * z) := mul_le_mul_of_nonneg_left hM_12z_lo hLpos.le
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
    have h3 : (1 : ℝ) ≤ 10 ^ 5 * M ^ 3 := by linarith
    linarith
  have hR0_hi : (R0 : ℝ) ≤ 10 ^ 6 * L * M ^ (1 - 2 * z) :=
    𝕀            (by positivity)
  have hR0_lo : 999 * 10 ^ 3 * L * M ^ (1 - 2 * z) ≤ (R0 : ℝ) := by
    have hlt := 𝔨                    (10 ^ 6 * L * M ^ (1 - 2 * z))
    linarith
  have hR0_1 : 1 ≤ R0 := by
    have : (1 : ℝ) ≤ (R0 : ℝ) := by linarith
    exact_mod_cast this
  have hS0_hi : (S0 : ℝ) ≤ 10 ^ 7 * M ^ (2 - 2 * z) :=
    𝕀            (by positivity)
  have hS0_lo : 999 * 10 ^ 4 * M ^ (2 - 2 * z) ≤ (S0 : ℝ) := by
    have hlt := 𝔨                    (10 ^ 7 * M ^ (2 - 2 * z))
    linarith
  have hS0_1 : 1 ≤ S0 := by
    have : (1 : ℝ) ≤ (S0 : ℝ) := by linarith
    exact_mod_cast this
  have hR1_1 : 1 ≤ R1 := by omega
  have hS1_1 : 1 ≤ S1 := by omega
  have hN0_lo : 9.98 * 10 ^ 12 * L * M ^ (3 - 4 * z) ≤ (N0 : ℝ) := by
    have hmul : (999 * 10 ^ 3 * L * M ^ (1 - 2 * z)) * (999 * 10 ^ 4 * M ^ (2 - 2 * z)) ≤
        (R0 : ℝ) * (S0 : ℝ) := mul_le_mul hR0_lo hS0_lo (by positivity) (by positivity)
    have hconst : (9.98 : ℝ) * 10 ^ 12 ≤ 999 * 10 ^ 3 * (999 * 10 ^ 4) := by norm_num
    have hN0_eq : (N0 : ℝ) = (R0 : ℝ) * (S0 : ℝ) := by dsimp [N0]; push_cast; rfl
    rw [hN0_eq]
    calc 9.98 * 10 ^ 12 * L * M ^ (3 - 4 * z)
        = (9.98 * 10 ^ 12) * L * (M ^ (1 - 2 * z) * M ^ (2 - 2 * z)) := by
          rw [hM_prod_12_22]
      _ ≤ (999 * 10 ^ 3 * (999 * 10 ^ 4)) * L * (M ^ (1 - 2 * z) * M ^ (2 - 2 * z)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hLpos.le) (by positivity)
      _ = (999 * 10 ^ 3 * L * M ^ (1 - 2 * z)) * (999 * 10 ^ 4 * M ^ (2 - 2 * z)) := by ring
      _ ≤ (R0 : ℝ) * (S0 : ℝ) := hmul
  have hN0_hi : (N0 : ℝ) ≤ 10 ^ 13 * L * M ^ (3 - 4 * z) := by
    have hN0_eq : (N0 : ℝ) = (R0 : ℝ) * (S0 : ℝ) := by dsimp [N0]; push_cast; rfl
    rw [hN0_eq]
    calc (R0 : ℝ) * (S0 : ℝ)
        ≤ (10 ^ 6 * L * M ^ (1 - 2 * z)) * (10 ^ 7 * M ^ (2 - 2 * z)) :=
          mul_le_mul hR0_hi hS0_hi (𝒯               _) (by positivity)
      _ = 10 ^ 13 * L * M ^ (3 - 4 * z) := by rw [← hM_prod_12_22]; ring
  have h2N0_lt_IJ : 2 * R0 * S0 < I * J := by
    have hIJ_lo : 3 * 10 ^ 13 * L * M ^ (3 - 4 * z) ≤ (I : ℝ) * (J : ℝ) := by
      calc 3 * 10 ^ 13 * L * M ^ (3 - 4 * z)
          = (3 * 10 ^ 10 * L * M ^ (2 - 3 * z)) * (1000 * M ^ (1 - z)) := by
            rw [← hM_prod_23_1]; ring
        _ ≤ (I : ℝ) * (J : ℝ) := mul_le_mul hI_lo hJ_lo (by positivity) (by positivity)
    have hltR : ((2 * R0 * S0 : ℕ) : ℝ) < ((I * J : ℕ) : ℝ) := by
      calc ((2 * R0 * S0 : ℕ) : ℝ) = 2 * (N0 : ℝ) := by dsimp [N0]; push_cast; ring
        _ ≤ 2 * (10 ^ 13 * L * M ^ (3 - 4 * z)) := by linarith
        _ < 3 * 10 ^ 13 * L * M ^ (3 - 4 * z) := by
          have hpos3 : 0 < L * M ^ (3 - 4 * z) := by positivity
          linarith
        _ ≤ ((I * J : ℕ) : ℝ) := by push_cast; exact hIJ_lo
    exact_mod_cast hltR
  have hRS_zero : 64 * I * J ≤ R1 * S1 := by
    have hIJ_hi : (I : ℝ) * (J : ℝ) ≤ (3 * 10 ^ 10 + 1) * 1001 * L * M ^ (3 - 4 * z) := by
      calc (I : ℝ) * (J : ℝ)
          ≤ ((3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z)) * (1001 * M ^ (1 - z)) :=
            mul_le_mul hI_hi hJ_hi (𝒯               _) (by positivity)
        _ = (3 * 10 ^ 10 + 1) * 1001 * L * M ^ (3 - 4 * z) := by
            rw [← hM_prod_23_1]; ring
    have hR1S1_lo : (320 : ℝ) * (9.98 * 10 ^ 12 * L * M ^ (3 - 4 * z)) ≤ (R1 : ℝ) * (S1 : ℝ) := by
      have : (R1 : ℝ) * (S1 : ℝ) = 320 * (N0 : ℝ) := by dsimp [R1, S1, N0]; push_cast; ring
      linarith
    have hleR : ((64 * I * J : ℕ) : ℝ) ≤ ((R1 * S1 : ℕ) : ℝ) := by
      push_cast
      have h1 : 64 * ((3 * 10 ^ 10 + 1) * 1001 : ℝ) ≤ 320 * (9.98 * 10 ^ 12) := by norm_num
      have h2 : 64 * ((I : ℝ) * (J : ℝ)) ≤ 64 * ((3 * 10 ^ 10 + 1) * 1001 * L * M ^ (3 - 4 * z)) :=
        mul_le_mul_of_nonneg_left hIJ_hi (by norm_num)
      have h3 : 64 * ((3 * 10 ^ 10 + 1) * 1001 : ℝ) * (L * M ^ (3 - 4 * z)) ≤
          320 * (9.98 * 10 ^ 12) * (L * M ^ (3 - 4 * z)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    exact_mod_cast hleR
  have hSJ_zero : 16 * J ≤ S1 := by
    have h1 : ((16 * J : ℕ) : ℝ) ≤ 16 * 1001 * M ^ (2 - 2 * z) := by
      push_cast
      calc 16 * (J : ℝ) ≤ 16 * (1001 * M ^ (1 - z)) := mul_le_mul_of_nonneg_left hJ_hi (by norm_num)
        _ ≤ 16 * (1001 * M ^ (2 - 2 * z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_1z_22z (by norm_num)) (by norm_num)
        _ = 16 * 1001 * M ^ (2 - 2 * z) := by ring
    have h2 : 20 * 999 * 10 ^ 4 * M ^ (2 - 2 * z) ≤ ((S1 : ℕ) : ℝ) := by
      dsimp [S1]; push_cast; linarith
    have h3 : (16 * 1001 : ℝ) ≤ 20 * 999 * 10 ^ 4 := by norm_num
    have h4 : ((16 * J : ℕ) : ℝ) ≤ ((S1 : ℕ) : ℝ) := by
      have : 16 * 1001 * M ^ (2 - 2 * z) ≤ 20 * 999 * 10 ^ 4 * M ^ (2 - 2 * z) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    exact_mod_cast h4
  have hSm_zero : 4 * I ≤ S1 * m.natAbs := by
    have h1 : ((4 * I : ℕ) : ℝ) ≤ 4 * (3 * 10 ^ 10 + 1) * L * M ^ (5 - 6 * z) := by
      have hle : 4 * (I : ℝ) ≤ 4 * ((3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z)) :=
        mul_le_mul_of_nonneg_left hI_hi (by norm_num)
      have hle2 : L * M ^ (2 - 3 * z) ≤ L * M ^ (5 - 6 * z) :=
        mul_le_mul_of_nonneg_left hM_23z_56z hLpos.le
      calc ((4 * I : ℕ) : ℝ) = 4 * (I : ℝ) := by push_cast; rfl
        _ ≤ 4 * ((3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z)) := hle
        _ = 4 * (3 * 10 ^ 10 + 1) * (L * M ^ (2 - 3 * z)) := by ring
        _ ≤ 4 * (3 * 10 ^ 10 + 1) * (L * M ^ (5 - 6 * z)) :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = 4 * (3 * 10 ^ 10 + 1) * L * M ^ (5 - 6 * z) := by ring
    have h2 : (20 * 999 * 10 ^ 4 * 10 ^ 7) * L * M ^ (5 - 6 * z) ≤ ((S1 * m.natAbs : ℕ) : ℝ) := by
      have hS1_lo : 20 * 999 * 10 ^ 4 * M ^ (2 - 2 * z) ≤ (S1 : ℝ) := by
        dsimp [S1]; push_cast; linarith
      have hm_lo : 10 ^ 7 * L * M ^ (3 - 4 * z) ≤ (m.natAbs : ℝ) := by rw [hm_eqR]; exact hm_gt.le
      have hprod : (20 * 999 * 10 ^ 4 * M ^ (2 - 2 * z)) * (10 ^ 7 * L * M ^ (3 - 4 * z)) ≤
          (S1 : ℝ) * (m.natAbs : ℝ) := mul_le_mul hS1_lo hm_lo (by positivity) (by positivity)
      have hM56 : M ^ (2 - 2 * z) * M ^ (3 - 4 * z) = M ^ (5 - 6 * z) := by
        rw [← 𝒶             hMpos]; ring_nf
      push_cast
      calc (20 * 999 * 10 ^ 4 * 10 ^ 7) * L * M ^ (5 - 6 * z)
          = (20 * 999 * 10 ^ 4 * M ^ (2 - 2 * z)) * (10 ^ 7 * L * M ^ (3 - 4 * z)) := by
            rw [← hM56]; ring
        _ ≤ (S1 : ℝ) * (m.natAbs : ℝ) := hprod
    have h3 : 4 * (3 * 10 ^ 10 + 1 : ℝ) ≤ 20 * 999 * 10 ^ 4 * 10 ^ 7 := by norm_num
    have h4 : ((4 * I : ℕ) : ℝ) ≤ ((S1 * m.natAbs : ℕ) : ℝ) := by
      have : 4 * (3 * 10 ^ 10 + 1) * L * M ^ (5 - 6 * z) ≤
          (20 * 999 * 10 ^ 4 * 10 ^ 7) * L * M ^ (5 - 6 * z) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hLpos.le) (by positivity)
      linarith
    exact_mod_cast h4
  have hR0_lt_m : R0 < m.natAbs := by
    have h1 : (R0 : ℝ) ≤ 10 ^ 6 * L * M ^ (3 - 4 * z) := by
      exact hR0_hi.trans (mul_le_mul_of_nonneg_left hM_12z_34z (by positivity))
    have h2 : (R0 : ℝ) < (m.natAbs : ℝ) := by
      rw [hm_eqR]
      have : 10 ^ 6 * L * M ^ (3 - 4 * z) ≤ 10 ^ 7 * L * M ^ (3 - 4 * z) := by
        have : 0 ≤ L * M ^ (3 - 4 * z) := by positivity
        linarith
      exact (h1.trans this).trans_lt hm_gt
    exact_mod_cast h2
  -- Bounds on R1, S1, rho, W
  have hR1_hi : (R1 : ℝ) ≤ 1.6 * 10 ^ 7 * L * M ^ (1 - 2 * z) := by
    dsimp [R1]; push_cast; linarith
  have hS1_hi : (S1 : ℝ) ≤ 2 * 10 ^ 8 * M ^ (2 - 2 * z) := by
    dsimp [S1]; push_cast; linarith
  have hR1_L2 : (R1 : ℝ) ≤ L ^ 2 := by
    have h1 : 1.6 * 10 ^ 7 * M ^ (1 - 2 * z) ≤ 10 ^ 5 * M ^ 4 := by
      have hle : 1.6 * 10 ^ 7 * M ^ (1 - 2 * z) ≤ 1.6 * 10 ^ 7 * M :=
        mul_le_mul_of_nonneg_left hM_12z_hi (by norm_num)
      have hM3 : (10 : ℝ) ^ 3 ≤ M ^ 3 := by
        calc (10 : ℝ) ^ 3 ≤ 100 ^ 3 := by norm_num
          _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM100 3
      have hle2 : 1.6 * 10 ^ 7 * M ≤ 10 ^ 5 * M ^ 4 := by
        calc 1.6 * 10 ^ 7 * M ≤ (10 ^ 5 * M ^ 3) * M :=
              mul_le_mul_of_nonneg_right (by linarith) hMpos.le
          _ = 10 ^ 5 * M ^ 4 := by ring
      exact hle.trans hle2
    calc (R1 : ℝ) ≤ 1.6 * 10 ^ 7 * L * M ^ (1 - 2 * z) := hR1_hi
      _ = L * (1.6 * 10 ^ 7 * M ^ (1 - 2 * z)) := by ring
      _ ≤ L * (10 ^ 5 * M ^ 4) := mul_le_mul_of_nonneg_left h1 hLpos.le
      _ ≤ L * L := mul_le_mul_of_nonneg_left hM4L hLpos.le
      _ = L ^ 2 := by ring
  have hS1_L : (S1 : ℝ) ≤ L := by
    have h1 : 2 * 10 ^ 8 * M ^ (2 - 2 * z) ≤ 10 ^ 5 * M ^ 4 := by
      have hle : 2 * 10 ^ 8 * M ^ (2 - 2 * z) ≤ 2 * 10 ^ 8 * M ^ 2 :=
        mul_le_mul_of_nonneg_left hM_22z_le (by norm_num)
      have hM2 : (10 : ℝ) ^ 4 ≤ M ^ 2 := by
        calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
          _ ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hM100 2
      have hle2 : 2 * 10 ^ 8 * M ^ 2 ≤ 10 ^ 5 * M ^ 4 := by
        calc 2 * 10 ^ 8 * M ^ 2 ≤ (10 ^ 5 * M ^ 2) * M ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 10 ^ 5 * M ^ 4 := by ring
      exact hle.trans hle2
    exact hS1_hi.trans (h1.trans hM4L)
  set ρ : ℝ := (R1 : ℝ) + (S1 : ℝ) * (m : ℝ)
  have hρ_ge : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast hR1_1
    have : 0 ≤ (S1 : ℝ) * (m : ℝ) := by positivity
    linarith
  have hρ_le : ρ ≤ L ^ 18 := by
    have hL17 : (R1 : ℝ) ≤ L ^ 17 := by
      calc (R1 : ℝ) ≤ L ^ 2 := hR1_L2
        _ = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L ^ 15 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
        _ = L ^ 17 := by ring
    have hS1m : (S1 : ℝ) * (m : ℝ) ≤ L ^ 17 := by
      calc (S1 : ℝ) * (m : ℝ) ≤ L * L ^ 16 := mul_le_mul hS1_L hm_leR (by exact_mod_cast hm.le) hLpos.le
        _ = L ^ 17 := by ring
    calc ρ = (R1 : ℝ) + (S1 : ℝ) * (m : ℝ) := rfl
      _ ≤ L ^ 17 + L ^ 17 := add_le_add hL17 hS1m
      _ = 2 * L ^ 17 := by ring
      _ ≤ L * L ^ 17 := mul_le_mul_of_nonneg_right h2L (by positivity)
      _ = L ^ 18 := by ring
  have hρ_exp : ρ ≤ 𝒞        (18 * M) := by
    calc ρ ≤ L ^ 18 := hρ_le
      _ = 𝒞        (18 * M) := by rw [hL_eq, ← 𝒲               ]; ring_nf
  set α : ℝ := M * 𝒞        (M ^ z)
  set W : ℝ := α * ρ
  have hα_ge : 100 ≤ α := by
    calc (100 : ℝ) ≤ M := hM100
      _ = M * 1 := (mul_one _).symm
      _ ≤ M * 𝒞        (M ^ z) := mul_le_mul_of_nonneg_left (𝓫               (by positivity)) hMpos.le
  have hρ_lt_W : ρ < W := by
    calc ρ = 1 * ρ := (one_mul _).symm
      _ < α * ρ := mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have hW_ge1 : 1 ≤ W := by linarith
  have hW_exp : W ≤ 𝒞        (20 * M) := by
    have hMz_exp : 𝒞        (M ^ z) ≤ 𝒞        M := 𝒬.mpr               hM_z_hi
    have hM_exp : M ≤ 𝒞        M := by rw [← hL_eq]; linarith
    calc W = M * 𝒞        (M ^ z) * ρ := rfl
      _ ≤ 𝒞        M * 𝒞        M * 𝒞        (18 * M) :=
          mul_le_mul (mul_le_mul hM_exp hMz_exp (𝒩            _).le (𝒩            _).le)
            hρ_exp (by positivity) (by positivity)
      _ = 𝒞        (20 * M) := by rw [← 𝒰           , ← 𝒰           ]; ring_nf
  have h2W_exp : 2 * W ≤ 𝒞        (21 * M) := by
    have h2 : (2 : ℝ) ≤ 𝒞        M := by linarith [hL_eq]
    calc 2 * W ≤ 𝒞        M * 𝒞        (20 * M) := mul_le_mul h2 hW_exp (by positivity) (by positivity)
      _ = 𝒞        (21 * M) := by rw [← 𝒰           ]; ring_nf
  -- Siegel's Lemma matrix
  set uA := u.num.natAbs
  set uB := u.den
  set vA := v.num.natAbs
  set vB := v.den
  have huA_cast : (uA : ℚ) = u.num := rat_num_natAbs_cast_rat hu0
  have hvA_cast : (vA : ℚ) = v.num := rat_num_natAbs_cast_rat hv0
  have hu_eq : u = (uA : ℚ) / (uB : ℚ) := by rw [huA_cast, 𝓂              ]
  have hv_eq : v = (vA : ℚ) / (vB : ℚ) := by rw [hvA_cast, 𝓂              ]
  have huA_le : (uA : ℝ) ≤ 𝒞        (16 * M) := by
    have h1 : (uA : ℝ) ≤ L ^ 16 := (𝔎           (α := ℝ).mpr (𝓘                uA uB)).trans hHu
    rwa [hL_eq, ← 𝒲               , show (16 : ℕ) * M = 16 * M by ring] at h1
  have huB_le : (uB : ℝ) ≤ 𝒞        (16 * M) := by
    have h1 : (uB : ℝ) ≤ L ^ 16 := (𝔎           (α := ℝ).mpr (𝓬               uB uA)).trans hHu
    rwa [hL_eq, ← 𝒲               , show (16 : ℕ) * M = 16 * M by ring] at h1
  have hvA_le : (vA : ℝ) ≤ 𝒞        L := by
    have h1 : (vA : ℝ) ≤ S := (𝔎           (α := ℝ).mpr (𝓘                vA vB)).trans hHv
    rwa [← hS_eq]
  have hvB_le : (vB : ℝ) ≤ 𝒞        L := by
    have h1 : (vB : ℝ) ≤ S := (𝔎           (α := ℝ).mpr (𝓬               vB vA)).trans hHv
    rwa [← hS_eq]
  let A : Matrix (Fin R0 × Fin S0) (Fin I × Fin J) ℤ := fun rs ij =>
    ((rs.1.1 : ℤ) + (rs.2.1 : ℤ) * m) ^ ij.1.1 *
      (uA : ℤ) ^ (ij.2.1 * rs.1.1) * (uB : ℤ) ^ (J * R0 - ij.2.1 * rs.1.1) *
      (vA : ℤ) ^ (ij.2.1 * rs.2.1) * (vB : ℤ) ^ (J * S0 - ij.2.1 * rs.2.1)
  have hcard_lt : 𝒵            (Fin R0 × Fin S0) < 𝒵            (Fin I × Fin J) := by
    simp only [𝓠                , 𝓦               ]
    calc R0 * S0 ≤ 2 * (R0 * S0) := 𝓺                      _ (by norm_num)
      _ = 2 * R0 * S0 := by ring
      _ < I * J := h2N0_lt_IJ
  have hcard_pos : 0 < 𝒵            (Fin R0 × Fin S0) := by
    simp only [𝓠                , 𝓦               ]
    exact 𝓔           hR0_1 hS0_1
  obtain ⟨t, ht_ne, ht_mul, ht_norm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hcard_lt hcard_pos
  have hA_norm : ‖A‖ ≤ 𝒞        (18 * M * I + 16 * M * J * R0 + L * J * S0) := by
    rw [Matrix.norm_le_iff (𝒩            _).le]
    intro rs ij
    rw [𝔵              ]
    have hrs_pos : (0 : ℝ) ≤ (rs.1.1 : ℝ) + (rs.2.1 : ℝ) * m := by positivity
    have hrs_le : (rs.1.1 : ℝ) + (rs.2.1 : ℝ) * m ≤ 𝒞        (18 * M) := by
      have hr1 : rs.1.1 < R1 := lt_of_lt_of_le rs.1.2 (by dsimp [R1]; omega)
      have hs1 : rs.2.1 < S1 := lt_of_lt_of_le rs.2.2 (by dsimp [S1]; omega)
      have hle : (rs.1.1 : ℝ) + (rs.2.1 : ℝ) * m ≤ ρ := by
        dsimp [ρ]
        gcongr
      exact hle.trans hρ_exp
    have hpow_i : ((rs.1.1 : ℝ) + (rs.2.1 : ℝ) * m) ^ ij.1.1 ≤ 𝒞        (18 * M * I) := by
      calc ((rs.1.1 : ℝ) + (rs.2.1 : ℝ) * m) ^ ij.1.1
          ≤ (𝒞        (18 * M)) ^ ij.1.1 := pow_le_pow_left₀ hrs_pos hrs_le _
        _ = 𝒞        ((ij.1.1 : ℝ) * (18 * M)) := (𝒲                _ _).symm
        _ ≤ 𝒞        ((I : ℝ) * (18 * M)) := by
            refine 𝒬.mpr               ?_
            have hij : (ij.1.1 : ℝ) ≤ I := by exact_mod_cast ij.1.2.le
            exact mul_le_mul_of_nonneg_right hij (by positivity)
        _ = 𝒞        (18 * M * I) := by ring_nf
    have hjr_le : ij.2.1 * rs.1.1 ≤ J * R0 := 𝓊              ij.2.2.le rs.1.2.le
    have hjs_le : ij.2.1 * rs.2.1 ≤ J * S0 := 𝓊              ij.2.2.le rs.2.2.le
    have hpow_u : (uA : ℝ) ^ (ij.2.1 * rs.1.1) * (uB : ℝ) ^ (J * R0 - ij.2.1 * rs.1.1) ≤
        𝒞        (16 * M * J * R0) := by
      calc (uA : ℝ) ^ (ij.2.1 * rs.1.1) * (uB : ℝ) ^ (J * R0 - ij.2.1 * rs.1.1)
          ≤ (𝒞        (16 * M)) ^ (ij.2.1 * rs.1.1) *
            (𝒞        (16 * M)) ^ (J * R0 - ij.2.1 * rs.1.1) :=
            mul_le_mul (pow_le_pow_left₀ (𝒯               _) huA_le _)
              (pow_le_pow_left₀ (𝒯               _) huB_le _) (by positivity) (by positivity)
        _ = (𝒞        (16 * M)) ^ (ij.2.1 * rs.1.1 + (J * R0 - ij.2.1 * rs.1.1)) := (pow_add _ _ _).symm
        _ = (𝒞        (16 * M)) ^ (J * R0) := by rw [𝓑                 hjr_le]
        _ = 𝒞        (16 * M * J * R0) := by rw [← 𝒲               ]; push_cast; ring_nf
    have hpow_v : (vA : ℝ) ^ (ij.2.1 * rs.2.1) * (vB : ℝ) ^ (J * S0 - ij.2.1 * rs.2.1) ≤
        𝒞        (L * J * S0) := by
      calc (vA : ℝ) ^ (ij.2.1 * rs.2.1) * (vB : ℝ) ^ (J * S0 - ij.2.1 * rs.2.1)
          ≤ (𝒞        L) ^ (ij.2.1 * rs.2.1) * (𝒞        L) ^ (J * S0 - ij.2.1 * rs.2.1) :=
            mul_le_mul (pow_le_pow_left₀ (𝒯               _) hvA_le _)
              (pow_le_pow_left₀ (𝒯               _) hvB_le _) (by positivity) (by positivity)
        _ = (𝒞        L) ^ (ij.2.1 * rs.2.1 + (J * S0 - ij.2.1 * rs.2.1)) := (pow_add _ _ _).symm
        _ = (𝒞        L) ^ (J * S0) := by rw [𝓑                 hjs_le]
        _ = 𝒞        (L * J * S0) := by rw [← 𝒲               ]; push_cast; ring_nf
    have hA_nonneg : 0 ≤ A rs ij := by
      dsimp [A]
      positivity
    rw [abs_of_nonneg (by exact_mod_cast hA_nonneg)]
    calc ((A rs ij : ℤ) : ℝ)
        = ((rs.1.1 : ℝ) + (rs.2.1 : ℝ) * m) ^ ij.1.1 *
            ((uA : ℝ) ^ (ij.2.1 * rs.1.1) * (uB : ℝ) ^ (J * R0 - ij.2.1 * rs.1.1)) *
            ((vA : ℝ) ^ (ij.2.1 * rs.2.1) * (vB : ℝ) ^ (J * S0 - ij.2.1 * rs.2.1)) := by
          dsimp [A]; push_cast; ring
      _ ≤ 𝒞        (18 * M * I) * 𝒞        (16 * M * J * R0) * 𝒞        (L * J * S0) :=
          mul_le_mul (mul_le_mul hpow_i hpow_u (by positivity) (by positivity))
            hpow_v (by positivity) (by positivity)
      _ = 𝒞        (18 * M * I + 16 * M * J * R0 + L * J * S0) := by
          rw [← 𝒰           , ← 𝒰           ]
  have hmaxA : max 1 ‖A‖ ≤ 𝒞        (18 * M * I + 16 * M * J * R0 + L * J * S0) :=
    max_le (𝓫               (by positivity)) hA_norm
  have ht_norm_le : ‖t‖ ≤ 𝒞        (6.1 * 10 ^ 11 * B1) := by
    have he_le : (𝒵            (Fin R0 × Fin S0) : ℝ) /
        ((𝒵            (Fin I × Fin J) : ℝ) - 𝒵            (Fin R0 × Fin S0)) ≤ 1 := by
      simp only [𝓠                , 𝓦               ]
      push_cast
      have h2 : 2 * ((R0 : ℝ) * (S0 : ℝ)) < (I : ℝ) * (J : ℝ) := by
        have := (Nat.cast_lt (α := ℝ)).mpr h2N0_lt_IJ
        push_cast at this
        linarith
      have hRS0_nn : 0 ≤ (R0 : ℝ) * (S0 : ℝ) :=
        mul_nonneg (𝒯               _) (𝒯               _)
      have hdiff_pos : 0 < (I : ℝ) * (J : ℝ) - (R0 : ℝ) * (S0 : ℝ) := by linarith
      rw [div_le_one hdiff_pos]
      linarith
    have hbase_ge1 : 1 ≤ (𝒵            (Fin I × Fin J) : ℝ) * max 1 ‖A‖ := by
      have hcard1 : (1 : ℝ) ≤ 𝒵            (Fin I × Fin J) := by
        simp only [𝓠                , 𝓦               ]
        exact_mod_cast 𝓔           hI1 hJ1
      exact one_le_mul_of_one_le_of_one_le hcard1 (le_max_left _ _)
    have hrpow : ((𝒵            (Fin I × Fin J) : ℝ) * max 1 ‖A‖) ^
        ((𝒵            (Fin R0 × Fin S0) : ℝ) /
          ((𝒵            (Fin I × Fin J) : ℝ) - 𝒵            (Fin R0 × Fin S0))) ≤
        (𝒵            (Fin I × Fin J) : ℝ) * max 1 ‖A‖ := by
      simpa [𝒹            ] using 𝒢                                hbase_ge1 he_le
    have hJI : J ≤ I := by
      have hJR : (J : ℝ) ≤ 1001 * M :=
        hJ_hi.trans (mul_le_mul_of_nonneg_left hM_1z_le (by norm_num))
      have hIR : 3 * 10 ^ 10 * 10 ^ 5 * M ^ 3 ≤ (I : ℝ) := by
        have hM23 : 10 ^ 5 * M ^ 3 ≤ L * M ^ (2 - 3 * z) := by
          have h1 : 10 ^ 5 * M ^ 3 ≤ L * M⁻¹ := by
            have := mul_le_mul_of_nonneg_right hM4L (by positivity : 0 ≤ M⁻¹)
            calc 10 ^ 5 * M ^ 3 = (10 ^ 5 * M ^ 4) * M⁻¹ := by field_simp
              _ ≤ L * M⁻¹ := this
          exact h1.trans (mul_le_mul_of_nonneg_left hM_23z_lo hLpos.le)
        calc 3 * 10 ^ 10 * 10 ^ 5 * M ^ 3 = 3 * 10 ^ 10 * (10 ^ 5 * M ^ 3) := by ring
          _ ≤ 3 * 10 ^ 10 * (L * M ^ (2 - 3 * z)) :=
              mul_le_mul_of_nonneg_left hM23 (by positivity)
          _ = 3 * 10 ^ 10 * L * M ^ (2 - 3 * z) := by ring
          _ ≤ (I : ℝ) := hI_lo
      have hJI_R : (J : ℝ) ≤ (I : ℝ) := by
        have hM3 : M ≤ M ^ 3 := by
          calc M = 1 * M := (one_mul _).symm
            _ ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right (one_le_pow₀ hM1) hMpos.le
            _ = M ^ 3 := by ring
        have hM3' : 1001 * M ≤ 1001 * M ^ 3 := mul_le_mul_of_nonneg_left hM3 (by norm_num)
        linarith
      exact_mod_cast hJI_R
    have hIJ_exp : (𝒵            (Fin I × Fin J) : ℝ) ≤ 𝒞        (M * I) := by
      simp only [𝓠                , 𝓦               ]
      have hIexp : (I : ℝ) ≤ 𝒞        I := by linarith [𝒸                   (I : ℝ)]
      have hJexp : (J : ℝ) ≤ 𝒞        J := by linarith [𝒸                   (J : ℝ)]
      have hIJ_le : (I : ℝ) + (J : ℝ) ≤ M * (I : ℝ) := by
        have hJI_R : (J : ℝ) ≤ (I : ℝ) := by exact_mod_cast hJI
        calc (I : ℝ) + (J : ℝ) ≤ 2 * (I : ℝ) := by linarith
          _ ≤ M * (I : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (𝒯               _)
      push_cast
      exact (mul_le_mul hIexp hJexp (𝒯               _) (𝒩            _).le).trans
        ((𝒰            _ _).symm.le.trans (𝒬.mpr               hIJ_le))
    have hexp_sum : M * I + (18 * M * I + 16 * M * J * R0 + L * J * S0) ≤ 6.1 * 10 ^ 11 * B1 := by
      have h19 : 19 * M * (I : ℝ) ≤ 19 * (3 * 10 ^ 10 + 1) * B1 := by
        calc 19 * M * (I : ℝ) ≤ 19 * M * ((3 * 10 ^ 10 + 1) * L * M ^ (2 - 3 * z)) :=
              mul_le_mul_of_nonneg_left hI_hi (by positivity)
          _ = 19 * (3 * 10 ^ 10 + 1) * (L * (M ^ (2 - 3 * z) * M)) := by ring
          _ = 19 * (3 * 10 ^ 10 + 1) * B1 := by rw [hM_prod_23_1_33]
      have h16 : 16 * M * (J : ℝ) * (R0 : ℝ) ≤ 16 * 1001 * 10 ^ 6 * B1 := by
        calc 16 * M * (J : ℝ) * (R0 : ℝ)
            ≤ 16 * M * (1001 * M ^ (1 - z)) * (10 ^ 6 * L * M ^ (1 - 2 * z)) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hJ_hi (by positivity)) hR0_hi
                (𝒯               _) (by positivity)
          _ = 16 * 1001 * 10 ^ 6 * (L * (M ^ (1 - 2 * z) * M ^ (1 - z) * M)) := by ring
          _ = 16 * 1001 * 10 ^ 6 * B1 := by rw [hM_prod_12_1_1]
      have hJS0 : L * (J : ℝ) * (S0 : ℝ) ≤ 1001 * 10 ^ 7 * B1 := by
        calc L * (J : ℝ) * (S0 : ℝ)
            ≤ L * (1001 * M ^ (1 - z)) * (10 ^ 7 * M ^ (2 - 2 * z)) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hJ_hi hLpos.le) hS0_hi
                (𝒯               _) (by positivity)
          _ = 1001 * 10 ^ 7 * (L * (M ^ (1 - z) * M ^ (2 - 2 * z))) := by ring
          _ = 1001 * 10 ^ 7 * B1 := by rw [hM_prod_1_22]
      have hc : 19 * (3 * 10 ^ 10 + 1 : ℝ) + 16 * 1001 * 10 ^ 6 + 1001 * 10 ^ 7 ≤ 6.1 * 10 ^ 11 := by
        norm_num
      have hB0 : 0 ≤ B1 := by linarith
      linarith [mul_le_mul_of_nonneg_right hc hB0]
    calc ‖t‖ ≤ ((𝒵            (Fin I × Fin J) : ℝ) * max 1 ‖A‖) ^
            ((𝒵            (Fin R0 × Fin S0) : ℝ) /
              ((𝒵            (Fin I × Fin J) : ℝ) - 𝒵            (Fin R0 × Fin S0))) := ht_norm
      _ ≤ (𝒵            (Fin I × Fin J) : ℝ) * max 1 ‖A‖ := hrpow
      _ ≤ 𝒞        (M * I) * 𝒞        (18 * M * I + 16 * M * J * R0 + L * J * S0) :=
          mul_le_mul hIJ_exp hmaxA (by positivity) (by positivity)
      _ = 𝒞        (M * I + (18 * M * I + 16 * M * J * R0 + L * J * S0)) := (𝒰            _ _).symm
      _ ≤ 𝒞        (6.1 * 10 ^ 11 * B1) := 𝒬.mpr               hexp_sum
  -- Define p : ℕ → ℕ → ℤ and Q
  let p : ℕ → ℕ → ℤ := fun i j => if hi : i < I then if hj : j < J then t (⟨i, hi⟩, ⟨j, hj⟩) else 0 else 0
  have hp_ne : ∃ i < I, ∃ j < J, p i j ≠ 0 := by
    obtain ⟨ij, hij⟩ := Function.ne_iff.mp ht_ne
    refine ⟨ij.1.1, ij.1.2, ij.2.1, ij.2.2, ?_⟩
    simpa [p, ij.1.2, ij.2.2] using hij
  have hp_bd : ∀ i < I, ∀ j < J, |(p i j : ℝ)| ≤ 𝒞        (6.1 * 10 ^ 11 * B1) := by
    intro i hi j hj
    have h1 : p i j = t (⟨i, hi⟩, ⟨j, hj⟩) := by simp [p, hi, hj]
    rw [h1, ← 𝔵              ]
    exact (norm_le_pi_norm t (⟨i, hi⟩, ⟨j, hj⟩)).trans ht_norm_le
  let Q : ℕ → ℕ → ℚ := fun r s =>
    ∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
      (p i j : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i * u ^ (j * r) * v ^ (j * s)
  have hQ_zero : ∀ r < R0, ∀ s < S0, Q r s = 0 := by
    intro r hr s hs
    have huB0 : (uB : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
    have hvB0 : (vB : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
    have hden_ne0 : (uB : ℚ) ^ (J * R0) * (vB : ℚ) ^ (J * S0) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ huB0) (pow_ne_zero _ hvB0)
    have hmul0 : (uB : ℚ) ^ (J * R0) * (vB : ℚ) ^ (J * S0) * Q r s = 0 := by
      have hclear : (uB : ℚ) ^ (J * R0) * (vB : ℚ) ^ (J * S0) * Q r s =
          ((A.mulVec t (⟨r, hr⟩, ⟨s, hs⟩) : ℤ) : ℚ) := by
        rw [Matrix.mulVec_apply_eq_sum]
        dsimp [Q]
        rw [𝓐             ]
        have hsumI : ∑ i ∈ 𝒥            I,
            (uB : ℚ) ^ (J * R0) * (vB : ℚ) ^ (J * S0) *
              ∑ j ∈ 𝒥            J, (p i j : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i * u ^ (j * r) * v ^ (j * s) =
            ∑ i : Fin I, ∑ j : Fin J,
              (uB : ℚ) ^ (J * R0) * (vB : ℚ) ^ (J * S0) *
                ((p i.1 j.1 : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i.1 * u ^ (j.1 * r) * v ^ (j.1 * s)) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine 𝒻                rfl fun i _ => ?_
          rw [𝓐             , ← Fin.sum_univ_eq_sum_range]
        rw [hsumI]
        push_cast
        rw [𝕓                    ]
        refine 𝒻                rfl fun i _ => 𝒻                rfl fun j _ => ?_
        have hp_eq : p i.1 j.1 = t (i, j) := by simp [p, i.2, j.2]
        have hjr : j.1 * r ≤ J * R0 := 𝓊              j.2.le hr.le
        have hjs : j.1 * s ≤ J * S0 := 𝓊              j.2.le hs.le
        have hpow_u : (uB : ℚ) ^ (J * R0) * u ^ (j.1 * r) =
            (uA : ℚ) ^ (j.1 * r) * (uB : ℚ) ^ (J * R0 - j.1 * r) := by
          rw [hu_eq, div_pow]
          calc (uB : ℚ) ^ (J * R0) * ((uA : ℚ) ^ (j.1 * r) / (uB : ℚ) ^ (j.1 * r))
              = ((uB : ℚ) ^ (j.1 * r) * (uB : ℚ) ^ (J * R0 - j.1 * r)) *
                  ((uA : ℚ) ^ (j.1 * r) / (uB : ℚ) ^ (j.1 * r)) := by
                rw [← pow_add, 𝓑                 hjr]
            _ = (uA : ℚ) ^ (j.1 * r) * (uB : ℚ) ^ (J * R0 - j.1 * r) := by
                field_simp [huB0]
        have hpow_v : (vB : ℚ) ^ (J * S0) * v ^ (j.1 * s) =
            (vA : ℚ) ^ (j.1 * s) * (vB : ℚ) ^ (J * S0 - j.1 * s) := by
          rw [hv_eq, div_pow]
          calc (vB : ℚ) ^ (J * S0) * ((vA : ℚ) ^ (j.1 * s) / (vB : ℚ) ^ (j.1 * s))
              = ((vB : ℚ) ^ (j.1 * s) * (vB : ℚ) ^ (J * S0 - j.1 * s)) *
                  ((vA : ℚ) ^ (j.1 * s) / (vB : ℚ) ^ (j.1 * s)) := by
                rw [← pow_add, 𝓑                 hjs]
            _ = (vA : ℚ) ^ (j.1 * s) * (vB : ℚ) ^ (J * S0 - j.1 * s) := by
                field_simp [hvB0]
        rw [hp_eq]
        dsimp [A]
        push_cast
        calc (uB : ℚ) ^ (J * R0) * (vB : ℚ) ^ (J * S0) *
              ((t (i, j) : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i.1 * u ^ (j.1 * r) * v ^ (j.1 * s))
            = (t (i, j) : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i.1 *
                ((uB : ℚ) ^ (J * R0) * u ^ (j.1 * r)) * ((vB : ℚ) ^ (J * S0) * v ^ (j.1 * s)) := by
              ring
          _ = (t (i, j) : ℚ) * ((r : ℚ) + (s : ℚ) * m) ^ i.1 *
                ((uA : ℚ) ^ (j.1 * r) * (uB : ℚ) ^ (J * R0 - j.1 * r)) *
                ((vA : ℚ) ^ (j.1 * s) * (vB : ℚ) ^ (J * S0 - j.1 * s)) := by
              rw [hpow_u, hpow_v]
          _ = (((r : ℚ) + (s : ℚ) * m) ^ i.1 * (uA : ℚ) ^ (j.1 * r) *
                (uB : ℚ) ^ (J * R0 - j.1 * r) * (vA : ℚ) ^ (j.1 * s) *
                (vB : ℚ) ^ (J * S0 - j.1 * s)) * (t (i, j) : ℚ) := by ring
      rw [hclear, ht_mul]
      simp
    exact (mul_eq_zero.mp hmul0).resolve_left hden_ne0
  -- Zero lemma
  have huv_ne : u ^ m ≠ v := by
    intro heq
    have heqR : (u : ℝ) ^ m = (v : ℝ) := by exact_mod_cast heq
    have hlog := congrArg 𝒜        heqR
    rw [𝔙            ] at hlog
    have hΛ0 : Λ = 0 := by
      dsimp [Λ]
      rw [hlog, sub_self, abs_zero]
    linarith
  obtain ⟨r1, hr1, s1, hs1, hQ_ne⟩ :=
    zero_lemma hu0 hv0 hind hm huv_ne hI1 hJ1 hR1_1 hS1_1 hRS_zero hSJ_zero hSm_zero p hp_ne
  -- Liouville lower bound on |Q r1 s1|
  have hQ_low : 𝒞        (-4.7 * 10 ^ 11 * B1) ≤ |(Q r1 s1 : ℝ)| := by
    let Qint : ℤ := ∑ i ∈ 𝒥            I, ∑ j ∈ 𝒥            J,
      p i j * ((r1 : ℤ) + (s1 : ℤ) * m) ^ i * (uA : ℤ) ^ (j * r1) *
        (uB : ℤ) ^ (J * R1 - j * r1) * (vA : ℤ) ^ (j * s1) * (vB : ℤ) ^ (J * S1 - j * s1)
    have hQint_eq : (Qint : ℚ) = (uB : ℚ) ^ (J * R1) * (vB : ℚ) ^ (J * S1) * Q r1 s1 := by
      dsimp [Qint, Q]
      rw [𝓐             ]
      push_cast
      refine 𝒻                rfl fun i _ => ?_
      rw [𝓐             ]
      refine 𝒻                rfl fun j hj => ?_
      have hj_le : j ≤ J := (𝒪.mp                hj).le
      have hjr : j * r1 ≤ J * R1 := 𝓊              hj_le hr1.le
      have hjs : j * s1 ≤ J * S1 := 𝓊              hj_le hs1.le
      have huB0 : (uB : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
      have hvB0 : (vB : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
      have hpow_u : (uB : ℚ) ^ (J * R1) * u ^ (j * r1) =
          (uA : ℚ) ^ (j * r1) * (uB : ℚ) ^ (J * R1 - j * r1) := by
        rw [hu_eq, div_pow]
        calc (uB : ℚ) ^ (J * R1) * ((uA : ℚ) ^ (j * r1) / (uB : ℚ) ^ (j * r1))
            = ((uB : ℚ) ^ (j * r1) * (uB : ℚ) ^ (J * R1 - j * r1)) *
                ((uA : ℚ) ^ (j * r1) / (uB : ℚ) ^ (j * r1)) := by
              rw [← pow_add, 𝓑                 hjr]
          _ = (uA : ℚ) ^ (j * r1) * (uB : ℚ) ^ (J * R1 - j * r1) := by field_simp [huB0]
      have hpow_v : (vB : ℚ) ^ (J * S1) * v ^ (j * s1) =
          (vA : ℚ) ^ (j * s1) * (vB : ℚ) ^ (J * S1 - j * s1) := by
        rw [hv_eq, div_pow]
        calc (vB : ℚ) ^ (J * S1) * ((vA : ℚ) ^ (j * s1) / (vB : ℚ) ^ (j * s1))
            = ((vB : ℚ) ^ (j * s1) * (vB : ℚ) ^ (J * S1 - j * s1)) *
                ((vA : ℚ) ^ (j * s1) / (vB : ℚ) ^ (j * s1)) := by
              rw [← pow_add, 𝓑                 hjs]
          _ = (vA : ℚ) ^ (j * s1) * (vB : ℚ) ^ (J * S1 - j * s1) := by field_simp [hvB0]
      calc (p i j : ℚ) * ((r1 : ℚ) + (s1 : ℚ) * m) ^ i * (uA : ℚ) ^ (j * r1) *
            (uB : ℚ) ^ (J * R1 - j * r1) * (vA : ℚ) ^ (j * s1) * (vB : ℚ) ^ (J * S1 - j * s1)
          = (p i j : ℚ) * ((r1 : ℚ) + (s1 : ℚ) * m) ^ i *
              ((uA : ℚ) ^ (j * r1) * (uB : ℚ) ^ (J * R1 - j * r1)) *
              ((vA : ℚ) ^ (j * s1) * (vB : ℚ) ^ (J * S1 - j * s1)) := by ring
        _ = (p i j : ℚ) * ((r1 : ℚ) + (s1 : ℚ) * m) ^ i *
              ((uB : ℚ) ^ (J * R1) * u ^ (j * r1)) * ((vB : ℚ) ^ (J * S1) * v ^ (j * s1)) := by
            rw [← hpow_u, ← hpow_v]
        _ = (uB : ℚ) ^ (J * R1) * (vB : ℚ) ^ (J * S1) *
              ((p i j : ℚ) * ((r1 : ℚ) + (s1 : ℚ) * m) ^ i * u ^ (j * r1) * v ^ (j * s1)) := by
            ring
    have hQint_ne : Qint ≠ 0 := by
      intro h0
      rw [h0, 𝓳            ] at hQint_eq
      have huB0 : (uB : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
      have hvB0 : (vB : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
      have hden0 : (uB : ℚ) ^ (J * R1) * (vB : ℚ) ^ (J * S1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ huB0) (pow_ne_zero _ hvB0)
      exact hQ_ne ((mul_eq_zero.mp hQint_eq.symm).resolve_left hden0)
    have hQint_ge1 : (1 : ℝ) ≤ |(Qint : ℝ)| := by exact_mod_cast 𝔀              hQint_ne
    have hQint_R : (Qint : ℝ) = (uB : ℝ) ^ (J * R1) * (vB : ℝ) ^ (J * S1) * (Q r1 s1 : ℝ) := by
      have := congrArg (Rat.cast : ℚ → ℝ) hQint_eq
      push_cast at this
      exact this
    have hden_pos : 0 < (uB : ℝ) ^ (J * R1) * (vB : ℝ) ^ (J * S1) := by
      have : (0 : ℝ) < uB := by exact_mod_cast u.pos
      have : (0 : ℝ) < vB := by exact_mod_cast v.pos
      positivity
    have hden_le : (uB : ℝ) ^ (J * R1) * (vB : ℝ) ^ (J * S1) ≤ 𝒞        (4.7 * 10 ^ 11 * B1) := by
      have huB_pow : (uB : ℝ) ^ (J * R1) ≤ 𝒞        (16 * M * J * R1) := by
        calc (uB : ℝ) ^ (J * R1) ≤ (𝒞        (16 * M)) ^ (J * R1) :=
              pow_le_pow_left₀ (𝒯               _) huB_le _
          _ = 𝒞        (16 * M * J * R1) := by rw [← 𝒲               ]; push_cast; ring_nf
      have hvB_pow : (vB : ℝ) ^ (J * S1) ≤ 𝒞        (L * J * S1) := by
        calc (vB : ℝ) ^ (J * S1) ≤ (𝒞        L) ^ (J * S1) :=
              pow_le_pow_left₀ (𝒯               _) hvB_le _
          _ = 𝒞        (L * J * S1) := by rw [← 𝒲               ]; push_cast; ring_nf
      have hexp_den : 16 * M * J * R1 + L * J * S1 ≤ 4.7 * 10 ^ 11 * B1 := by
        have h1 : 16 * M * (J : ℝ) * (R1 : ℝ) ≤ 16 * 1001 * (1.6 * 10 ^ 7) * B1 := by
          calc 16 * M * (J : ℝ) * (R1 : ℝ)
              ≤ 16 * M * (1001 * M ^ (1 - z)) * (1.6 * 10 ^ 7 * L * M ^ (1 - 2 * z)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hJ_hi (by positivity)) hR1_hi
                  (𝒯               _) (by positivity)
            _ = 16 * 1001 * (1.6 * 10 ^ 7) * (L * (M ^ (1 - 2 * z) * M ^ (1 - z) * M)) := by ring
            _ = 16 * 1001 * (1.6 * 10 ^ 7) * B1 := by rw [hM_prod_12_1_1]
        have h2 : L * (J : ℝ) * (S1 : ℝ) ≤ 1001 * (2 * 10 ^ 8) * B1 := by
          calc L * (J : ℝ) * (S1 : ℝ)
              ≤ L * (1001 * M ^ (1 - z)) * (2 * 10 ^ 8 * M ^ (2 - 2 * z)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hJ_hi hLpos.le) hS1_hi
                  (𝒯               _) (by positivity)
            _ = 1001 * (2 * 10 ^ 8) * (L * (M ^ (1 - z) * M ^ (2 - 2 * z))) := by ring
            _ = 1001 * (2 * 10 ^ 8) * B1 := by rw [hM_prod_1_22]
        have hc : 16 * 1001 * (1.6 * 10 ^ 7 : ℝ) + 1001 * (2 * 10 ^ 8) ≤ 4.7 * 10 ^ 11 := by norm_num
        linarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ B1)]
      calc (uB : ℝ) ^ (J * R1) * (vB : ℝ) ^ (J * S1)
          ≤ 𝒞        (16 * M * J * R1) * 𝒞        (L * J * S1) :=
            mul_le_mul huB_pow hvB_pow (by positivity) (by positivity)
        _ = 𝒞        (16 * M * J * R1 + L * J * S1) := (𝒰            _ _).symm
        _ ≤ 𝒞        (4.7 * 10 ^ 11 * B1) := 𝒬.mpr               hexp_den
    rw [hQint_R, abs_mul, abs_of_pos hden_pos] at hQint_ge1
    calc 𝒞        (-4.7 * 10 ^ 11 * B1)
        = (𝒞        (4.7 * 10 ^ 11 * B1))⁻¹ := by
          rw [show -4.7 * 10 ^ 11 * B1 = -(4.7 * 10 ^ 11 * B1) by ring, 𝓖           ]
      _ ≤ ((uB : ℝ) ^ (J * R1) * (vB : ℝ) ^ (J * S1))⁻¹ := inv_anti₀ hden_pos hden_le
      _ ≤ |(Q r1 s1 : ℝ)| := by
          rw [inv_le_iff_one_le_mul₀' hden_pos]
          exact hQint_ge1
  exact analytic_extrap_contra hM100 hLpos_in hz1 hD hu hv hm hm_leR hlv hlog_u hmlog_u
    hcontra (by dsimp [R1]; omega) (by dsimp [S1]; omega) hr1 hs1 hR1_1 hR0_lt_m hJ_hi hI_hi
    hN0_lo hN0_hi hR1_hi hS1_hi hR1_L2 hS1_L p hp_bd hQ_zero hQ_low

theorem sol : OMA.R_Erdos375_erdos_375_variants_log_R1.H2 := by
  unfold OMA.R_Erdos375_erdos_375_variants_log_R1.H2
  set L0 := 𝒞        100
  set S0 := 𝒞        L0
  set B0 := 2 * S0 * (L0 ^ 16) ^ 𝓾        (L0 ^ 16)
  set D : ℝ := max (10 ^ 15) (𝒜        B0 / 3 + 1)
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD_15 : 10 ^ 15 ≤ D := le_max_left _ _
  have hD_B0 : 𝒜        B0 / 3 + 1 ≤ D := le_max_right _ _
  refine ⟨D, hD_pos, ?_⟩
  intro S hS27 z hz0 hz1 u v m hu hv hHu hHv hml hmu hlv hpos
  have hexp3 : 𝒞        3 < 27 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, 𝒲               ]
    calc (𝒞        1) ^ 3 < 3 ^ 3 :=
          pow_lt_pow_left₀ 𝓧                     (𝒩            1).le (by norm_num)
      _ = 27 := by norm_num
  have hL3 : 3 < 𝒜        S := by
    have h := 𝓜               (𝒩            3) (hexp3.trans hS27)
    rwa [𝓣           ] at h
  have hM1 : 1 < 𝒜        (𝒜        S) := by
    have h := 𝓜               (𝒩            1) (𝓧.trans                     hL3)
    rwa [𝓣           ] at h
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    rw [hm0, 𝓳            , abs_zero] at hml
    have hpos_rhs : 0 < 2 * 𝒜        S / 𝒜        (𝒜        S) := by positivity
    linarith
  let m1 : ℤ := if 0 < m then m else -m
  let u1 : ℚ := if 0 < m then u else u⁻¹
  have hm1_pos : 0 < m1 := by dsimp [m1]; split_ifs <;> omega
  have hu1_pos : 0 < u1 := by dsimp [u1]; split_ifs; exact hu; exact inv_pos.mpr hu
  have hm1_abs : |(m1 : ℝ)| = |(m : ℝ)| := by
    dsimp [m1]; split_ifs <;> simp [abs_neg]
  have hu1_ht : u1.num.natAbs + u1.den = u.num.natAbs + u.den := by
    dsimp [u1]; split_ifs
    · rfl
    · exact rat_inv_height hu
  have hHu1 : ((u1.num.natAbs + u1.den : ℕ) : ℝ) ≤ (𝒜        S) ^ 16 := by
    rw [hu1_ht]; exact hHu
  have hm1_lin : (m1 : ℝ) * 𝒜        (u1 : ℝ) = (m : ℝ) * 𝒜        (u : ℝ) := by
    dsimp [m1, u1]; split_ifs
    · rfl
    · push_cast; rw [𝓸           ]; ring
  rw [← hm1_lin] at hpos ⊢
  rw [← hm1_abs] at hml hmu
  by_cases hS_le : S ≤ S0
  · exact small_S_case hD_B0 hD_pos hS27 hS_le hz0 hz1 hu1_pos hv hm1_pos hHu1 hHv hmu hpos
  · push Not at hS_le
    have hSpos : 0 < S := lt_trans (𝒩            L0) hS_le
    have hL_gt : L0 < 𝒜        S := by
      have h := 𝓜               (𝒩            L0) hS_le
      rwa [𝓣           ] at h
    have hLpos : 0 < 𝒜        S := lt_trans (𝒩            100) hL_gt
    have hM100 : 100 ≤ 𝒜        (𝒜        S) := by
      have h := 𝓜               (𝒩            100) hL_gt
      rw [𝓣           ] at h
      exact h.le
    by_cases hm_small : (m1 : ℝ) ≤ 10 ^ 7 * 𝒜        S * (𝒜        (𝒜        S)) ^ (3 - 4 * z)
    · exact case_one_small_m hM100 hSpos hLpos hz0 hz1 hD_15 hu1_pos hv hm1_pos hHu1 hHv hm_small hpos
    · push Not at hm_small
      by_contra hcontra
      push Not at hcontra
      have hcases := wlog_pos_uv hM100 hSpos hLpos hz0 hz1 hD_15 hu1_pos hv hm1_pos hHu1 hHv hpos hcontra
      let u2 : ℚ := if 1 < u1 ∧ 1 < v then u1 else u1⁻¹
      let v2 : ℚ := if 1 < u1 ∧ 1 < v then v else v⁻¹
      have huv2 : 1 < u2 ∧ 1 < v2 := by
        dsimp [u2, v2]
        split_ifs with h
        · exact h
        · exact hcases.resolve_left h
      have hu2_ht : ((u2.num.natAbs + u2.den : ℕ) : ℝ) ≤ (𝒜        S) ^ 16 := by
        dsimp [u2]; split_ifs
        · exact hHu1
        · rw [rat_inv_height hu1_pos]; exact hHu1
      have hv2_ht : ((v2.num.natAbs + v2.den : ℕ) : ℝ) ≤ S := by
        dsimp [v2]; split_ifs
        · exact hHv
        · rw [rat_inv_height hv]; exact hHv
      have hlv2 : |𝒜        (v2 : ℝ)| ≤ 𝒜        S / 𝒜        (𝒜        S) *
          𝒞        (-(𝒜        (𝒜        S)) ^ z) := by
        dsimp [v2]; split_ifs
        · exact hlv
        · simpa [Rat.cast_inv, 𝓸           , abs_neg] using hlv
      have hform2 : |(m1 : ℝ) * 𝒜        (u2 : ℝ) - 𝒜        (v2 : ℝ)| =
          |(m1 : ℝ) * 𝒜        (u1 : ℝ) - 𝒜        (v : ℝ)| := by
        dsimp [u2, v2]; split_ifs
        · rfl
        · push_cast; rw [𝓸           , 𝓸           , show (m1 : ℝ) * -𝒜        (u1 : ℝ) - -𝒜        (v : ℝ) =
            -((m1 : ℝ) * 𝒜        (u1 : ℝ) - 𝒜        (v : ℝ)) by ring, abs_neg]
      rw [← hform2] at hpos hcontra
      obtain ⟨hlog_u2, hmlog_u2⟩ := log_u_le_of_pos hM100 hLpos hz0 hz1 hD_15 huv2.1 hm1_pos hml hlv2 hcontra
      have hind2 := mult_indep_of_contra hM100 hLpos hz0 hz1 hD_15 huv2.1 huv2.2 hm1_pos hu2_ht hpos hcontra
      exact case_two_large_m hM100 hSpos hLpos hz0 hz1 hD_15 huv2.1 huv2.2 hm1_pos hu2_ht hv2_ht hmu
        hlv2 hlog_u2 hmlog_u2 hind2 hm_small hpos hcontra

end SiegelAndMain

end OMA.Erdos375LogR1H2

theorem OMA.solution : OMA.R_Erdos375_erdos_375_variants_log_R1.H2 := OMA.Erdos375LogR1H2.sol
