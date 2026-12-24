import FormalConjectures.ErdosProblems.«1043»
open Bool renaming true_eq_false → 𝓌,and_eq_true → 𝓒,false_eq_true → 𝕆
open Complex renaming re → 𝒡,im → 𝒢,continuous_re → 𝒤,continuous_im → 𝒥,continuous_ofReal → 𝒴,I → 𝒹,abs_re_le_norm → 𝓂,ext → 𝓏,norm_I → 𝓱,inner → 𝓹,sub_re → 𝔗,sub_im → 𝔘,normSq_eq_norm_sq → 𝔙,normSq_apply → 𝔚,abs_im_le_norm → 𝔛
open ENNReal renaming ofReal → 𝒾,toReal_nonneg → 𝓅,toReal_mono → 𝓇,toReal_lt_toReal → 𝓗,toReal_ofReal → 𝓛,toReal_one → 𝓧,toReal_zero → 𝔌,toReal_sum → 𝔍,toReal_ofNat → 𝔎,toReal_mul → 𝔏,toReal_div → 𝔐,toReal_add → 𝔑,ofReal_ne_top → 𝔒,inv_mul_cancel → 𝔓,coe_toReal → 𝔔,coe_ne_top → 𝔕,add_ne_top → 𝔖
open Finset renaming sum_congr → 𝒠,mul_sum → 𝒦,Ioi → 𝒧,sum_add_distrib → 𝒩,univ → 𝒳,mem_univ → 𝒽,sum_comm → 𝓃,sum_eq_zero → 𝓊,sum_le_sum → 𝓋,mem_erase → 𝓐,mem_Ioi → 𝓔,sum_neg_distrib → 𝓚,mul_prod_erase → 𝓡,sum_eq_single → 𝓣,sum_const → 𝓰,sum_mul → 𝓸,sum_nonneg → 𝔡,sum_div → 𝔢,prod_ne_zero_iff → 𝔣,prod_le_prod → 𝔤,prod_eq_one → 𝔥,card_univ → 𝔦,card_filter → 𝔧
open Fintype renaming sum_bool → 𝓍,sum_prod_type → 𝓙,card_fin → 𝓮,sum_mul_sum → 𝔊,card_perm → 𝔋
open Function renaming comp_def → 𝒱,comp_apply → 𝓠,Injective → 𝓢
open Int renaming negSucc → 𝒜,ofNat → 𝒝,natAbs → 𝒬,natCast_nonneg → 𝒻,ofNat_eq_natCast → 𝓉,abs_eq_natAbs → 𝓷,ediv_nonneg → 𝓽,ediv_mul_le → 𝓾,cast_zero → 𝔄
open List renaming length_cons → 𝒵,all_append → 𝒺,take_succ_cons → 𝓬,drop_succ_cons → 𝓭,getElem_mem → 𝓵,all_eq_true → 𝓶,all_cons → 𝔂,take_length → 𝕂,getElem_cons_succ → 𝕃,foldl_cons → 𝕄,cons_append → 𝕅
open Matrix renaming vandermonde → 𝓪,det_vandermonde_ne_zero_iff → 𝔜,det_vandermonde → 𝔝,det_eval_matrixOfPolynomials_eq_det_vandermonde → 𝔞,det_apply → 𝔟
open MeasureTheory renaming volume → 𝒯
open Nat renaming lt_of_succ_lt_succ → 𝓥,eq_zero_of_le_zero → 𝓦,mul_le_mul_left → 𝓯,lt_succ_of_le → 𝓴,factorial → 𝔃,add_comm → 𝔆
open Nat.succ renaming injEq → 𝓑
open Real renaming log → 𝒞,sin → 𝒣,pi_pos → 𝒨,norm_eq_abs → 𝒪,log_mul → 𝒭,log_pow → 𝒰,log_le_log → 𝒲,measurable_log → 𝒶,hasDerivAt_sin → 𝒷,continuous_sin → 𝒸,hasDerivAt_cos → 𝒿,continuous_cos → 𝓀,dist_eq → 𝓆,cos → 𝓈,log_abs → 𝓎,pi_ne_zero → 𝓓,log_le_sub_one_of_pos → 𝓘,sin_ne_zero_iff → 𝓩,neg_one_le_cos → 𝓫,volume_Ioo → 𝓻,volume_Ioc → 𝓼,log_prod → 𝔁,arccos → 𝔅,volume_Icc → 𝔬,strictAntiOn_cos → 𝔭,sin_sq_add_cos_sq → 𝔮,sin_pi_sub → 𝔯,sin_neg → 𝔰,pi_lt_d4 → 𝔱,pi_gt_d4 → 𝔲,log_one → 𝔳,log_nonpos → 𝔴,log_lt_log → 𝔵,log_div → 𝔶,cos_two_mul → 𝔷,cos_sub_cos → 𝔸,cos_pi_sub → 𝔹,cos_pi_div_two → 𝔺,cos_le_one → 𝔾,cos_arccos → 𝔿,arccos_nonneg → 𝕀,arccos_le_pi → 𝕁
open Set renaming inter_subset_right → 𝒼,disjoint_left → 𝓁,indicator_of_notMem → 𝓄,singleton_prod_singleton → 𝓖,indicator → 𝓜,inter_subset_left → 𝓨,mem_singleton → 𝓳,mem_preimage → 𝓺,univ → 𝓿


-- Problem: Erdős Problem 1043 — weak
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1043.lean:71 (declaration Erdos1043.erdos_1043.variants.weak)
-- Credit: @Jakeybakeypants (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section Erdos1043WeakProof

open MeasureTheory Polynomial Set Filter

-- ============================================================================
-- Section 1: Elementary real, trigonometric, and log-integral inequalities
-- ============================================================================

private lemma log_one_add_ge_rat {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ 𝒞 (1 + t) := by
  let g : ℝ → ℝ := fun x => 𝒞 (1 + x) - 2 * x / (2 + x)
  have hg_mono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ContinuousOn.sub ?_ ?_
      · refine (continuous_const.add continuous_id).continuousOn.log ?_
        intro x hx
        have hx0 : 0 ≤ x := mem_Ici.mp hx
        change 1 + x ≠ 0
        linarith
      · refine (continuous_const.mul continuous_id).continuousOn.div
          (continuous_const.add continuous_id).continuousOn ?_
        intro x hx
        have hx0 : 0 ≤ x := mem_Ici.mp hx
        change 2 + x ≠ 0
        linarith
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      have h1 : HasDerivAt (fun y => 𝒞 (1 + y)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).log (by change 1 + x ≠ 0; linarith)
      have h2 : HasDerivAt (fun y => 2 * y / (2 + y)) (4 / (2 + x) ^ 2) x := by
        have hd := ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2)
          (by change 2 + x ≠ 0; linarith)
        simp only [id_eq] at hd
        refine hd.congr_deriv ?_
        have hx2 : 2 + x ≠ 0 := by linarith
        field_simp
        ring
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      have h1 : HasDerivAt (fun y => 𝒞 (1 + y)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).log (by change 1 + x ≠ 0; linarith)
      have h2 : HasDerivAt (fun y => 2 * y / (2 + y)) (4 / (2 + x) ^ 2) x := by
        have hd := ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2)
          (by change 2 + x ≠ 0; linarith)
        simp only [id_eq] at hd
        refine hd.congr_deriv ?_
        have hx2 : 2 + x ≠ 0 := by linarith
        field_simp
        ring
      have hg : HasDerivAt g (1 / (1 + x) - 4 / (2 + x) ^ 2) x := h1.sub h2
      rw [hg.deriv]
      have hx1 : 1 + x ≠ 0 := by linarith
      have hx2 : 2 + x ≠ 0 := by linarith
      have hd : 1 / (1 + x) - 4 / (2 + x) ^ 2 = x ^ 2 / ((1 + x) * (2 + x) ^ 2) := by
        field_simp
        ring
      rw [hd]
      positivity
  have hle := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [g, add_zero, 𝔳, mul_zero, zero_div, sub_zero] at hle
  linarith

private lemma half_log_one_add_sq_ge (r : ℝ) :
    r ^ 2 / (2 + r ^ 2) ≤ (1 / 2 : ℝ) * 𝒞 (1 + r ^ 2) := by
  have h := log_one_add_ge_rat (sq_nonneg r)
  have h2 : 2 * r ^ 2 / (2 + r ^ 2) = 2 * (r ^ 2 / (2 + r ^ 2)) := by ring
  rw [h2] at h
  linarith

private lemma half_log_amgm_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a - b) / (a + b)) ^ 2 ≤ (1 / 2 : ℝ) * 𝒞 ((a ^ 2 + b ^ 2) / (2 * a * b)) := by
  have ht : 0 ≤ (a - b) ^ 2 / (2 * a * b) := by positivity
  have h := log_one_add_ge_rat ht
  have hid1 : 1 + (a - b) ^ 2 / (2 * a * b) = (a ^ 2 + b ^ 2) / (2 * a * b) := by
    field_simp
    ring
  have hid2 : 2 * ((a - b) ^ 2 / (2 * a * b)) / (2 + (a - b) ^ 2 / (2 * a * b)) =
      2 * ((a - b) / (a + b)) ^ 2 := by
    field_simp
    ring
  rw [hid1, hid2] at h
  linarith

private lemma nonneg_of_deriv_nonneg {u v : ℝ → ℝ} (hu : Continuous u)
    (hdv : ∀ t, HasDerivAt u (v t) t) (hu0 : u 0 = 0)
    (hvpos : ∀ t ≥ 0, v t ≥ 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u t := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hu.continuousOn
    (fun y _ => (hdv y).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hdv y).deriv]; exact hvpos y (le_of_lt (by simpa [interior_Ici] using hy)))
  simpa [hu0] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

private lemma sin_taylor5_bound {x : ℝ} (hx : 0 ≤ x) :
    |𝒣 x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ x ^ 7 / 5040 := by
  have h1l : ∀ t ≥ 0, 0 ≤ 𝒣 t + t := fun t ht =>
    nonneg_of_deriv_nonneg (𝒸.add continuous_id)
      (fun y => (𝒷 y).add (hasDerivAt_id y))
      (by simp) (fun y _ => by linarith [𝓫 y]) ht
  have h1u : ∀ t ≥ 0, 0 ≤ t - 𝒣 t := fun t ht =>
    nonneg_of_deriv_nonneg (continuous_id.sub 𝒸)
      (fun y => (hasDerivAt_id y).sub (𝒷 y))
      (by simp) (fun y _ => by linarith [𝔾 y]) ht
  have h2l : ∀ t ≥ 0, 0 ≤ 𝓈 t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg
      (𝓀.sub (continuous_const.sub ((continuous_pow 2).div_const 2)))
      (fun y => ((𝒿 y).sub
        ((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv (by ring))
      (by simp) h1u ht
  have h2u : ∀ t ≥ 0, 0 ≤ (1 + t ^ 2 / 2) - 𝓈 t := fun t ht =>
    nonneg_of_deriv_nonneg
      ((continuous_const.add ((continuous_pow 2).div_const 2)).sub 𝓀)
      (fun y => (((hasDerivAt_const y 1).add
        ((hasDerivAt_pow 2 y).div_const 2)).sub (𝒿 y)).congr_deriv (by ring))
      (by simp) h1l ht
  have h3l : ∀ t ≥ 0, 0 ≤ 𝒣 t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg
      (𝒸.sub (continuous_id.sub ((continuous_pow 3).div_const 6)))
      (fun y => ((𝒷 y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv (by ring))
      (by simp) h2l ht
  have h4u : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - 𝓈 t := fun t ht =>
    nonneg_of_deriv_nonneg
      (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub 𝓀)
      (fun y => ((((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (𝒿 y)).congr_deriv (by ring))
      (by simp) h3l ht
  have h5u : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - 𝒣 t := fun t ht =>
    nonneg_of_deriv_nonneg
      (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub 𝒸)
      (fun y => ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (𝒷 y)).congr_deriv (by ring))
      (by simp) h4u ht
  have h6l : ∀ t ≥ 0, 0 ≤ 𝓈 t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht =>
    nonneg_of_deriv_nonneg
      (𝓀.sub (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub ((continuous_pow 6).div_const 720)))
      (fun y => ((𝒿 y).sub
        ((((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub
          ((hasDerivAt_pow 6 y).div_const 720))).congr_deriv (by ring))
      (by simp) h5u ht
  have h7l : ∀ t ≥ 0, 0 ≤ 𝒣 t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht =>
    nonneg_of_deriv_nonneg
      (𝒸.sub (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub ((continuous_pow 7).div_const 5040)))
      (fun y => ((𝒷 y).sub
        ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 5 y).div_const 120)).sub
          ((hasDerivAt_pow 7 y).div_const 5040))).congr_deriv (by ring))
      (by simp) h6l ht
  have hlo := h7l x hx
  have hhi := h5u x hx
  rw [abs_le]
  constructor <;> linarith [pow_nonneg hx 7]

noncomputable def alphaFn (t : ℝ) : ℝ := (1 - 𝓈 (Real.pi * t)) / 2

private lemma alphaFn_eq_sin_sq (t : ℝ) :
    alphaFn t = 𝒣 (Real.pi * t / 2) ^ 2 := by
  unfold alphaFn
  have h1 := 𝔷 (Real.pi * t / 2)
  have h2 := 𝔮 (Real.pi * t / 2)
  have h3 : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
  rw [h3] at h1
  linarith

private lemma alphaFn_mem_Icc (t : ℝ) : alphaFn t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [alphaFn_eq_sin_sq]; exact sq_nonneg _
  · unfold alphaFn; linarith [𝓫 (Real.pi * t)]

private lemma alphaFn_strictMonoOn : StrictMonoOn alphaFn (Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  unfold alphaFn
  have hcos : 𝓈 (Real.pi * t₂) < 𝓈 (Real.pi * t₁) := by
    apply 𝔭
    · exact ⟨mul_nonneg 𝒨.le ht₁.1, mul_le_of_le_one_right 𝒨.le ht₁.2⟩
    · exact ⟨mul_nonneg 𝒨.le ht₂.1, mul_le_of_le_one_right 𝒨.le ht₂.2⟩
    · exact mul_lt_mul_of_pos_left hlt 𝒨
  linarith

private lemma alphaFn_symm (t : ℝ) : alphaFn (1 - t) = 1 - alphaFn t := by
  unfold alphaFn
  rw [mul_sub, mul_one, 𝔹]
  ring

private lemma alphaFn_rat_bounds_box (q lo hi : ℚ) (hq0 : 0 ≤ q)
    (hlo : (((((3.1415 : ℚ) * q / 2) - ((3.1416 : ℚ) * q / 2) ^ 3 / 6 +
        ((3.1415 : ℚ) * q / 2) ^ 5 / 120 - ((3.1416 : ℚ) * q / 2) ^ 7 / 5040) ^ 2) ≥ lo))
    (hhi : (((((3.1416 : ℚ) * q / 2) - ((3.1415 : ℚ) * q / 2) ^ 3 / 6 +
        ((3.1416 : ℚ) * q / 2) ^ 5 / 120 + ((3.1416 : ℚ) * q / 2) ^ 7 / 5040) ^ 2) ≤ hi))
    (hpos : 0 ≤ (3.1415 : ℚ) * q / 2 - ((3.1416 : ℚ) * q / 2) ^ 3 / 6 +
        ((3.1415 : ℚ) * q / 2) ^ 5 / 120 - ((3.1416 : ℚ) * q / 2) ^ 7 / 5040) :
    (lo : ℝ) ≤ alphaFn q ∧ alphaFn q ≤ (hi : ℝ) := by
  rw [alphaFn_eq_sin_sq]
  let x : ℝ := Real.pi * (q : ℝ) / 2
  let xlo : ℝ := ((3.1415 : ℚ) * q / 2 : ℚ)
  let xhi : ℝ := ((3.1416 : ℚ) * q / 2 : ℚ)
  have hq0r : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hxlo0 : 0 ≤ xlo := by dsimp [xlo]; push_cast; positivity
  have hxlo_le : xlo ≤ x := by
    dsimp [xlo, x]; push_cast; have := 𝔲; nlinarith
  have hxhi_le : x ≤ xhi := by
    dsimp [xhi, x]; push_cast; have := 𝔱; nlinarith
  have hx0 : 0 ≤ x := le_trans hxlo0 hxlo_le
  have hxhi0 : 0 ≤ xhi := le_trans hx0 hxhi_le
  have hpow3 : x ^ 3 ≤ xhi ^ 3 := pow_le_pow_left₀ hx0 hxhi_le 3
  have hpow3_lo : xlo ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hxlo0 hxlo_le 3
  have hpow5_lo : xlo ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ hxlo0 hxlo_le 5
  have hpow5_hi : x ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx0 hxhi_le 5
  have hpow7 : x ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 hxhi_le 7
  have hbd := sin_taylor5_bound hx0
  rw [abs_le] at hbd
  have hpos_r : 0 ≤ xlo - xhi ^ 3 / 6 + xlo ^ 5 / 120 - xhi ^ 7 / 5040 := by
    dsimp [xlo, xhi]; exact_mod_cast hpos
  have h_s_lo : xlo - xhi ^ 3 / 6 + xlo ^ 5 / 120 - xhi ^ 7 / 5040 ≤ 𝒣 x := by linarith [hbd.1]
  have h_s_hi : 𝒣 x ≤ xhi - xlo ^ 3 / 6 + xhi ^ 5 / 120 + xhi ^ 7 / 5040 := by linarith [hbd.2]
  have hsq_lo : (xlo - xhi ^ 3 / 6 + xlo ^ 5 / 120 - xhi ^ 7 / 5040) ^ 2 ≤ 𝒣 x ^ 2 :=
    pow_le_pow_left₀ hpos_r h_s_lo 2
  have hsq_hi : 𝒣 x ^ 2 ≤ (xhi - xlo ^ 3 / 6 + xhi ^ 5 / 120 + xhi ^ 7 / 5040) ^ 2 :=
    pow_le_pow_left₀ (le_trans hpos_r h_s_lo) h_s_hi 2
  have hlo_r : (lo : ℝ) ≤ (xlo - xhi ^ 3 / 6 + xlo ^ 5 / 120 - xhi ^ 7 / 5040) ^ 2 := by
    dsimp [xlo, xhi]; exact_mod_cast hlo
  have hhi_r : (xhi - xlo ^ 3 / 6 + xhi ^ 5 / 120 + xhi ^ 7 / 5040) ^ 2 ≤ (hi : ℝ) := by
    dsimp [xlo, xhi]; exact_mod_cast hhi
  exact ⟨le_trans hlo_r hsq_lo, le_trans hsq_hi hhi_r⟩

private lemma alphaFn_bound_1 :
    (846 / 10000 : ℝ) ≤ alphaFn (188 / 1000 : ℚ) ∧ alphaFn (188 / 1000 : ℚ) ≤ 848 / 10000 := by
  simpa using alphaFn_rat_bounds_box (188 / 1000) (846 / 10000) (848 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma alphaFn_bound_2 :
    (1657 / 10000 : ℝ) ≤ alphaFn (267 / 1000 : ℚ) ∧ alphaFn (267 / 1000 : ℚ) ≤ 1659 / 10000 := by
  simpa using alphaFn_rat_bounds_box (267 / 1000) (1657 / 10000) (1659 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma alphaFn_bound_3 :
    (2440 / 10000 : ℝ) ≤ alphaFn (329 / 1000 : ℚ) ∧ alphaFn (329 / 1000 : ℚ) ≤ 2442 / 10000 := by
  simpa using alphaFn_rat_bounds_box (329 / 1000) (2440 / 10000) (2442 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma alphaFn_bound_4 :
    (3188 / 10000 : ℝ) ≤ alphaFn (382 / 1000 : ℚ) ∧ alphaFn (382 / 1000 : ℚ) ≤ 3190 / 10000 := by
  simpa using alphaFn_rat_bounds_box (382 / 1000) (3188 / 10000) (3190 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma alphaFn_bound_5 :
    (3893 / 10000 : ℝ) ≤ alphaFn (429 / 1000 : ℚ) ∧ alphaFn (429 / 1000 : ℚ) ≤ 3895 / 10000 := by
  simpa using alphaFn_rat_bounds_box (429 / 1000) (3893 / 10000) (3895 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma alphaFn_bound_6 :
    (4513 / 10000 : ℝ) ≤ alphaFn (469 / 1000 : ℚ) ∧ alphaFn (469 / 1000 : ℚ) ≤ 4515 / 10000 := by
  simpa using alphaFn_rat_bounds_box (469 / 1000) (4513 / 10000) (4515 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma integral_log_abs_alpha_sub {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun t => 𝒞 |alphaFn t - c|) (Ioo 0 1) volume ∧
    (∫ t in Ioo (0 : ℝ) 1, 𝒞 |alphaFn t - c|) = -2 * 𝒞 2 := by
  let s : ℝ := 𝔅 (1 - 2 * c) / Real.pi
  have hc_cos : 1 - 2 * c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (𝕀 _) 𝒨.le,
      (div_le_one 𝒨).mpr (𝕁 _)⟩
  have hcs : alphaFn s = c := by
    unfold alphaFn
    rw [show Real.pi * s = 𝔅 (1 - 2 * c) by dsimp [s]; field_simp [𝓓], 𝔿 hc_cos.1 hc_cos.2]
    ring
  have hdiff : ∀ t : ℝ, alphaFn t - c = 𝒣 (Real.pi * (t + s) / 2) * 𝒣 (Real.pi * (t - s) / 2) := by
    intro t
    rw [← hcs]
    unfold alphaFn
    have hsub := 𝔸 (Real.pi * t) (Real.pi * s)
    have ha : (Real.pi * t + Real.pi * s) / 2 = Real.pi * (t + s) / 2 := by ring
    have hb : (Real.pi * t - Real.pi * s) / 2 = Real.pi * (t - s) / 2 := by ring
    rw [ha, hb] at hsub
    linarith
  have hsplit_ae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), 𝒞 |alphaFn t - c| = 𝒞 (𝒣 (Real.pi * (t + s) / 2)) + 𝒞 (𝒣 (Real.pi * (t - s) / 2)) := by
    have hnull : ({s} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply₀ (NullMeasurableSet.of_null (measure_singleton s))]
      exact measure_mono_null inter_subset_left (measure_singleton s)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnull] with t ht hne
    have hts_ne : t ≠ s := by simpa using hne
    rw [hdiff t, abs_mul, 𝒭]
    · rw [𝓎, 𝓎]
    · rw [abs_ne_zero]
      apply 𝓩.mpr
      intro k hk
      have h1 : 0 < Real.pi * (t + s) / 2 := by nlinarith [𝒨, ht.1, hs_mem.1]
      have h2 : Real.pi * (t + s) / 2 < Real.pi := by nlinarith [𝒨, ht.2, hs_mem.2]
      rcases le_or_gt k 0 with hk0 | hk1
      · have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk0) 𝒨.le
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have : Real.pi ≤ (k : ℝ) * Real.pi := le_mul_of_one_le_left 𝒨.le this
        linarith
    · rw [abs_ne_zero]
      apply 𝓩.mpr
      intro k hk
      have h1 : -(Real.pi / 2) < Real.pi * (t - s) / 2 := by nlinarith [𝒨, ht.1, hs_mem.2]
      have h2 : Real.pi * (t - s) / 2 < Real.pi / 2 := by nlinarith [𝒨, ht.2, hs_mem.1]
      have hk0 : k = 0 := by
        by_contra hk0
        rcases lt_or_gt_of_ne hk0 with hkn | hkp
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkn
          have : (k : ℝ) * Real.pi ≤ -Real.pi := by nlinarith [𝒨]
          linarith [𝒨]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hkp
          have : Real.pi ≤ (k : ℝ) * Real.pi := le_mul_of_one_le_left 𝒨.le this
          linarith [𝒨]
      subst hk0
      simp only [𝔄, zero_mul] at hk
      have : t - s = 0 := by
        have := div_eq_zero_iff.mp hk.symm
        rcases this with h0 | h0
        · exact (mul_eq_zero.mp h0).resolve_left 𝓓
        · norm_num at h0
      exact hts_ne (sub_eq_zero.mp this)
  have hpne : (Real.pi / 2 : ℝ) ≠ 0 := by positivity
  have hint1 : IntervalIntegrable (fun t => 𝒞 (𝒣 (Real.pi * (t + s) / 2))) volume 0 1 := by
    have hadd : IntervalIntegrable (fun u => (𝒞 ∘ 𝒣) (u + Real.pi * s / 2)) volume 0 (Real.pi / 2) := by
      have hbase := intervalIntegrable_log_sin (a := Real.pi * s / 2) (b := Real.pi / 2 + Real.pi * s / 2)
      simpa using hbase.comp_add_right (Real.pi * s / 2)
    have hmul : IntervalIntegrable (fun t => (𝒞 ∘ 𝒣) (Real.pi / 2 * t + Real.pi * s / 2)) volume 0 1 := by
      simpa [div_self hpne] using hadd.comp_mul_left (c := Real.pi / 2)
    refine hmul.congr_ae ?_
    filter_upwards with t
    simp only [𝓠]
    congr 2; ring
  have hint2 : IntervalIntegrable (fun t => 𝒞 (𝒣 (Real.pi * (t - s) / 2))) volume 0 1 := by
    have hadd : IntervalIntegrable (fun u => (𝒞 ∘ 𝒣) (u + (-Real.pi * s / 2))) volume 0 (Real.pi / 2) := by
      have hbase := intervalIntegrable_log_sin (a := -Real.pi * s / 2) (b := Real.pi / 2 + (-Real.pi * s / 2))
      simpa using hbase.comp_add_right (-Real.pi * s / 2)
    have hmul : IntervalIntegrable (fun t => (𝒞 ∘ 𝒣) (Real.pi / 2 * t + (-Real.pi * s / 2))) volume 0 1 := by
      simpa [div_self hpne] using hadd.comp_mul_left (c := Real.pi / 2)
    refine hmul.congr_ae ?_
    filter_upwards with t
    simp only [𝓠]
    congr 2; ring
  have hint_sum : IntervalIntegrable
      (fun t => 𝒞 (𝒣 (Real.pi * (t + s) / 2)) + 𝒞 (𝒣 (Real.pi * (t - s) / 2))) volume 0 1 := hint1.add hint2
  have hint_Ioo_sum : IntegrableOn
      (fun t => 𝒞 (𝒣 (Real.pi * (t + s) / 2)) + 𝒞 (𝒣 (Real.pi * (t - s) / 2))) (Ioo 0 1) volume :=
    hint_sum.1.mono_set Ioo_subset_Ioc_self
  have hint_Ioo : IntegrableOn (fun t => 𝒞 |alphaFn t - c|) (Ioo 0 1) volume :=
    hint_Ioo_sum.congr_fun_ae (Filter.EventuallyEq.symm hsplit_ae)
  refine ⟨hint_Ioo, ?_⟩
  calc ∫ t in Ioo (0 : ℝ) 1, 𝒞 |alphaFn t - c|
      = ∫ t in Ioo (0 : ℝ) 1, (𝒞 (𝒣 (Real.pi * (t + s) / 2)) + 𝒞 (𝒣 (Real.pi * (t - s) / 2))) := integral_congr_ae hsplit_ae
    _ = ∫ t in (0 : ℝ)..1, (𝒞 (𝒣 (Real.pi * (t + s) / 2)) + 𝒞 (𝒣 (Real.pi * (t - s) / 2))) := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    _ = (∫ t in (0 : ℝ)..1, 𝒞 (𝒣 (Real.pi * (t + s) / 2))) +
        (∫ t in (0 : ℝ)..1, 𝒞 (𝒣 (Real.pi * (t - s) / 2))) :=
        intervalIntegral.integral_add hint1 hint2
    _ = (Real.pi / 2)⁻¹ * (∫ u in (Real.pi * s / 2)..(Real.pi * (1 + s) / 2), 𝒞 (𝒣 u)) +
        (Real.pi / 2)⁻¹ * (∫ u in (-Real.pi * s / 2)..(Real.pi * (1 - s) / 2), 𝒞 (𝒣 u)) := by
        congr 1
        · have h1 := intervalIntegral.integral_comp_mul_add (fun u => 𝒞 (𝒣 u)) hpne (Real.pi * s / 2) (a := (0 : ℝ)) (b := 1)
          simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at h1
          rw [show Real.pi / 2 + Real.pi * s / 2 = Real.pi * (1 + s) / 2 by ring] at h1
          convert h1 using 2
          ext t; congr 2; ring
        · have h2 := intervalIntegral.integral_comp_mul_add (fun u => 𝒞 (𝒣 u)) hpne (-Real.pi * s / 2) (a := (0 : ℝ)) (b := 1)
          simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at h2
          rw [show Real.pi / 2 + -Real.pi * s / 2 = Real.pi * (1 - s) / 2 by ring] at h2
          convert h2 using 2
          ext t; congr 2; ring
    _ = (Real.pi / 2)⁻¹ * ((∫ u in (Real.pi * s / 2)..(Real.pi * (1 + s) / 2), 𝒞 (𝒣 u)) +
          ((∫ u in (0 : ℝ)..(Real.pi * s / 2), 𝒞 (𝒣 u)) +
           (∫ u in (Real.pi * (1 + s) / 2)..Real.pi, 𝒞 (𝒣 u)))) := by
        rw [← mul_add]; congr 1; congr 1
        have hs1 : ∫ u in (-Real.pi * s / 2)..(Real.pi * (1 - s) / 2), 𝒞 (𝒣 u) =
            (∫ u in (-Real.pi * s / 2)..0, 𝒞 (𝒣 u)) +
            (∫ u in (0 : ℝ)..(Real.pi * (1 - s) / 2), 𝒞 (𝒣 u)) :=
          (intervalIntegral.integral_add_adjacent_intervals intervalIntegrable_log_sin intervalIntegrable_log_sin).symm
        rw [hs1]; congr 1
        · have hneg := intervalIntegral.integral_comp_neg (fun u => 𝒞 (𝒣 u)) (a := -Real.pi * s / 2) (b := 0)
          simp only [neg_zero] at hneg
          rw [show -(-Real.pi * s / 2) = Real.pi * s / 2 by ring] at hneg
          rw [← hneg]
          refine intervalIntegral.integral_congr (fun u _ => ?_)
          rw [𝔰, ← 𝓎 (-𝒣 u), abs_neg, 𝓎]
        · have hpi := intervalIntegral.integral_comp_sub_left (fun u => 𝒞 (𝒣 u)) Real.pi (a := Real.pi * (1 + s) / 2) (b := Real.pi)
          rw [sub_self, show Real.pi - Real.pi * (1 + s) / 2 = Real.pi * (1 - s) / 2 by ring] at hpi
          rw [← hpi]
          refine intervalIntegral.integral_congr (fun u _ => ?_)
          rw [𝔯]
    _ = (Real.pi / 2)⁻¹ * (∫ u in (0 : ℝ)..Real.pi, 𝒞 (𝒣 u)) := by
        congr 1
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_log_sin (a := 0) (b := Real.pi * s / 2))
          (intervalIntegrable_log_sin (a := Real.pi * s / 2) (b := Real.pi * (1 + s) / 2))
        have hb := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_log_sin (a := 0) (b := Real.pi * (1 + s) / 2))
          (intervalIntegrable_log_sin (a := Real.pi * (1 + s) / 2) (b := Real.pi))
        dsimp only [𝒱] at ha hb
        linarith
    _ = -2 * 𝒞 2 := by
        rw [integral_log_sin_zero_pi]
        field_simp [𝓓]

-- ============================================================================
-- Section 2: Compactness and Vandermonde capacity bound on levelSet f
-- ============================================================================

private lemma isCompact_levelSet {f : ℂ[X]} (hf : f.Monic) (hd : 1 ≤ f.degree) :
    IsCompact (Erdos1043.levelSet f) := by
  have hclosed : IsClosed (Erdos1043.levelSet f) :=
    isClosed_le f.continuous.norm continuous_const
  have hdeg0 : 0 < f.degree := lt_of_lt_of_le (by norm_num) hd
  have htend : Tendsto (fun z : ℂ => ‖f.eval z‖) (comap (norm : ℂ → ℝ) atTop) atTop :=
    f.tendsto_norm_atTop hdeg0 tendsto_comap
  have hev : ∀ᶠ z in comap (norm : ℂ → ℝ) atTop, (1 : ℝ) < ‖f.eval z‖ :=
    htend (Filter.Ioi_mem_atTop 1)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hev)
  have hsub : Erdos1043.levelSet f ⊆ Metric.closedBall (0 : ℂ) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hgt1 : 1 < ‖f.eval z‖ := hR (‖z‖) hlt.le z rfl
    exact absurd hz (not_le_of_gt hgt1)
  exact Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, hsub⟩)

private lemma factorial_le_pow (n : ℕ) : 𝔃 n ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k hk =>
    rw [Nat.factorial_succ]
    calc (k + 1) * 𝔃 k
        ≤ (k + 1) * k ^ k := 𝓯 _ hk
      _ ≤ (k + 1) * (k + 1) ^ k := 𝓯 _ (Nat.pow_le_pow_left (Nat.le_succ k) k)
      _ = (k + 1) ^ (k + 1) := by rw [pow_succ']

private lemma vandermonde_log_bound {f : ℂ[X]} (hf : f.Monic) (hd : 1 ≤ f.degree) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ z ∈ Erdos1043.levelSet f, ‖z‖ ≤ M) ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (z : Fin n → ℂ), (∀ i, z i ∈ Erdos1043.levelSet f) →
        𝓢 z →
        ∑ i : Fin n, ∑ j ∈ 𝒧 i, 𝒞 ‖z j - z i‖ ≤
          (n : ℝ) * 𝒞 (n : ℝ) + (f.natDegree : ℝ) * (n : ℝ) * 𝒞 M := by
  have hc := isCompact_levelSet hf hd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hc.isBounded
  let M : ℝ := max 1 R
  have hM1 : 1 ≤ M := le_max_left 1 R
  have hzM : ∀ w ∈ Erdos1043.levelSet f, ‖w‖ ≤ M := fun w hw => by
    have := mem_closedBall_zero_iff.mp (hR hw)
    exact le_trans this (le_max_right 1 R)
  refine ⟨M, hM1, hzM, fun n _hn z hzK hinj => ?_⟩
  let d : ℕ := f.natDegree
  have hd_pos : 0 < d := by
    rw [Polynomial.degree_eq_natDegree hf.ne_zero] at hd
    exact_mod_cast hd
  let p : Fin n → ℂ[X] := fun j => X ^ ((j : ℕ) % d) * f ^ ((j : ℕ) / d)
  have hp_deg : ∀ j : Fin n, (p j).natDegree = (j : ℕ) := fun j => by
    dsimp [p]
    have hmod_ne : (X ^ ((j : ℕ) % d) : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    have hpow_monic : (f ^ ((j : ℕ) / d)).Monic := hf.pow _
    rw [Polynomial.natDegree_mul hmod_ne hpow_monic.ne_zero, Polynomial.natDegree_X_pow,
      hf.natDegree_pow, Nat.mul_comm ((j : ℕ) / d) d]
    exact Nat.mod_add_div j d
  have hp_monic : ∀ j : Fin n, (p j).Monic := fun j =>
    (monic_X_pow ((j : ℕ) % d)).mul (hf.pow _)
  have hp_bd : ∀ i j : Fin n, ‖(p j).eval (z i)‖ ≤ M ^ d := fun i j => by
    dsimp [p]
    rw [eval_mul, eval_pow, eval_X, eval_pow, norm_mul, norm_pow, norm_pow]
    have hfi : ‖f.eval (z i)‖ ≤ 1 := hzK i
    have hzi : ‖z i‖ ≤ M := hzM (z i) (hzK i)
    have hp1 : ‖f.eval (z i)‖ ^ ((j : ℕ) / d) ≤ 1 := pow_le_one₀ (norm_nonneg _) hfi
    have hp2 : ‖z i‖ ^ ((j : ℕ) % d) ≤ M ^ ((j : ℕ) % d) := pow_le_pow_left₀ (norm_nonneg _) hzi _
    have hp3 : M ^ ((j : ℕ) % d) ≤ M ^ d :=
      pow_le_pow_right₀ hM1 (le_of_lt (Nat.mod_lt _ hd_pos))
    calc ‖z i‖ ^ ((j : ℕ) % d) * ‖f.eval (z i)‖ ^ ((j : ℕ) / d)
        ≤ M ^ d * 1 := mul_le_mul (le_trans hp2 hp3) hp1 (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = M ^ d := mul_one _
  have hdet := 𝔞 z p hp_deg hp_monic
  have hdet_norm : ‖(𝓪 z).det‖ ≤ (n.factorial : ℝ) * (M ^ d) ^ n := by
    rw [hdet, 𝔟]
    calc ‖∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, (p i).eval (z (σ i))‖
        ≤ ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i : Fin n, (p i).eval (z (σ i))‖ := norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin n), ‖∏ i : Fin n, (p i).eval (z (σ i))‖ := by
          refine 𝒠 rfl fun σ _ => ?_
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (M ^ d) ^ n := by
          refine 𝓋 fun σ _ => ?_
          rw [norm_prod]
          calc ∏ i : Fin n, ‖(p i).eval (z (σ i))‖
              ≤ ∏ _i : Fin n, M ^ d := 𝔤 (fun i _ => norm_nonneg _) (fun i _ => hp_bd (σ i) i)
            _ = (M ^ d) ^ n := by simp
      _ = (n.factorial : ℝ) * (M ^ d) ^ n := by simp [𝔋, 𝓮]
  have hdet_pos : 0 < ‖(𝓪 z).det‖ := by
    rw [norm_pos_iff]
    exact 𝔜.mpr hinj
  have hlog := 𝒲 hdet_pos hdet_norm
  rw [𝔝, norm_prod] at hlog
  simp_rw [norm_prod] at hlog
  have hprod_ne : ∀ i : Fin n, ∏ j ∈ 𝒧 i, ‖z j - z i‖ ≠ 0 := fun i =>
    𝔣.mpr fun j hj => norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq =>
      ne_of_lt (𝓔.mp hj) (hinj heq).symm)
  have hlog_lhs : 𝒞 (∏ i : Fin n, ∏ j ∈ 𝒧 i, ‖z j - z i‖) =
      ∑ i : Fin n, ∑ j ∈ 𝒧 i, 𝒞 ‖z j - z i‖ := by
    rw [𝔁 (fun i _ => hprod_ne i)]
    refine 𝒠 rfl fun i _ => 𝔁 (fun j hj => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr fun heq => ne_of_lt (𝓔.mp hj) (hinj heq).symm))
  have hfact_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hM_pos : 0 < M := by linarith
  have hlog_rhs : 𝒞 ((n.factorial : ℝ) * (M ^ d) ^ n) ≤
      (n : ℝ) * 𝒞 (n : ℝ) + (d : ℝ) * (n : ℝ) * 𝒞 M := by
    rw [𝒭 hfact_pos.ne' (pow_ne_zero _ (pow_ne_zero _ hM_pos.ne')), 𝒰, 𝒰]
    have hf_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow n
    have hlf : 𝒞 (n.factorial : ℝ) ≤ (n : ℝ) * 𝒞 (n : ℝ) := by
      simpa [𝒰] using 𝒲 hfact_pos hf_le
    linarith [show (n : ℝ) * ((d : ℝ) * 𝒞 M) = (d : ℝ) * (n : ℝ) * 𝒞 M by ring]
  exact le_trans (hlog_lhs ▸ hlog) hlog_rhs

-- ============================================================================
-- Section 3: Orthogonal projection volume = volume (re '' K) / volume (im '' K)
-- ============================================================================

private noncomputable def lineEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u) where
  toFun t := ⟨t • u, Submodule.smul_mem _ t (Submodule.subset_span (𝓳 u))⟩
  invFun v := inner ℝ u (v : ℂ)
  left_inv t := by
    change inner ℝ u (t • u) = t
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  right_inv v := by
    ext1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
    change inner ℝ u (v : ℂ) • u = (v : ℂ)
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  map_add' x y := by ext1; simp [add_smul]
  map_smul' c x := by ext1; simp [mul_smul]
  norm_map' x := by
    change ‖x • u‖ = ‖x‖
    rw [norm_smul, hu, mul_one]

private lemma orthogonalProjectionOnto_eq_lineEquiv (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    (ℝ ∙ u).orthogonalProjectionOnto z = lineEquiv u hu (inner ℝ u z) := by
  ext1
  rw [← Submodule.starProjection_apply]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (𝓳 u))
  · intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change inner ℝ (z - inner ℝ u z • u) (c • u) = 0
    rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm z u]
    ring

private lemma volume_projection_eq_image (u : ℂ) (hu : ‖u‖ = 1) (K : Set ℂ) :
    volume ((ℝ ∙ u).orthogonalProjectionOnto '' K) =
      volume ((fun z : ℂ => inner ℝ u z) '' K) := by
  have himg : ((ℝ ∙ u).orthogonalProjectionOnto '' K) =
      (lineEquiv u hu) '' ((fun z : ℂ => inner ℝ u z) '' K) := by
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨inner ℝ u z, ⟨z, hz, rfl⟩, (orthogonalProjectionOnto_eq_lineEquiv u hu z).symm⟩
    · rintro ⟨t, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, orthogonalProjectionOnto_eq_lineEquiv u hu z⟩
  rw [himg]
  let e := (lineEquiv u hu).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := (lineEquiv u hu).measurePreserving
  have hpre : (lineEquiv u hu) '' ((fun z : ℂ => inner ℝ u z) '' K) =
      e.symm ⁻¹' ((fun z : ℂ => inner ℝ u z) '' K) :=
    e.toEquiv.image_eq_preimage_symm _
  rw [hpre, ← hmp.symm.map_eq, e.symm.measurableEmbedding.map_apply]

private lemma volume_projection_one (K : Set ℂ) :
    volume ((ℝ ∙ (1 : ℂ)).orthogonalProjectionOnto '' K) = volume (𝒡 '' K) := by
  rw [volume_projection_eq_image 1 norm_one K]
  congr 1; ext r
  simp [𝓹]

private lemma volume_projection_I (K : Set ℂ) :
    volume ((ℝ ∙ 𝒹).orthogonalProjectionOnto '' K) = volume (𝒢 '' K) := by
  rw [volume_projection_eq_image 𝒹 𝓱 K]
  congr 1; ext r
  simp [𝓹]

-- ============================================================================
-- Section 4: 1-Lipschitz CDF compression and Borel measurable sections
-- ============================================================================

private noncomputable def cdfFn (S : Set ℝ) (r : ℝ) : ℝ :=
  (volume (S ∩ Iic r)).toReal / (volume S).toReal

private lemma cdfFn_nonneg (S : Set ℝ) (r : ℝ) : 0 ≤ cdfFn S r := by
  unfold cdfFn; positivity

private lemma cdfFn_le_one (S : Set ℝ) (hS : volume S ≠ ⊤) (hS0 : 0 < (volume S).toReal) (r : ℝ) :
    cdfFn S r ≤ 1 := by
  unfold cdfFn
  rw [div_le_one hS0]
  exact 𝓇 hS (measure_mono inter_subset_left)

private lemma cdfFn_mono (S : Set ℝ) (hS : volume S ≠ ⊤) : Monotone (cdfFn S) := by
  intro r₁ r₂ hle
  unfold cdfFn
  exact div_le_div_of_nonneg_right
    (𝓇 (ne_top_of_le_ne_top hS (measure_mono inter_subset_left))
      (measure_mono (inter_subset_inter_right S (Iic_subset_Iic.mpr hle))))
    𝓅

private lemma cdfFn_lipschitz (S : Set ℝ) (hS : volume S ≠ ⊤) (r₁ r₂ : ℝ) :
    (volume S).toReal * |cdfFn S r₂ - cdfFn S r₁| ≤ |r₂ - r₁| := by
  have hordered : ∀ a b : ℝ, a ≤ b →
      (volume S).toReal * (cdfFn S b - cdfFn S a) ≤ b - a := by
    intro a b hab
    by_cases hS0 : (volume S).toReal = 0
    · rw [hS0, zero_mul]; linarith
    · have hm : 0 < (volume S).toReal :=
        lt_of_le_of_ne 𝓅 (Ne.symm hS0)
      unfold cdfFn
      rw [← sub_div, mul_div_cancel₀ _ hm.ne']
      have hsub : S ∩ Iic b ⊆ (S ∩ Iic a) ∪ Ioc a b := by
        intro x hx
        by_cases hxa : x ≤ a
        · exact Or.inl ⟨hx.1, hxa⟩
        · exact Or.inr ⟨lt_of_not_ge hxa, hx.2⟩
      have hmu : volume (S ∩ Iic b) ≤ volume (S ∩ Iic a) + volume (Ioc a b) :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
      have hfin_a : volume (S ∩ Iic a) ≠ ⊤ := ne_top_of_le_ne_top hS (measure_mono inter_subset_left)
      have hfin_Ioc : volume (Ioc a b) ≠ ⊤ := by rw [𝓼]; exact 𝔒
      have hto : (volume (S ∩ Iic b)).toReal ≤ (volume (S ∩ Iic a)).toReal + (b - a) := by
        have h1 := 𝓇 (𝔖.mpr ⟨hfin_a, hfin_Ioc⟩) hmu
        rw [𝔑 hfin_a hfin_Ioc, 𝓼, 𝓛 (sub_nonneg.mpr hab)] at h1
        exact h1
      linarith
  rcases le_total r₁ r₂ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (cdfFn_mono S hS h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hordered r₁ r₂ h
  · rw [abs_sub_comm (cdfFn S r₂), abs_sub_comm r₂ r₁,
      abs_of_nonneg (sub_nonneg.mpr (cdfFn_mono S hS h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hordered r₂ r₁ h

private lemma cdfFn_continuous (S : Set ℝ) (hS : volume S ≠ ⊤) (hS0 : 0 < (volume S).toReal) :
    Continuous (cdfFn S) := by
  rw [Metric.continuous_iff]
  intro r ε hε
  refine ⟨ε * (volume S).toReal, mul_pos hε hS0, fun x hx => ?_⟩
  have hlip := cdfFn_lipschitz S hS r x
  rw [𝓆] at hx ⊢
  have : (volume S).toReal * |cdfFn S x - cdfFn S r| < (volume S).toReal * ε := by
    calc (volume S).toReal * |cdfFn S x - cdfFn S r|
        ≤ |x - r| := hlip
      _ < ε * (volume S).toReal := hx
      _ = (volume S).toReal * ε := mul_comm _ _
  exact lt_of_mul_lt_mul_left this hS0.le

private lemma cdfFn_eq_zero_of_subset {S : Set ℝ} {M r : ℝ} (hsub : S ⊆ Icc (-M) M) (hr : r < -M) :
    cdfFn S r = 0 := by
  unfold cdfFn
  have hem : S ∩ Iic r = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    intro hx
    linarith [(hsub hx).1]
  rw [hem, measure_empty, 𝔌, zero_div]

private lemma cdfFn_eq_one_of_subset {S : Set ℝ} {M r : ℝ} (hsub : S ⊆ Icc (-M) M)
    (hS0 : 0 < (volume S).toReal) (hr : M ≤ r) : cdfFn S r = 1 := by
  unfold cdfFn
  have heq : S ∩ Iic r = S := by
    refine inter_eq_left.mpr fun x hx => le_trans (hsub hx).2 hr
  rw [heq, div_self hS0.ne']

private noncomputable def rinvFn (S : Set ℝ) (s : ℝ) : ℝ :=
  sInf {r : ℝ | s ≤ cdfFn S r}

private lemma rinvFn_properties {S : Set ℝ} (hSc : IsCompact S) (hS0 : 0 < (volume S).toReal) :
    (∀ s ∈ Ioo (0 : ℝ) 1, cdfFn S (rinvFn S s) = s ∧ rinvFn S s ∈ S) ∧
    (∀ s₁ s₂, s₁ ∈ Ioo (0 : ℝ) 1 → s₂ ∈ Ioo (0 : ℝ) 1 → s₁ < s₂ → rinvFn S s₁ < rinvFn S s₂) ∧
    (∀ c : ℝ, {s ∈ Ioo (0 : ℝ) 1 | rinvFn S s ≤ c} = Ioo (0 : ℝ) 1 ∩ Iic (cdfFn S c)) := by
  have hSfin : volume S ≠ ⊤ := hSc.measure_lt_top.ne
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hSc.isBounded
  have hsub : S ⊆ Icc (-R) R := fun x hx => by
    have := abs_le.mp (by simpa [𝓆] using mem_closedBall_zero_iff.mp (hR hx))
    exact this
  have hcont := cdfFn_continuous S hSfin hS0
  have hbd : ∀ s ∈ Ioo (0 : ℝ) 1, BddBelow {r : ℝ | s ≤ cdfFn S r} := fun s hs => by
    refine ⟨-R - 1, fun r hr => ?_⟩
    by_contra hlt
    push Not at hlt
    have hz := cdfFn_eq_zero_of_subset hsub (by linarith : r < -R)
    have hr' : s ≤ cdfFn S r := hr
    linarith [hs.1]
  have hne : ∀ s ∈ Ioo (0 : ℝ) 1, {r : ℝ | s ≤ cdfFn S r}.Nonempty := fun s hs =>
    ⟨max 0 R, by
      change s ≤ cdfFn S (max 0 R)
      rw [cdfFn_eq_one_of_subset hsub hS0 (le_max_right 0 R)]; exact hs.2.le⟩
  have hcdf_eq : ∀ s ∈ Ioo (0 : ℝ) 1, cdfFn S (rinvFn S s) = s := fun s hs => by
    have hcl : IsClosed {r : ℝ | s ≤ cdfFn S r} := isClosed_le continuous_const hcont
    have hge : s ≤ cdfFn S (rinvFn S s) := hcl.csInf_mem (hne s hs) (hbd s hs)
    refine le_antisymm ?_ hge
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ0, hδ⟩ := (Metric.continuous_iff.mp hcont) (rinvFn S s) (cdfFn S (rinvFn S s) - s) (by linarith)
    have hr' : s ≤ cdfFn S (rinvFn S s - δ / 2) := by
      have hdist : dist (rinvFn S s - δ / 2) (rinvFn S s) < δ := by
        rw [𝓆, abs_of_neg (by linarith)]
        linarith
      have hd := hδ (rinvFn S s - δ / 2) hdist
      rw [𝓆] at hd
      linarith [(abs_lt.mp hd).1]
    have hle : rinvFn S s ≤ rinvFn S s - δ / 2 := csInf_le (hbd s hs) hr'
    linarith
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, rinvFn S s ∈ S := fun s hs => by
    by_contra hnout
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hSc.isClosed.isOpen_compl (rinvFn S s) hnout
    have hsub_compl : ∀ x, rinvFn S s - δ / 2 < x → x ≤ rinvFn S s → x ∉ S := fun x hx1 hx2 => by
      apply hδ
      rw [Metric.mem_ball, 𝓆, abs_lt]
      constructor <;> linarith
    have hinter : S ∩ Iic (rinvFn S s) = S ∩ Iic (rinvFn S s - δ / 2) := by
      ext x; simp only [mem_inter_iff, mem_Iic]
      refine ⟨fun ⟨hxS, hx2⟩ => ⟨hxS, ?_⟩, fun ⟨hxS, hx1⟩ => ⟨hxS, by linarith⟩⟩
      by_contra hgt
      push Not at hgt
      exact hsub_compl x hgt hx2 hxS
    have hce : cdfFn S (rinvFn S s - δ / 2) = s := by
      unfold cdfFn
      rw [← hinter]
      exact hcdf_eq s hs
    have hle : rinvFn S s ≤ rinvFn S s - δ / 2 := csInf_le (hbd s hs) (le_of_eq hce.symm)
    linarith
  refine ⟨fun s hs => ⟨hcdf_eq s hs, hmem s hs⟩, ?_, ?_⟩
  · intro s₁ s₂ hs₁ hs₂ hlt
    have hm : rinvFn S s₁ ≤ rinvFn S s₂ :=
      csInf_le (hbd s₁ hs₁) (by change s₁ ≤ cdfFn S (rinvFn S s₂); rw [hcdf_eq s₂ hs₂]; exact hlt.le)
    refine lt_of_le_of_ne hm fun heq => ?_
    have : s₁ = s₂ := by rw [← hcdf_eq s₁ hs₁, ← hcdf_eq s₂ hs₂, heq]
    linarith
  · intro c
    ext s
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Iic]
    refine ⟨fun ⟨hs, hr⟩ => ⟨hs, ?_⟩, fun ⟨hs, hsc⟩ => ⟨hs, ?_⟩⟩
    · rw [← hcdf_eq s hs]
      exact cdfFn_mono S hSfin hr
    · exact csInf_le (hbd s hs) hsc

private lemma rinvFn_measurable {S : Set ℝ} (hSc : IsCompact S) (hS0 : 0 < (volume S).toReal) :
    Measurable (fun t : ℝ => if t ∈ Ioo (0 : ℝ) 1 then rinvFn S (alphaFn t) else 0) := by
  have ⟨_, _, hset⟩ := rinvFn_properties hSc hS0
  refine measurable_of_Iic fun c => ?_
  let f : ℝ → ℝ := fun t => if t ∈ Ioo (0 : ℝ) 1 then rinvFn S (alphaFn t) else 0
  have heq : f ⁻¹' Iic c = (Ioo (0 : ℝ) 1 ∩ alphaFn ⁻¹' (Ioo (0 : ℝ) 1 ∩ Iic (cdfFn S c))) ∪
      (if 0 ≤ c then (Ioo (0 : ℝ) 1)ᶜ else ∅) := by
    ext t
    simp only [f, mem_preimage, mem_Iic, mem_union, mem_inter_iff]
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have ha : alphaFn t ∈ Ioo (0 : ℝ) 1 := by
        have h0 : alphaFn 0 = 0 := by unfold alphaFn; simp
        have h1 : alphaFn 1 = 1 := by unfold alphaFn; simp
        exact ⟨h0 ▸ alphaFn_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
               h1 ▸ alphaFn_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
      have heqv := congr_arg (fun s => alphaFn t ∈ s) (hset c)
      simp only [mem_ofPred_eq, mem_inter_iff, mem_Iic] at heqv
      split_ifs with h0c <;> simp [ht, ha] <;> exact iff_of_eq (by simpa [ha] using heqv)
    · split_ifs with h0c <;> simp [ht, h0c]
  rw [heq]
  have hcont_alpha : Continuous alphaFn := by
    unfold alphaFn; fun_prop
  refine MeasurableSet.union ?_ ?_
  · exact measurableSet_Ioo.inter ((hcont_alpha.measurable) (measurableSet_Ioo.inter measurableSet_Iic))
  · split_ifs
    · exact measurableSet_Ioo.compl
    · exact MeasurableSet.empty

private noncomputable def vertInf (K : Set ℂ) (r : ℝ) : ℝ :=
  sInf (𝒢 '' (K ∩ {z : ℂ | z.re = r}))

private noncomputable def horizInf (K : Set ℂ) (r : ℝ) : ℝ :=
  sInf (𝒡 '' (K ∩ {z : ℂ | z.im = r}))

private lemma vertInf_mem_and_measurable {K : Set ℂ} (hKc : IsCompact K) :
    (∀ r ∈ 𝒡 '' K, (⟨r, vertInf K r⟩ : ℂ) ∈ K) ∧
    (∀ c : ℝ, (𝒡 '' K) ∩ {r : ℝ | vertInf K r ≤ c} = 𝒡 '' (K ∩ {z : ℂ | z.im ≤ c})) ∧
    Measurable (letI := Classical.propDecidable; fun r => if r ∈ 𝒡 '' K then vertInf K r else 0) := by
  classical
  have hmem : ∀ r ∈ 𝒡 '' K, (⟨r, vertInf K r⟩ : ℂ) ∈ K := by
    rintro r ⟨z₀, hz₀, rfl⟩
    let S := 𝒢 '' (K ∩ {w : ℂ | w.re = z₀.re})
    have hSc : IsCompact S := (hKc.inter_right (isClosed_eq 𝒤 continuous_const)).image 𝒥
    have hSne : S.Nonempty := ⟨z₀.im, z₀, ⟨hz₀, rfl⟩, rfl⟩
    have hinf : vertInf K z₀.re ∈ S := hSc.isClosed.csInf_mem hSne hSc.bddBelow
    obtain ⟨w, ⟨hwK, hwre⟩, hwim⟩ := hinf
    have hweq : w = ⟨z₀.re, vertInf K z₀.re⟩ := 𝓏 hwre hwim
    exact hweq ▸ hwK
  have hset : ∀ c : ℝ, (𝒡 '' K) ∩ {r : ℝ | vertInf K r ≤ c} = 𝒡 '' (K ∩ {z : ℂ | z.im ≤ c}) := by
    intro c
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hr, hle⟩
      exact ⟨⟨r, vertInf K r⟩, ⟨hmem r hr, hle⟩, rfl⟩
    · rintro ⟨w, ⟨hwK, hwim⟩, rfl⟩
      refine ⟨⟨w, hwK, rfl⟩, ?_⟩
      let S := 𝒢 '' (K ∩ {z : ℂ | z.re = w.re})
      have hSc : IsCompact S := (hKc.inter_right (isClosed_eq 𝒤 continuous_const)).image 𝒥
      exact le_trans (csInf_le hSc.bddBelow ⟨w, ⟨hwK, rfl⟩, rfl⟩) hwim
  have hmeas : Measurable (fun r => if r ∈ 𝒡 '' K then vertInf K r else 0) := by
    refine measurable_of_Iic fun c => ?_
    let f : ℝ → ℝ := fun r => if r ∈ 𝒡 '' K then vertInf K r else 0
    have heq : f ⁻¹' Iic c = (𝒡 '' (K ∩ {z : ℂ | z.im ≤ c})) ∪
        (if 0 ≤ c then (𝒡 '' K)ᶜ else ∅) := by
      ext r
      simp only [f, mem_preimage, mem_Iic, mem_union]
      rw [← hset c]
      by_cases hr : r ∈ 𝒡 '' K <;> split_ifs with h0c
      · simp [hr]
      · simp [hr]
      · simp [hr, h0c]
      · simp [hr, h0c]
    rw [heq]
    have hc1 : IsClosed (𝒡 '' (K ∩ {z : ℂ | z.im ≤ c})) :=
      ((hKc.inter_right (isClosed_le 𝒥 continuous_const)).image
        𝒤).isClosed
    have hc2 : IsClosed (𝒡 '' K) := (hKc.image 𝒤).isClosed
    refine MeasurableSet.union hc1.measurableSet ?_
    split_ifs
    · exact hc2.measurableSet.compl
    · exact MeasurableSet.empty
  exact ⟨hmem, hset, hmeas⟩

private lemma horizInf_mem_and_measurable {K : Set ℂ} (hKc : IsCompact K) :
    (∀ r ∈ 𝒢 '' K, (⟨horizInf K r, r⟩ : ℂ) ∈ K) ∧
    (∀ c : ℝ, (𝒢 '' K) ∩ {r : ℝ | horizInf K r ≤ c} = 𝒢 '' (K ∩ {z : ℂ | z.re ≤ c})) ∧
    Measurable (letI := Classical.propDecidable; fun r => if r ∈ 𝒢 '' K then horizInf K r else 0) := by
  classical
  have hmem : ∀ r ∈ 𝒢 '' K, (⟨horizInf K r, r⟩ : ℂ) ∈ K := by
    rintro r ⟨z₀, hz₀, rfl⟩
    let S := 𝒡 '' (K ∩ {w : ℂ | w.im = z₀.im})
    have hSc : IsCompact S := (hKc.inter_right (isClosed_eq 𝒥 continuous_const)).image 𝒤
    have hSne : S.Nonempty := ⟨z₀.re, z₀, ⟨hz₀, rfl⟩, rfl⟩
    have hinf : horizInf K z₀.im ∈ S := hSc.isClosed.csInf_mem hSne hSc.bddBelow
    obtain ⟨w, ⟨hwK, hwim⟩, hwre⟩ := hinf
    have hweq : w = ⟨horizInf K z₀.im, z₀.im⟩ := 𝓏 hwre hwim
    exact hweq ▸ hwK
  have hset : ∀ c : ℝ, (𝒢 '' K) ∩ {r : ℝ | horizInf K r ≤ c} = 𝒢 '' (K ∩ {z : ℂ | z.re ≤ c}) := by
    intro c
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hr, hle⟩
      exact ⟨⟨horizInf K r, r⟩, ⟨hmem r hr, hle⟩, rfl⟩
    · rintro ⟨w, ⟨hwK, hwre⟩, rfl⟩
      refine ⟨⟨w, hwK, rfl⟩, ?_⟩
      let S := 𝒡 '' (K ∩ {z : ℂ | z.im = w.im})
      have hSc : IsCompact S := (hKc.inter_right (isClosed_eq 𝒥 continuous_const)).image 𝒤
      exact le_trans (csInf_le hSc.bddBelow ⟨w, ⟨hwK, rfl⟩, rfl⟩) hwre
  have hmeas : Measurable (fun r => if r ∈ 𝒢 '' K then horizInf K r else 0) := by
    refine measurable_of_Iic fun c => ?_
    let f : ℝ → ℝ := fun r => if r ∈ 𝒢 '' K then horizInf K r else 0
    have heq : f ⁻¹' Iic c = (𝒢 '' (K ∩ {z : ℂ | z.re ≤ c})) ∪
        (if 0 ≤ c then (𝒢 '' K)ᶜ else ∅) := by
      ext r
      simp only [f, mem_preimage, mem_Iic, mem_union]
      rw [← hset c]
      by_cases hr : r ∈ 𝒢 '' K <;> split_ifs with h0c
      · simp [hr]
      · simp [hr]
      · simp [hr, h0c]
      · simp [hr, h0c]
    rw [heq]
    have hc1 : IsClosed (𝒢 '' (K ∩ {z : ℂ | z.re ≤ c})) :=
      ((hKc.inter_right (isClosed_le 𝒤 continuous_const)).image
        𝒥).isClosed
    have hc2 : IsClosed (𝒢 '' K) := (hKc.image 𝒥).isClosed
    refine MeasurableSet.union hc1.measurableSet ?_
    split_ifs
    · exact hc2.measurableSet.compl
    · exact MeasurableSet.empty
  exact ⟨hmem, hset, hmeas⟩

private noncomputable def lam0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure lam0 where
  measure_univ := by
    simp [lam0, 𝓻]

private noncomputable def muBool : Measure Bool := (1 / 2 : ENNReal) • Measure.count

private instance : IsProbabilityMeasure muBool where
  measure_univ := by
    have huniv : (𝓿 : Set Bool) = {false} ∪ {true} := by ext x; cases x <;> simp
    rw [muBool, Measure.smul_apply, smul_eq_mul, huniv, measure_union (by simp) (by simp),
      Measure.count_singleton, Measure.count_singleton]
    rw [one_add_one_eq_two, one_div]
    exact 𝔓 (by norm_num) (by norm_num)

private noncomputable def nuProd : Measure (Bool × ℝ) := muBool.prod lam0

private instance : IsProbabilityMeasure nuProd := by
  unfold nuProd; infer_instance

private lemma integral_muBool (g : Bool → ℝ) :
    ∫ x, g x ∂muBool = (1 / 2 : ℝ) * (g false + g true) := by
  rw [muBool, integral_smul_measure]
  have hint : Integrable g Measure.count := Integrable.of_finite
  have hcnt : ∫ x, g x ∂Measure.count = g false + g true := by
    rw [integral_fintype hint]
    simp only [Measure.real, Measure.count_singleton, 𝓧, smul_eq_mul, 𝓍]
    ring
  rw [hcnt, 𝔐, 𝓧, 𝔎, smul_eq_mul]

private noncomputable def prodSwapMid : (Bool × ℝ) × (Bool × ℝ) ≃ᵐ (Bool × Bool) × (ℝ × ℝ) :=
  (Homeomorph.prodProdProdComm Bool ℝ Bool ℝ).toMeasurableEquiv

private lemma measurePreserving_prodSwapMid :
    MeasurePreserving prodSwapMid (nuProd.prod nuProd) ((muBool.prod muBool).prod (lam0.prod lam0)) := by
  classical
  refine ⟨prodSwapMid.measurable, ?_⟩
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [prodSwapMid.map_apply]
  have hpre : prodSwapMid ⁻¹' (s ×ˢ t) =
      {z : (Bool × ℝ) × (Bool × ℝ) | (z.1.1, z.2.1) ∈ s ∧ (z.1.2, z.2.2) ∈ t} := rfl
  have hm : MeasurableSet (prodSwapMid ⁻¹' (s ×ˢ t)) := prodSwapMid.measurable (hs.prod ht)
  rw [Measure.prod_apply hm]
  have hinner : ∀ z₁ : Bool × ℝ,
      nuProd (Prod.mk z₁ ⁻¹' (prodSwapMid ⁻¹' (s ×ˢ t))) =
        ∫⁻ b₂ : Bool, ∫⁻ t₂ : ℝ,
          (if (z₁.1, b₂) ∈ s ∧ (z₁.2, t₂) ∈ t then (1 : ENNReal) else 0) ∂lam0 ∂muBool := by
    intro z₁
    have hm1 : MeasurableSet {z₂ : Bool × ℝ | (z₁.1, z₂.1) ∈ s ∧ (z₁.2, z₂.2) ∈ t} :=
      measurable_prodMk_left hm
    change nuProd {z₂ : Bool × ℝ | (z₁.1, z₂.1) ∈ s ∧ (z₁.2, z₂.2) ∈ t} = _
    rw [nuProd, Measure.prod_apply hm1]
    refine lintegral_congr fun b₂ => ?_
    rw [← lintegral_indicator_one (measurable_prodMk_left hm1)]
    refine lintegral_congr fun t₂ => ?_
    simp [𝓜]
  simp_rw [hinner]
  rw [nuProd, lintegral_prod]
  swap
  · refine (Measurable.lintegral_prod_right (Measurable.lintegral_prod_right ?_)).aemeasurable
    have hms : MeasurableSet {q : ((Bool × ℝ) × Bool) × ℝ |
        (q.1.1.1, q.1.2) ∈ s ∧ (q.1.1.2, q.2) ∈ t} :=
      (hs.preimage ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))).inter
      (ht.preimage ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
    exact Measurable.ite hms measurable_const measurable_const
  have houter : ∀ b₁ : Bool,
      (∫⁻ t₁ : ℝ, ∫⁻ b₂ : Bool, ∫⁻ t₂ : ℝ,
        (if (b₁, b₂) ∈ s ∧ (t₁, t₂) ∈ t then (1 : ENNReal) else 0) ∂lam0 ∂muBool ∂lam0) =
      (∫⁻ b₂ : Bool, (if (b₁, b₂) ∈ s then (1 : ENNReal) else 0) ∂muBool) *
      (∫⁻ t₁ : ℝ, ∫⁻ t₂ : ℝ, (if (t₁, t₂) ∈ t then (1 : ENNReal) else 0) ∂lam0 ∂lam0) := by
    intro b₁
    have hswap : ∀ t₁ : ℝ,
        (∫⁻ b₂ : Bool, ∫⁻ t₂ : ℝ, (if (b₁, b₂) ∈ s ∧ (t₁, t₂) ∈ t then (1 : ENNReal) else 0) ∂lam0 ∂muBool) =
        (∫⁻ b₂ : Bool, (if (b₁, b₂) ∈ s then (1 : ENNReal) else 0) ∂muBool) *
        (∫⁻ t₂ : ℝ, (if (t₁, t₂) ∈ t then (1 : ENNReal) else 0) ∂lam0) := by
      intro t₁
      have hfactor : ∀ b₂ : Bool,
          (∫⁻ t₂ : ℝ, (if (b₁, b₂) ∈ s ∧ (t₁, t₂) ∈ t then (1 : ENNReal) else 0) ∂lam0) =
          (if (b₁, b₂) ∈ s then (1 : ENNReal) else 0) *
          (∫⁻ t₂ : ℝ, (if (t₁, t₂) ∈ t then (1 : ENNReal) else 0) ∂lam0) := by
        intro b₂
        by_cases hbs : (b₁, b₂) ∈ s <;> simp [hbs]
      simp_rw [hfactor]
      exact lintegral_mul_const _ (Measurable.ite (hs.preimage measurable_prodMk_left) measurable_const measurable_const)
    simp_rw [hswap]
    exact lintegral_const_mul _ (Measurable.lintegral_prod_right
      (Measurable.ite ht measurable_const measurable_const))
  simp_rw [houter]
  rw [lintegral_mul_const _ (Measurable.lintegral_prod_right
    (Measurable.ite hs measurable_const measurable_const))]
  congr 1
  · rw [Measure.prod_apply hs]
    refine lintegral_congr fun b₁ => ?_
    rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
    refine lintegral_congr fun b₂ => ?_
    simp [𝓜]
  · rw [Measure.prod_apply ht]
    refine lintegral_congr fun t₁ => ?_
    rw [← lintegral_indicator_one (measurable_prodMk_left ht)]
    refine lintegral_congr fun t₂ => ?_
    simp [𝓜]

private lemma integrable_nuProd_prod_iff {F : (Bool × ℝ) × (Bool × ℝ) → ℝ} (hFm : Measurable F) :
    Integrable F (nuProd.prod nuProd) ↔
      ∀ b₁ b₂ : Bool, Integrable (fun p : ℝ × ℝ => F ((b₁, p.1), (b₂, p.2))) (lam0.prod lam0) := by
  have heq : Integrable F (nuProd.prod nuProd) ↔
      Integrable (F ∘ prodSwapMid.symm) ((muBool.prod muBool).prod (lam0.prod lam0)) := by
    rw [← measurePreserving_prodSwapMid.symm.integrable_comp_emb prodSwapMid.symm.measurableEmbedding]
  rw [heq, integrable_prod_iff (hFm.comp prodSwapMid.symm.measurable).aestronglyMeasurable]
  have hae : (∀ᵐ x ∂(muBool.prod muBool),
      Integrable (fun p : ℝ × ℝ => (F ∘ prodSwapMid.symm) (x, p)) (lam0.prod lam0)) ↔
      ∀ b₁ b₂ : Bool, Integrable (fun p : ℝ × ℝ => F ((b₁, p.1), (b₂, p.2))) (lam0.prod lam0) := by
    constructor
    · intro h b₁ b₂
      have hpos : (muBool.prod muBool) {(b₁, b₂)} ≠ 0 := by
        rw [← 𝓖, Measure.prod_prod]
        simp [muBool, Measure.count_singleton]
      rw [ae_iff] at h
      by_contra hni
      have hsub : {(b₁, b₂)} ⊆
          {x : Bool × Bool | ¬Integrable (fun p : ℝ × ℝ => (F ∘ prodSwapMid.symm) (x, p)) (lam0.prod lam0)} := by
        rintro x rfl; exact hni
      exact hpos (measure_mono_null hsub h)
    · intro h
      exact ae_of_all _ fun ⟨b₁, b₂⟩ => h b₁ b₂
  rw [hae]
  refine ⟨fun h => h.1, fun h => ⟨h, Integrable.of_finite⟩⟩

private lemma integral_nuProd_prod {F : (Bool × ℝ) × (Bool × ℝ) → ℝ}
    (hFi : Integrable F (nuProd.prod nuProd)) :
    ∫ z, F z ∂(nuProd.prod nuProd) =
      (1 / 4 : ℝ) *
        ((∫ p : ℝ × ℝ, F ((false, p.1), (false, p.2)) ∂(lam0.prod lam0)) +
         (∫ p : ℝ × ℝ, F ((false, p.1), (true, p.2)) ∂(lam0.prod lam0)) +
         (∫ p : ℝ × ℝ, F ((true, p.1), (false, p.2)) ∂(lam0.prod lam0)) +
         (∫ p : ℝ × ℝ, F ((true, p.1), (true, p.2)) ∂(lam0.prod lam0))) := by
  have hcomp : ∫ z, F z ∂(nuProd.prod nuProd) =
      ∫ w : (Bool × Bool) × (ℝ × ℝ), (F ∘ prodSwapMid.symm) w
        ∂((muBool.prod muBool).prod (lam0.prod lam0)) := by
    symm
    exact measurePreserving_prodSwapMid.symm.integral_comp prodSwapMid.symm.measurableEmbedding F
  have hFi' : Integrable (F ∘ prodSwapMid.symm)
      ((muBool.prod muBool).prod (lam0.prod lam0)) := by
    rwa [measurePreserving_prodSwapMid.symm.integrable_comp_emb prodSwapMid.symm.measurableEmbedding]
  rw [hcomp, integral_prod _ hFi', integral_prod _ hFi'.integral_prod_left]
  simp only [integral_muBool, 𝒱]
  have hsymm : ∀ b₁ b₂ (y : ℝ × ℝ), prodSwapMid.symm ((b₁, b₂), y) = ((b₁, y.1), (b₂, y.2)) :=
    fun _ _ _ => rfl
  simp_rw [hsymm]
  ring

private lemma ae_nuProd_prod_iff {P : (Bool × ℝ) × (Bool × ℝ) → Prop}
    (hPm : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂(nuProd.prod nuProd), P z) ↔
      ∀ b₁ b₂ : Bool, ∀ᵐ p ∂(lam0.prod lam0), P ((b₁, p.1), (b₂, p.2)) := by
  have hpre : prodSwapMid.symm ⁻¹' {z | P z}ᶜ =
      {w : (Bool × Bool) × (ℝ × ℝ) | P ((w.1.1, w.2.1), (w.1.2, w.2.2))}ᶜ := rfl
  have hm_w : MeasurableSet {w : (Bool × Bool) × (ℝ × ℝ) | P ((w.1.1, w.2.1), (w.1.2, w.2.2))} := by
    exact prodSwapMid.symm.measurable hPm
  have hzero : (nuProd.prod nuProd) {z | ¬ P z} =
      ((muBool.prod muBool).prod (lam0.prod lam0))
        {w : (Bool × Bool) × (ℝ × ℝ) | ¬ P ((w.1.1, w.2.1), (w.1.2, w.2.2))} := by
    change (nuProd.prod nuProd) {z | P z}ᶜ =
      ((muBool.prod muBool).prod (lam0.prod lam0)) {w | P ((w.1.1, w.2.1), (w.1.2, w.2.2))}ᶜ
    rw [← measurePreserving_prodSwapMid.symm.measure_preimage hPm.compl.nullMeasurableSet, hpre]
  rw [ae_iff, hzero, ← ae_iff, Measure.ae_prod_iff_ae_ae hm_w]
  constructor
  · intro h b₁ b₂
    have hpos : (muBool.prod muBool) {(b₁, b₂)} ≠ 0 := by
      rw [← 𝓖, Measure.prod_prod]
      simp [muBool, Measure.count_singleton]
    rw [ae_iff] at h
    by_contra hn
    have hsub : {(b₁, b₂)} ⊆
        {x : Bool × Bool | ¬ ∀ᵐ p ∂(lam0.prod lam0), P ((x.1, p.1), (x.2, p.2))} := by
      rintro x rfl; exact hn
    exact hpos (measure_mono_null hsub h)
  · intro h
    exact ae_of_all _ fun ⟨b₁, b₂⟩ => h b₁ b₂

private lemma measurePreserving_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    MeasurePreserving (fun ω : Fin n → Bool × ℝ => (ω i, ω j))
      (Measure.pi fun _ : Fin n => nuProd) (nuProd.prod nuProd) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  let f : Fin n → Set (Bool × ℝ) := fun k => if k = i then s else if k = j then t else 𝓿
  have hpre : (fun ω : Fin n → Bool × ℝ => (ω i, ω j)) ⁻¹' (s ×ˢ t) = 𝓿.pi f := by
    ext ω
    simp only [𝓺, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, f]
    constructor
    · rintro ⟨hi, hj⟩ k
      split_ifs with hki hkj
      · subst hki; exact hi
      · subst hkj; exact hj
      · trivial
    · intro hk
      refine ⟨?_, ?_⟩
      · simpa using hk i
      · have h1 := hk j
        simp [hij.symm] at h1
        exact h1
  rw [hpre, Measure.pi_pi]
  have hi_mem : i ∈ (𝒳 : Finset (Fin n)) := 𝒽 i
  rw [← 𝓡 𝒳 (fun k => nuProd (f k)) hi_mem]
  have hfi : nuProd (f i) = nuProd s := by simp [f]
  have hj_mem : j ∈ 𝒳.erase i := 𝓐.mpr ⟨hij.symm, 𝒽 j⟩
  rw [← 𝓡 (𝒳.erase i) (fun k => nuProd (f k)) hj_mem]
  have hfj : nuProd (f j) = nuProd t := by simp [f, hij.symm]
  have hrest : ∏ k ∈ (𝒳.erase i).erase j, nuProd (f k) = 1 := by
    refine 𝔥 fun k hk => ?_
    rw [𝓐, 𝓐] at hk
    simp [f, hk.2.1, hk.1]
  rw [hfi, hfj, hrest, mul_one]

private noncomputable def pFn (K : Set ℂ) (z₀ : ℂ) (t : ℝ) : ℂ :=
  if t ∈ Ioo (0 : ℝ) 1 then
    ⟨rinvFn (𝒡 '' K) (alphaFn t), vertInf K (rinvFn (𝒡 '' K) (alphaFn t))⟩
  else z₀

private noncomputable def qFn (K : Set ℂ) (z₀ : ℂ) (t : ℝ) : ℂ :=
  if t ∈ Ioo (0 : ℝ) 1 then
    ⟨horizInf K (rinvFn (𝒢 '' K) (alphaFn t)), rinvFn (𝒢 '' K) (alphaFn t)⟩
  else z₀

private noncomputable def yFn (K : Set ℂ) (z₀ : ℂ) (t : ℝ) : ℝ :=
  cdfFn (𝒢 '' K) (pFn K z₀ t).im

private noncomputable def uFn (K : Set ℂ) (z₀ : ℂ) (t : ℝ) : ℝ :=
  cdfFn (𝒡 '' K) (qFn K z₀ t).re

private noncomputable def phiMap (K : Set ℂ) (z₀ : ℂ) (ω : Bool × ℝ) : ℂ :=
  if ω.1 then qFn K z₀ ω.2 else pFn K z₀ ω.2

private noncomputable def e1Rat (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  let dx := x₁ - x₂
  let dy := y₁ - y₂
  if dx = 0 then 0 else (dy ^ 2 / dx ^ 2) / (2 + dy ^ 2 / dx ^ 2)

private noncomputable def e12Rat (x y u v : ℝ) : ℝ :=
  let dx := |x - u|
  let dy := |y - v|
  if dx = 0 ∨ dy = 0 then 0 else ((dx - dy) / (dx + dy)) ^ 2

private lemma e1Rat_bounds (x₁ y₁ x₂ y₂ : ℝ) :
    0 ≤ e1Rat x₁ y₁ x₂ y₂ ∧ e1Rat x₁ y₁ x₂ y₂ ≤ 1 := by
  unfold e1Rat
  dsimp only
  split_ifs with h
  · constructor <;> norm_num
  · have hq : 0 ≤ (y₁ - y₂) ^ 2 / (x₁ - x₂) ^ 2 := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    linarith

private lemma e12Rat_bounds (x y u v : ℝ) :
    0 ≤ e12Rat x y u v ∧ e12Rat x y u v ≤ 1 := by
  unfold e12Rat
  dsimp only
  split_ifs with h
  · constructor <;> norm_num
  · refine ⟨sq_nonneg _, ?_⟩
    have h1 : 0 ≤ |x - u| := abs_nonneg _
    have h2 : 0 ≤ |y - v| := abs_nonneg _
    have hpos : 0 < |x - u| + |y - v| := by
      rcases not_or.mp h with ⟨ha, hb⟩
      linarith [abs_pos.mpr (abs_ne_zero.mp ha), abs_pos.mpr (abs_ne_zero.mp hb)]
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
    constructor <;> linarith

private noncomputable def energyRat (y u : ℝ → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (∫ p : ℝ × ℝ, e1Rat (alphaFn p.1) (y p.1) (alphaFn p.2) (y p.2) ∂(lam0.prod lam0)) +
  (1 / 4 : ℝ) * (∫ p : ℝ × ℝ, e1Rat (alphaFn p.1) (u p.1) (alphaFn p.2) (u p.2) ∂(lam0.prod lam0)) +
  (1 / 2 : ℝ) * (∫ p : ℝ × ℝ, e12Rat (alphaFn p.1) (y p.1) (u p.2) (alphaFn p.2) ∂(lam0.prod lam0))

private lemma measurable_pFn {K : Set ℂ} (hKc : IsCompact K) (hRe0 : 0 < (volume (𝒡 '' K)).toReal)
    (z₀ : ℂ) : Measurable (pFn K z₀) := by
  classical
  have hReC : IsCompact (𝒡 '' K) := hKc.image 𝒤
  have hr := rinvFn_measurable hReC hRe0
  have ⟨_, _, hg⟩ := vertInf_mem_and_measurable hKc
  let r₁ : ℝ → ℝ := fun t => if t ∈ Ioo (0 : ℝ) 1 then rinvFn (𝒡 '' K) (alphaFn t) else 0
  let g₁ : ℝ → ℝ := fun r => if r ∈ 𝒡 '' K then vertInf K r else 0
  have hpair : Measurable (fun t : ℝ => (r₁ t : ℂ) + (g₁ (r₁ t) : ℂ) * 𝒹) :=
    (𝒴.measurable.comp hr).add
      ((𝒴.measurable.comp (hg.comp hr)).mul measurable_const)
  have hm_ite : Measurable (fun t : ℝ =>
      if t ∈ Ioo (0 : ℝ) 1 then (r₁ t : ℂ) + (g₁ (r₁ t) : ℂ) * 𝒹 else z₀) :=
    Measurable.ite measurableSet_Ioo hpair measurable_const
  have heq : pFn K z₀ = fun t : ℝ =>
      if t ∈ Ioo (0 : ℝ) 1 then (r₁ t : ℂ) + (g₁ (r₁ t) : ℂ) * 𝒹 else z₀ := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have ha_mem : alphaFn t ∈ Ioo (0 : ℝ) 1 := by
        have h0 : alphaFn 0 = 0 := by unfold alphaFn; simp
        have h1 : alphaFn 1 = 1 := by unfold alphaFn; simp
        exact ⟨h0 ▸ alphaFn_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
               h1 ▸ alphaFn_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
      have hr_mem : rinvFn (𝒡 '' K) (alphaFn t) ∈ 𝒡 '' K :=
        ((rinvFn_properties hReC hRe0).1 (alphaFn t) ha_mem).2
      simp only [pFn, r₁, g₁, ht, hr_mem, ↓reduceIte]
      apply 𝓏 <;> simp
    · simp [pFn, ht]
  rw [heq]
  exact hm_ite

private lemma measurable_qFn {K : Set ℂ} (hKc : IsCompact K) (hIm0 : 0 < (volume (𝒢 '' K)).toReal)
    (z₀ : ℂ) : Measurable (qFn K z₀) := by
  classical
  have hImC : IsCompact (𝒢 '' K) := hKc.image 𝒥
  have hr := rinvFn_measurable hImC hIm0
  have ⟨_, _, hg⟩ := horizInf_mem_and_measurable hKc
  let r₁ : ℝ → ℝ := fun t => if t ∈ Ioo (0 : ℝ) 1 then rinvFn (𝒢 '' K) (alphaFn t) else 0
  let g₁ : ℝ → ℝ := fun r => if r ∈ 𝒢 '' K then horizInf K r else 0
  have hpair : Measurable (fun t : ℝ => (g₁ (r₁ t) : ℂ) + (r₁ t : ℂ) * 𝒹) :=
    (𝒴.measurable.comp (hg.comp hr)).add
      ((𝒴.measurable.comp hr).mul measurable_const)
  have hm_ite : Measurable (fun t : ℝ =>
      if t ∈ Ioo (0 : ℝ) 1 then (g₁ (r₁ t) : ℂ) + (r₁ t : ℂ) * 𝒹 else z₀) :=
    Measurable.ite measurableSet_Ioo hpair measurable_const
  have heq : qFn K z₀ = fun t : ℝ =>
      if t ∈ Ioo (0 : ℝ) 1 then (g₁ (r₁ t) : ℂ) + (r₁ t : ℂ) * 𝒹 else z₀ := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have ha_mem : alphaFn t ∈ Ioo (0 : ℝ) 1 := by
        have h0 : alphaFn 0 = 0 := by unfold alphaFn; simp
        have h1 : alphaFn 1 = 1 := by unfold alphaFn; simp
        exact ⟨h0 ▸ alphaFn_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
               h1 ▸ alphaFn_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
      have hr_mem : rinvFn (𝒢 '' K) (alphaFn t) ∈ 𝒢 '' K :=
        ((rinvFn_properties hImC hIm0).1 (alphaFn t) ha_mem).2
      simp only [qFn, r₁, g₁, ht, hr_mem, ↓reduceIte]
      apply 𝓏 <;> simp
    · simp [qFn, ht]
  rw [heq]
  exact hm_ite

private lemma alphaFn_ne_const_ae (c : ℝ) : ∀ᵐ t ∂lam0, alphaFn t ≠ c := by
  have hsubsing : ({t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ alphaFn t = c}).Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := alphaFn_strictMonoOn ⟨ht₁.1.1.le, ht₁.1.2.le⟩ ⟨ht₂.1.1.le, ht₂.1.2.le⟩ hlt
      linarith [ht₁.2, ht₂.2]
    · have := alphaFn_strictMonoOn ⟨ht₂.1.1.le, ht₂.1.2.le⟩ ⟨ht₁.1.1.le, ht₁.1.2.le⟩ hlt
      linarith [ht₁.2, ht₂.2]
  have hcont : Continuous alphaFn := by unfold alphaFn; fun_prop
  have hnullset : NullMeasurableSet {a | ¬alphaFn a ≠ c} (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [show {a : ℝ | ¬alphaFn a ≠ c} = {a : ℝ | alphaFn a = c} by ext; simp]
    exact (isClosed_eq hcont continuous_const).measurableSet.nullMeasurableSet
  rw [ae_iff, lam0, Measure.restrict_apply₀ hnullset]
  refine measure_mono_null (fun t ht => ?_) (hsubsing.measure_zero volume)
  exact ⟨ht.2, not_not.mp ht.1⟩

private lemma integrable_and_integral_log_alpha_sub_fn {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : ∀ t, g t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun p : ℝ × ℝ => 𝒞 |alphaFn p.1 - g p.2|) (lam0.prod lam0) ∧
    (∫ p : ℝ × ℝ, 𝒞 |alphaFn p.1 - g p.2| ∂(lam0.prod lam0)) = -2 * 𝒞 2 := by
  have hcont : Continuous alphaFn := by unfold alphaFn; fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => 𝒞 |alphaFn p.1 - g p.2|) :=
    𝒶.comp (continuous_abs.measurable.comp ((hcont.measurable.comp measurable_fst).sub (hgm.comp measurable_snd)))
  have hneg : ∀ p : ℝ × ℝ, 𝒞 |alphaFn p.1 - g p.2| ≤ 0 := fun p => by
    apply 𝔴 (abs_nonneg _)
    rw [abs_le]
    have ha := alphaFn_mem_Icc p.1
    have hgp := hg p.2
    constructor <;> linarith [ha.1, ha.2, hgp.1, hgp.2]
  have hint : Integrable (fun p : ℝ × ℝ => 𝒞 |alphaFn p.1 - g p.2|) (lam0.prod lam0) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t₂ => (integral_log_abs_alpha_sub (hg t₂)).1.integrable, ?_⟩
    have hnorm : ∀ t₂ : ℝ, (∫ t₁ : ℝ, ‖𝒞 |alphaFn t₁ - g t₂|‖ ∂lam0) = 2 * 𝒞 2 := fun t₂ => by
      have hsub := integral_log_abs_alpha_sub (hg t₂)
      calc (∫ t₁ : ℝ, ‖𝒞 |alphaFn t₁ - g t₂|‖ ∂lam0)
          = ∫ t₁ : ℝ, (-𝒞 |alphaFn t₁ - g t₂|) ∂lam0 := by
            refine integral_congr_ae (ae_of_all _ fun t₁ => ?_)
            dsimp only
            rw [𝒪, abs_of_nonpos (hneg (t₁, t₂))]
        _ = -(∫ t₁ : ℝ, 𝒞 |alphaFn t₁ - g t₂| ∂lam0) := integral_neg _
        _ = -(-2 * 𝒞 2) := by rw [lam0, hsub.2]
        _ = 2 * 𝒞 2 := by ring
    simp_rw [hnorm]
    exact integrable_const _
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]
  have hinner : ∀ t₂ : ℝ, (∫ t₁ : ℝ, 𝒞 |alphaFn t₁ - g t₂| ∂lam0) = -2 * 𝒞 2 :=
    fun t₂ => (integral_log_abs_alpha_sub (hg t₂)).2
  simp_rw [hinner]
  simp

private lemma card_Ioi_sum (n : ℕ) :
    (∑ i : Fin n, (𝒧 i).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hdouble : 2 * ∑ i : Fin n, (𝒧 i).card = n * (n - 1) := by
    have hsum1 : ∑ i : Fin n, (𝒧 i).card =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then 1 else 0 := by
      refine 𝒠 rfl fun i _ => ?_
      have hs : 𝒧 i = 𝒳.filter (fun j : Fin n => i < j) := by ext; simp
      rw [hs, 𝔧]
    have hsum2 : ∑ i : Fin n, (𝒧 i).card =
        ∑ i : Fin n, ∑ j : Fin n, if j < i then 1 else 0 := by
      rw [hsum1, 𝓃]
    have htot : (∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℕ) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then 1 else 0) +
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℕ) else 0) = n * n := by
      rw [← 𝒩, ← 𝒩]
      calc ∑ i : Fin n, ((∑ j : Fin n, if i < j then 1 else 0) +
            (∑ j : Fin n, if j < i then 1 else 0) + (∑ j : Fin n, if i = j then 1 else 0))
          = ∑ i : Fin n, ∑ j : Fin n, (1 : ℕ) := by
            refine 𝒠 rfl fun i _ => ?_
            rw [← 𝒩, ← 𝒩]
            refine 𝒠 rfl fun j _ => ?_
            rcases lt_trichotomy i j with h | rfl | h
            · simp [h, ne_of_lt h, not_lt_of_gt h]
            · simp
            · simp [h, ne_of_gt h, not_lt_of_gt h]
        _ = n * n := by simp
    have hi : ∀ i : Fin n, (∑ j : Fin n, if i = j then (1 : ℕ) else 0) = 1 := fun i => by simp
    simp_rw [hi, 𝓰, 𝔦, 𝓮, smul_eq_mul, mul_one] at htot
    have hnn : n * n = n * (n - 1) + n := by
      cases n with
      | zero => simp
      | succ k => simp [Nat.mul_succ, 𝔆]
    omega
  have hcast : (2 : ℝ) * (∑ i : Fin n, ((𝒧 i).card : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
    rcases n with _ | k
    · simp
    · have h2 : (2 * ∑ i : Fin (k + 1), (𝒧 i).card : ℕ) = (k + 1) * k := by
        simpa using hdouble
      have h2r : ((2 * ∑ i : Fin (k + 1), (𝒧 i).card : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at h2r ⊢
      linarith
  linarith

private lemma energyRat_upper_bound {f : ℂ[X]} (hf : f.Monic) (hd : 1 ≤ f.degree)
    (hReGt : (3.3 : ℝ) < (volume (𝒡 '' Erdos1043.levelSet f)).toReal)
    (hImGt : (3.3 : ℝ) < (volume (𝒢 '' Erdos1043.levelSet f)).toReal) :
    ∃ z₀ ∈ Erdos1043.levelSet f,
      (∀ t, yFn (Erdos1043.levelSet f) z₀ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, uFn (Erdos1043.levelSet f) z₀ t ∈ Icc (0 : ℝ) 1) ∧
      Measurable (yFn (Erdos1043.levelSet f) z₀) ∧
      Measurable (uFn (Erdos1043.levelSet f) z₀) ∧
      energyRat (yFn (Erdos1043.levelSet f) z₀) (uFn (Erdos1043.levelSet f) z₀) ≤
        94079 / (4 * 1185921) := by
  let K := Erdos1043.levelSet f
  have hKc : IsCompact K := isCompact_levelSet hf hd
  have hReC : IsCompact (𝒡 '' K) := hKc.image 𝒤
  have hImC : IsCompact (𝒢 '' K) := hKc.image 𝒥
  let a : ℝ := (volume (𝒡 '' K)).toReal
  let b : ℝ := (volume (𝒢 '' K)).toReal
  have ha_gt : (3.3 : ℝ) < a := hReGt
  have hb_gt : (3.3 : ℝ) < b := hImGt
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hReFin : volume (𝒡 '' K) ≠ ⊤ := hReC.measure_lt_top.ne
  have hImFin : volume (𝒢 '' K) ≠ ⊤ := hImC.measure_lt_top.ne
  have hKne : K.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have : a = 0 := by simp [a, K, hem]
    linarith
  obtain ⟨z₀, hz₀⟩ := hKne
  let p := pFn K z₀
  let q := qFn K z₀
  let y := yFn K z₀
  let u := uFn K z₀
  let phi := phiMap K z₀
  have hp_mem : ∀ t, p t ∈ K := fun t => by
    dsimp [p, pFn]
    split_ifs with ht
    · have ha_mem : alphaFn t ∈ Ioo (0 : ℝ) 1 := by
        have h0 : alphaFn 0 = 0 := by unfold alphaFn; simp
        have h1 : alphaFn 1 = 1 := by unfold alphaFn; simp
        exact ⟨h0 ▸ alphaFn_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
               h1 ▸ alphaFn_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
      have hrinv := (rinvFn_properties hReC ha0).1 (alphaFn t) ha_mem
      exact (vertInf_mem_and_measurable hKc).1 _ hrinv.2
    · exact hz₀
  have hq_mem : ∀ t, q t ∈ K := fun t => by
    dsimp [q, qFn]
    split_ifs with ht
    · have ha_mem : alphaFn t ∈ Ioo (0 : ℝ) 1 := by
        have h0 : alphaFn 0 = 0 := by unfold alphaFn; simp
        have h1 : alphaFn 1 = 1 := by unfold alphaFn; simp
        exact ⟨h0 ▸ alphaFn_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
               h1 ▸ alphaFn_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
      have hrinv := (rinvFn_properties hImC hb0).1 (alphaFn t) ha_mem
      exact (horizInf_mem_and_measurable hKc).1 _ hrinv.2
    · exact hz₀
  have hphi_mem : ∀ ω, phi ω ∈ K := fun ⟨bw, t⟩ => by
    dsimp [phi, phiMap]; cases bw <;> [exact hp_mem t; exact hq_mem t]
  have hy_mem : ∀ t, y t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨cdfFn_nonneg _ _, cdfFn_le_one _ hImFin hb0 _⟩
  have hu_mem : ∀ t, u t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨cdfFn_nonneg _ _, cdfFn_le_one _ hReFin ha0 _⟩
  have hm_p : Measurable p := measurable_pFn hKc ha0 z₀
  have hm_q : Measurable q := measurable_qFn hKc hb0 z₀
  have hm_y : Measurable y := (cdfFn_continuous _ hImFin hb0).measurable.comp (𝒥.measurable.comp hm_p)
  have hm_u : Measurable u := (cdfFn_continuous _ hReFin ha0).measurable.comp (𝒤.measurable.comp hm_q)
  have hm_phi : Measurable phi := Measurable.ite (measurable_fst (measurableSet_singleton true))
    (hm_q.comp measurable_snd) (hm_p.comp measurable_snd)
  have hp_re : ∀ t ∈ Ioo (0 : ℝ) 1, cdfFn (𝒡 '' K) (p t).re = alphaFn t := fun t ht => by
    have ha_mem : alphaFn t ∈ Ioo (0 : ℝ) 1 := by
      have h0 : alphaFn 0 = 0 := by unfold alphaFn; simp
      have h1 : alphaFn 1 = 1 := by unfold alphaFn; simp
      exact ⟨h0 ▸ alphaFn_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
             h1 ▸ alphaFn_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
    dsimp [p, pFn]
    rw [if_pos ht]
    exact ((rinvFn_properties hReC ha0).1 (alphaFn t) ha_mem).1
  have hq_im : ∀ t ∈ Ioo (0 : ℝ) 1, cdfFn (𝒢 '' K) (q t).im = alphaFn t := fun t ht => by
    have ha_mem : alphaFn t ∈ Ioo (0 : ℝ) 1 := by
      have h0 : alphaFn 0 = 0 := by unfold alphaFn; simp
      have h1 : alphaFn 1 = 1 := by unfold alphaFn; simp
      exact ⟨h0 ▸ alphaFn_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
             h1 ▸ alphaFn_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
    dsimp [q, qFn]
    rw [if_pos ht]
    exact ((rinvFn_properties hImC hb0).1 (alphaFn t) ha_mem).1
  have hlip_pp_re : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      a * |alphaFn t₁ - alphaFn t₂| ≤ |(p t₁).re - (p t₂).re| := fun t₁ ht₁ t₂ ht₂ => by
    simpa [a, hp_re t₁ ht₁, hp_re t₂ ht₂, abs_sub_comm] using
      cdfFn_lipschitz (𝒡 '' K) hReFin (p t₂).re (p t₁).re
  have hlip_y : ∀ t₁ t₂ : ℝ, b * |y t₁ - y t₂| ≤ |(p t₁).im - (p t₂).im| := fun t₁ t₂ => by
    simpa [b, y, yFn, abs_sub_comm] using
      cdfFn_lipschitz (𝒢 '' K) hImFin (p t₂).im (p t₁).im
  have hlip_qq_im : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      b * |alphaFn t₁ - alphaFn t₂| ≤ |(q t₁).im - (q t₂).im| := fun t₁ ht₁ t₂ ht₂ => by
    simpa [b, hq_im t₁ ht₁, hq_im t₂ ht₂, abs_sub_comm] using
      cdfFn_lipschitz (𝒢 '' K) hImFin (q t₂).im (q t₁).im
  have hlip_u : ∀ t₁ t₂ : ℝ, a * |u t₁ - u t₂| ≤ |(q t₁).re - (q t₂).re| := fun t₁ t₂ => by
    simpa [a, u, uFn, abs_sub_comm] using
      cdfFn_lipschitz (𝒡 '' K) hReFin (q t₂).re (q t₁).re
  have hlip_pq_re : ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ : ℝ,
      a * |alphaFn t₁ - u t₂| ≤ |(p t₁).re - (q t₂).re| := fun t₁ ht₁ t₂ => by
    simpa [a, u, uFn, hp_re t₁ ht₁, abs_sub_comm] using
      cdfFn_lipschitz (𝒡 '' K) hReFin (q t₂).re (p t₁).re
  have hlip_pq_im : ∀ t₁ : ℝ, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      b * |y t₁ - alphaFn t₂| ≤ |(p t₁).im - (q t₂).im| := fun t₁ t₂ ht₂ => by
    simpa [b, y, yFn, hq_im t₂ ht₂, abs_sub_comm] using
      cdfFn_lipschitz (𝒢 '' K) hImFin (q t₂).im (p t₁).im
  have hcont_alpha : Continuous alphaFn := by unfold alphaFn; fun_prop
  have hae_Ioo_prod : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), pr.1 ∈ Ioo (0 : ℝ) 1 ∧ pr.2 ∈ Ioo (0 : ℝ) 1 := by
    have hms : MeasurableSet {pr : ℝ × ℝ | pr.1 ∈ Ioo (0 : ℝ) 1 ∧ pr.2 ∈ Ioo (0 : ℝ) 1} :=
      (measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd)
    refine (Measure.ae_prod_iff_ae_ae hms).mpr ?_
    have h1 : ∀ᵐ t ∂lam0, t ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [h1] with t₁ ht₁
    filter_upwards [h1] with t₂ ht₂
    exact ⟨ht₁, ht₂⟩
  have hae_alpha_diff : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), alphaFn pr.1 ≠ alphaFn pr.2 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards with t₁
      exact (alphaFn_ne_const_ae (alphaFn t₁)).mono fun t₂ ht₂ => Ne.symm ht₂
    · exact (isClosed_eq (hcont_alpha.comp continuous_fst) (hcont_alpha.comp continuous_snd)).measurableSet.compl
  have hae_alpha_u : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), alphaFn pr.1 ≠ u pr.2 := by
    have hm_au : MeasurableSet {pr : ℝ × ℝ | alphaFn pr.2 ≠ u pr.1} := by
      have hm1 : Measurable (fun pr : ℝ × ℝ => (alphaFn pr.2, u pr.1)) :=
        (hcont_alpha.measurable.comp measurable_snd).prodMk (hm_u.comp measurable_fst)
      exact (hm1 isClosed_diagonal.measurableSet).compl
    have hs : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), alphaFn pr.2 ≠ u pr.1 := by
      rw [Measure.ae_prod_iff_ae_ae hm_au]
      filter_upwards with t₂
      exact alphaFn_ne_const_ae (u t₂)
    exact (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (lam0.prod lam0) (lam0.prod lam0)).quasiMeasurePreserving.ae hs
  have hae_y_alpha : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), y pr.1 ≠ alphaFn pr.2 := by
    have hm_ya : MeasurableSet {pr : ℝ × ℝ | y pr.1 ≠ alphaFn pr.2} := by
      have hm1 : Measurable (fun pr : ℝ × ℝ => (y pr.1, alphaFn pr.2)) :=
        (hm_y.comp measurable_fst).prodMk (hcont_alpha.measurable.comp measurable_snd)
      exact (hm1 isClosed_diagonal.measurableSet).compl
    rw [Measure.ae_prod_iff_ae_ae hm_ya]
    filter_upwards with t₁
    exact (alphaFn_ne_const_ae (y t₁)).mono fun t₂ ht₂ => Ne.symm ht₂
  obtain ⟨M, hM1, hzM, hvand⟩ := vandermonde_log_bound hf hd
  let L : ℝ := min a b
  have hL_gt : (3.3 : ℝ) < L := lt_min ha_gt hb_gt
  have hL_pos : 0 < L := by linarith
  have hae_phi_ne : ∀ᵐ z ∂(nuProd.prod nuProd), phi z.1 ≠ phi z.2 := by
    have hm_ne : MeasurableSet {z : (Bool × ℝ) × (Bool × ℝ) | phi z.1 ≠ phi z.2} :=
      (((hm_phi.comp measurable_fst).prodMk (hm_phi.comp measurable_snd)) isClosed_diagonal.measurableSet).compl
    rw [ae_nuProd_prod_iff hm_ne]
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · filter_upwards [hae_Ioo_prod, hae_alpha_diff] with pr hIoo hne
      intro heq
      have heq' : p pr.1 = p pr.2 := heq
      have hsub := hlip_pp_re pr.1 hIoo.1 pr.2 hIoo.2
      rw [heq', sub_self, abs_zero] at hsub
      have h0 : |alphaFn pr.1 - alphaFn pr.2| ≤ 0 := nonpos_of_mul_nonpos_right hsub ha0
      exact hne (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))))
    · filter_upwards [hae_Ioo_prod, hae_alpha_u] with pr hIoo hne
      intro heq
      have heq' : p pr.1 = q pr.2 := heq
      have hsub := hlip_pq_re pr.1 hIoo.1 pr.2
      rw [heq', sub_self, abs_zero] at hsub
      have h0 : |alphaFn pr.1 - u pr.2| ≤ 0 := nonpos_of_mul_nonpos_right hsub ha0
      exact hne (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))))
    · have hs := (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (lam0.prod lam0) (lam0.prod lam0)).quasiMeasurePreserving.ae
        (hae_Ioo_prod.and hae_alpha_u)
      filter_upwards [hs] with pr ⟨hIoo, hne⟩
      dsimp only [Prod.swap] at hIoo hne
      intro heq
      have heq' : q pr.1 = p pr.2 := heq
      have hsub := hlip_pq_re pr.2 hIoo.1 pr.1
      rw [← heq', sub_self, abs_zero] at hsub
      have h0 : |alphaFn pr.2 - u pr.1| ≤ 0 := nonpos_of_mul_nonpos_right hsub ha0
      exact hne (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))))
    · filter_upwards [hae_Ioo_prod, hae_alpha_diff] with pr hIoo hne
      intro heq
      have heq' : q pr.1 = q pr.2 := heq
      have hsub := hlip_qq_im pr.1 hIoo.1 pr.2 hIoo.2
      rw [heq', sub_self, abs_zero] at hsub
      have h0 : |alphaFn pr.1 - alphaFn pr.2| ≤ 0 := nonpos_of_mul_nonpos_right hsub hb0
      exact hne (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))))
  have hint_log_phi : Integrable (fun z : (Bool × ℝ) × (Bool × ℝ) => 𝒞 ‖phi z.1 - phi z.2‖)
      (nuProd.prod nuProd) := by
    have hm_f : Measurable (fun z : (Bool × ℝ) × (Bool × ℝ) => 𝒞 ‖phi z.1 - phi z.2‖) :=
      𝒶.comp (continuous_norm.measurable.comp ((hm_phi.comp measurable_fst).sub (hm_phi.comp measurable_snd)))
    rw [integrable_nuProd_prod_iff hm_f]
    have hbd_fn : ∀ (b₁ b₂ : Bool) (dlt : ℝ × ℝ → ℝ),
        Integrable (fun p : ℝ × ℝ => 𝒞 (dlt p)) (lam0.prod lam0) →
        (∀ᵐ p : ℝ × ℝ ∂(lam0.prod lam0), L * dlt p ≤ ‖phi (b₁, p.1) - phi (b₂, p.2)‖ ∧ 0 < dlt p) →
        Integrable (fun p : ℝ × ℝ => 𝒞 ‖phi (b₁, p.1) - phi (b₂, p.2)‖) (lam0.prod lam0) := by
      intro b₁ b₂ dlt hdlt hcmp
      let bound : ℝ × ℝ → ℝ := fun pr => max |𝒞 L| (𝒞 (2 * M + 1)) + |𝒞 (dlt pr)|
      have hbd_int : Integrable bound (lam0.prod lam0) :=
        (integrable_const _).add hdlt.abs
      refine hbd_int.mono ((hm_f.comp ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable) ?_
      filter_upwards [hcmp] with pr ⟨hlow, hpos⟩
      have hup : ‖phi (b₁, pr.1) - phi (b₂, pr.2)‖ ≤ 2 * M + 1 := by
        have h1 := hzM _ (hphi_mem (b₁, pr.1))
        have h2 := hzM _ (hphi_mem (b₂, pr.2))
        calc ‖phi (b₁, pr.1) - phi (b₂, pr.2)‖
            ≤ ‖phi (b₁, pr.1)‖ + ‖phi (b₂, pr.2)‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add h1 h2
          _ ≤ 2 * M + 1 := by linarith
      have hnorm_pos : 0 < ‖phi (b₁, pr.1) - phi (b₂, pr.2)‖ :=
        lt_of_lt_of_le (mul_pos hL_pos hpos) hlow
      have hlo_log : 𝒞 L + 𝒞 (dlt pr) ≤ 𝒞 ‖phi (b₁, pr.1) - phi (b₂, pr.2)‖ := by
        rw [← 𝒭 hL_pos.ne' hpos.ne']
        exact 𝒲 (mul_pos hL_pos hpos) hlow
      have hup_log : 𝒞 ‖phi (b₁, pr.1) - phi (b₂, pr.2)‖ ≤ 𝒞 (2 * M + 1) := 𝒲 hnorm_pos hup
      have hbound_nonneg : 0 ≤ bound pr :=
        add_nonneg (le_max_of_le_left (abs_nonneg _)) (abs_nonneg _)
      rw [𝒪, 𝒪, abs_of_nonneg hbound_nonneg, abs_le]
      dsimp only [bound]
      have ha1 := le_abs_self (𝒞 (dlt pr))
      have ha2 := neg_abs_le (𝒞 (dlt pr))
      have hm1 := le_max_left |𝒞 L| (𝒞 (2 * M + 1))
      have hm2 := le_max_right |𝒞 L| (𝒞 (2 * M + 1))
      have hla := neg_abs_le (𝒞 L)
      refine ⟨?_, ?_⟩ <;> linarith [abs_nonneg (𝒞 (dlt pr))]
    have h_aa := integrable_and_integral_log_alpha_sub_fn hcont_alpha.measurable alphaFn_mem_Icc
    have h_au := integrable_and_integral_log_alpha_sub_fn hm_u hu_mem
    have h_ua : Integrable (fun pr : ℝ × ℝ => 𝒞 |alphaFn pr.2 - u pr.1|) (lam0.prod lam0) :=
      (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (lam0.prod lam0) (lam0.prod lam0)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr h_au.1
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · refine hbd_fn false false (fun pr => |alphaFn pr.1 - alphaFn pr.2|) h_aa.1 ?_
      filter_upwards [hae_Ioo_prod, hae_alpha_diff] with pr hIoo hne
      refine ⟨?_, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
      have h1 := hlip_pp_re pr.1 hIoo.1 pr.2 hIoo.2
      have h2 : L * |alphaFn pr.1 - alphaFn pr.2| ≤ a * |alphaFn pr.1 - alphaFn pr.2| :=
        mul_le_mul_of_nonneg_right (min_le_left a b) (abs_nonneg _)
      exact le_trans (le_trans h2 h1) (𝓂 (p pr.1 - p pr.2))
    · refine hbd_fn false true (fun pr => |alphaFn pr.1 - u pr.2|) h_au.1 ?_
      filter_upwards [hae_Ioo_prod, hae_alpha_u] with pr hIoo hne
      refine ⟨?_, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
      have h1 := hlip_pq_re pr.1 hIoo.1 pr.2
      have h2 : L * |alphaFn pr.1 - u pr.2| ≤ a * |alphaFn pr.1 - u pr.2| :=
        mul_le_mul_of_nonneg_right (min_le_left a b) (abs_nonneg _)
      exact le_trans (le_trans h2 h1) (𝓂 (p pr.1 - q pr.2))
    · refine hbd_fn true false (fun pr => |alphaFn pr.2 - u pr.1|) h_ua ?_
      have hs := (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (lam0.prod lam0) (lam0.prod lam0)).quasiMeasurePreserving.ae
        (hae_Ioo_prod.and hae_alpha_u)
      filter_upwards [hs] with pr ⟨hIoo, hne⟩
      dsimp only [Prod.swap] at hIoo hne
      refine ⟨?_, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
      have h1 := hlip_pq_re pr.2 hIoo.1 pr.1
      have h2 : L * |alphaFn pr.2 - u pr.1| ≤ a * |alphaFn pr.2 - u pr.1| :=
        mul_le_mul_of_nonneg_right (min_le_left a b) (abs_nonneg _)
      have h3 : |(p pr.2).re - (q pr.1).re| = |(q pr.1).re - (p pr.2).re| := abs_sub_comm _ _
      rw [h3] at h1
      exact le_trans (le_trans h2 h1) (𝓂 (q pr.1 - p pr.2))
    · refine hbd_fn true true (fun pr => |alphaFn pr.1 - alphaFn pr.2|) h_aa.1 ?_
      filter_upwards [hae_Ioo_prod, hae_alpha_diff] with pr hIoo hne
      refine ⟨?_, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
      have h1 := hlip_qq_im pr.1 hIoo.1 pr.2 hIoo.2
      have h2 : L * |alphaFn pr.1 - alphaFn pr.2| ≤ b * |alphaFn pr.1 - alphaFn pr.2| :=
        mul_le_mul_of_nonneg_right (min_le_right a b) (abs_nonneg _)
      exact le_trans (le_trans h2 h1) (𝔛 (q pr.1 - q pr.2))
  let I : ℝ := ∫ z : (Bool × ℝ) × (Bool × ℝ), 𝒞 ‖phi z.1 - phi z.2‖ ∂(nuProd.prod nuProd)
  have hI_nonpos : I ≤ 0 := by
    have h_avg : ∀ n : ℕ, 2 ≤ n →
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * I ≤
          (n : ℝ) * 𝒞 (n : ℝ) + (f.natDegree : ℝ) * (n : ℝ) * 𝒞 M := by
      intro n hn
      let μn : Measure (Fin n → Bool × ℝ) := Measure.pi fun _ : Fin n => nuProd
      have hae_inj : ∀ᵐ ω ∂μn, 𝓢 (fun i : Fin n => phi (ω i)) := by
        have hpair_ae : ∀ (i j : Fin n), i ≠ j → ∀ᵐ ω ∂μn, phi (ω i) ≠ phi (ω j) := fun i j hij =>
          (measurePreserving_pair i j hij).quasiMeasurePreserving.ae hae_phi_ne
        have hall : ∀ᵐ ω ∂μn, ∀ i j : Fin n, i ≠ j → phi (ω i) ≠ phi (ω j) := by
          rw [ae_all_iff]
          intro i
          rw [ae_all_iff]
          intro j
          by_cases hij : i = j
          · subst hij; exact ae_of_all _ fun _ h => absurd rfl h
          · exact ae_all_iff.mpr fun _ => hpair_ae i j hij
        exact hall.mono fun ω hω i j hij => by
          by_contra hij_ne
          exact hω i j hij_ne hij
      have hpt : ∀ᵐ ω ∂μn,
          ∑ i : Fin n, ∑ j ∈ 𝒧 i, 𝒞 ‖phi (ω j) - phi (ω i)‖ ≤
            (n : ℝ) * 𝒞 (n : ℝ) + (f.natDegree : ℝ) * (n : ℝ) * 𝒞 M :=
        hae_inj.mono fun ω hinj => hvand n hn (fun i => phi (ω i)) (fun i => hphi_mem (ω i)) hinj
      have hm_pair : ∀ (i j : Fin n),
          Integrable (fun ω : Fin n → Bool × ℝ => 𝒞 ‖phi (ω j) - phi (ω i)‖) μn := fun i j => by
        by_cases hij : i = j
        · subst hij; simp [sub_self]
        · have hmp := measurePreserving_pair i j hij
          have hm_log : Measurable (fun z : (Bool × ℝ) × (Bool × ℝ) => 𝒞 ‖phi z.1 - phi z.2‖) :=
            𝒶.comp (continuous_norm.measurable.comp ((hm_phi.comp measurable_fst).sub (hm_phi.comp measurable_snd)))
          have hi2 : Integrable (fun z : (Bool × ℝ) × (Bool × ℝ) => 𝒞 ‖phi z.1 - phi z.2‖)
              (Measure.map (fun ω : Fin n → Bool × ℝ => (ω i, ω j)) μn) := by
            rw [hmp.map_eq]; exact hint_log_phi
          have hi3 := (integrable_map_measure hm_log.aestronglyMeasurable hmp.measurable.aemeasurable).mp hi2
          refine hi3.congr (ae_of_all _ fun ω => ?_)
          dsimp [𝒱]
          rw [norm_sub_rev]
      have hsum_int : Integrable
          (fun ω : Fin n → Bool × ℝ => ∑ i : Fin n, ∑ j ∈ 𝒧 i, 𝒞 ‖phi (ω j) - phi (ω i)‖) μn :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hm_pair i j
      have hint_le := integral_mono_ae hsum_int (integrable_const _) hpt
      rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hm_pair i j] at hint_le
      have hterm : ∀ (i : Fin n) (j : Fin n), i < j →
          (∫ ω : Fin n → Bool × ℝ, 𝒞 ‖phi (ω j) - phi (ω i)‖ ∂μn) = I := by
        intro i j hij_lt
        have hij : i ≠ j := ne_of_lt hij_lt
        have hmp := measurePreserving_pair i j hij
        have hm_log : Measurable (fun z : (Bool × ℝ) × (Bool × ℝ) => 𝒞 ‖phi z.1 - phi z.2‖) :=
          𝒶.comp (continuous_norm.measurable.comp ((hm_phi.comp measurable_fst).sub (hm_phi.comp measurable_snd)))
        have him_eq := integral_map (φ := fun ω : Fin n → Bool × ℝ => (ω i, ω j))
          hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hm_log.aestronglyMeasurable)
          (f := fun z : (Bool × ℝ) × (Bool × ℝ) => 𝒞 ‖phi z.1 - phi z.2‖)
        rw [hmp.map_eq] at him_eq
        calc (∫ ω : Fin n → Bool × ℝ, 𝒞 ‖phi (ω j) - phi (ω i)‖ ∂μn)
            = ∫ ω : Fin n → Bool × ℝ, 𝒞 ‖phi (ω i) - phi (ω j)‖ ∂μn := by
              refine integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [norm_sub_rev])
          _ = I := him_eq.symm
      have hlhs : ∑ i : Fin n, (∫ ω : Fin n → Bool × ℝ, ∑ j ∈ 𝒧 i, 𝒞 ‖phi (ω j) - phi (ω i)‖ ∂μn) =
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * I := by
        calc ∑ i : Fin n, (∫ ω : Fin n → Bool × ℝ, ∑ j ∈ 𝒧 i, 𝒞 ‖phi (ω j) - phi (ω i)‖ ∂μn)
            = ∑ i : Fin n, ∑ j ∈ 𝒧 i, (∫ ω : Fin n → Bool × ℝ, 𝒞 ‖phi (ω j) - phi (ω i)‖ ∂μn) := by
              refine 𝒠 rfl fun i _ => integral_finsetSum _ fun j _ => hm_pair i j
          _ = ∑ i : Fin n, ∑ _j ∈ 𝒧 i, I := by
              refine 𝒠 rfl fun i _ => 𝒠 rfl fun j hj =>
                hterm i j (𝓔.mp hj)
          _ = (∑ i : Fin n, ((𝒧 i).card : ℝ)) * I := by
              simp [𝓰, nsmul_eq_mul, 𝓸]
          _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * I := by rw [card_Ioi_sum]
      rw [hlhs] at hint_le
      exact hint_le
    by_contra hpos
    push Not at hpos
    obtain ⟨k, hk⟩ := exists_nat_gt ((8 + 4 * max 0 ((f.natDegree : ℝ) * 𝒞 M)) / I + 2)
    have hk2 : 2 ≤ k := by
      have : (2 : ℝ) ≤ (8 + 4 * max 0 ((f.natDegree : ℝ) * 𝒞 M)) / I + 2 := by
        have : 0 ≤ (8 + 4 * max 0 ((f.natDegree : ℝ) * 𝒞 M)) / I := by positivity
        linarith
      exact_mod_cast le_of_lt (lt_of_le_of_lt this hk)
    let n : ℕ := k * k
    have hn2 : 2 ≤ n := Nat.le_trans (by norm_num : 2 ≤ 2 * 2) (Nat.mul_le_mul hk2 hk2)
    have hav := h_avg n hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by dsimp [n]; nlinarith : 0 < n)
    have hlog_bd : 𝒞 (n : ℝ) ≤ 2 * (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hsq : (n : ℝ) = (k : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
      rw [hsq, 𝒰]
      push_cast
      have h1 := 𝓘 hkpos
      linarith
    have hdiv : ((n : ℝ) - 1) / 2 * I ≤ 𝒞 (n : ℝ) + (f.natDegree : ℝ) * 𝒞 M := by
      have hmul : (n : ℝ) * (((n : ℝ) - 1) / 2 * I) ≤
          (n : ℝ) * (𝒞 (n : ℝ) + (f.natDegree : ℝ) * 𝒞 M) := by
        calc (n : ℝ) * (((n : ℝ) - 1) / 2 * I)
            = ((n : ℝ) * ((n : ℝ) - 1) / 2) * I := by ring
          _ ≤ (n : ℝ) * 𝒞 (n : ℝ) + (f.natDegree : ℝ) * (n : ℝ) * 𝒞 M := hav
          _ = (n : ℝ) * (𝒞 (n : ℝ) + (f.natDegree : ℝ) * 𝒞 M) := by ring
      exact le_of_mul_le_mul_left hmul hn_pos
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hn_r : (n : ℝ) = (k : ℝ) * k := by dsimp [n]; push_cast; ring
    have hge_half : (k : ℝ) * k / 2 ≤ (n : ℝ) - 1 := by
      rw [hn_r]; nlinarith
    have h1 : ((k : ℝ) * k / 4) * I ≤ 2 * (k : ℝ) + max 0 ((f.natDegree : ℝ) * 𝒞 M) := by
      have h1' : (k : ℝ) * k / 4 * I ≤ ((n : ℝ) - 1) / 2 * I := by nlinarith
      linarith [le_max_right 0 ((f.natDegree : ℝ) * 𝒞 M)]
    have hkgt : (k : ℝ) * I > 8 + 4 * max 0 ((f.natDegree : ℝ) * 𝒞 M) := by
      have hk1 : (8 + 4 * max 0 ((f.natDegree : ℝ) * 𝒞 M)) / I < k := by linarith
      exact (div_lt_iff₀ hpos).mp hk1
    have hmax0 : 0 ≤ 4 * max 0 ((f.natDegree : ℝ) * 𝒞 M) := by positivity
    nlinarith
  have hlog_sq_norm : ∀ z₁ z₂ : ℂ, z₁ ≠ z₂ →
      𝒞 ‖z₁ - z₂‖ = (1 / 2 : ℝ) * 𝒞 ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) := by
    intro z₁ z₂ hne
    have hsq : ‖z₁ - z₂‖ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
      rw [← 𝔙, 𝔚]
      simp [𝔗, 𝔘]
      ring
    rw [← hsq, 𝒰]
    ring
  have hm_y_int := integrable_and_integral_log_alpha_sub_fn hcont_alpha.measurable alphaFn_mem_Icc
  have hm_u_int := integrable_and_integral_log_alpha_sub_fn hm_u hu_mem
  have hm_e1_y : Integrable (fun pr : ℝ × ℝ => e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2)) (lam0.prod lam0) := by
    refine (integrable_const (1 : ℝ)).mono ?_ (ae_of_all _ fun pr => ?_)
    · unfold e1Rat
      have hm1 : Measurable (fun pr : ℝ × ℝ => (alphaFn pr.1 - alphaFn pr.2)) :=
        (hcont_alpha.measurable.comp measurable_fst).sub (hcont_alpha.measurable.comp measurable_snd)
      have hm2 : Measurable (fun pr : ℝ × ℝ => (y pr.1 - y pr.2)) :=
        (hm_y.comp measurable_fst).sub (hm_y.comp measurable_snd)
      exact (Measurable.ite (hm1 (measurableSet_singleton 0)) measurable_const
        (((hm2.pow_const 2).div (hm1.pow_const 2)).div (measurable_const.add ((hm2.pow_const 2).div (hm1.pow_const 2))))).aestronglyMeasurable
    · rw [𝒪, abs_of_nonneg (e1Rat_bounds _ _ _ _).1, norm_one]
      exact (e1Rat_bounds _ _ _ _).2
  have hm_e1_u : Integrable (fun pr : ℝ × ℝ => e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2)) (lam0.prod lam0) := by
    refine (integrable_const (1 : ℝ)).mono ?_ (ae_of_all _ fun pr => ?_)
    · unfold e1Rat
      have hm1 : Measurable (fun pr : ℝ × ℝ => (alphaFn pr.1 - alphaFn pr.2)) :=
        (hcont_alpha.measurable.comp measurable_fst).sub (hcont_alpha.measurable.comp measurable_snd)
      have hm2 : Measurable (fun pr : ℝ × ℝ => (u pr.1 - u pr.2)) :=
        (hm_u.comp measurable_fst).sub (hm_u.comp measurable_snd)
      exact (Measurable.ite (hm1 (measurableSet_singleton 0)) measurable_const
        (((hm2.pow_const 2).div (hm1.pow_const 2)).div (measurable_const.add ((hm2.pow_const 2).div (hm1.pow_const 2))))).aestronglyMeasurable
    · rw [𝒪, abs_of_nonneg (e1Rat_bounds _ _ _ _).1, norm_one]
      exact (e1Rat_bounds _ _ _ _).2
  have hm_e12 : Integrable (fun pr : ℝ × ℝ => e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2)) (lam0.prod lam0) := by
    refine (integrable_const (1 : ℝ)).mono ?_ (ae_of_all _ fun pr => ?_)
    · unfold e12Rat
      have hm1 : Measurable (fun pr : ℝ × ℝ => |alphaFn pr.1 - u pr.2|) :=
        continuous_abs.measurable.comp ((hcont_alpha.measurable.comp measurable_fst).sub (hm_u.comp measurable_snd))
      have hm2 : Measurable (fun pr : ℝ × ℝ => |y pr.1 - alphaFn pr.2|) :=
        continuous_abs.measurable.comp ((hm_y.comp measurable_fst).sub (hcont_alpha.measurable.comp measurable_snd))
      exact (Measurable.ite ((hm1 (measurableSet_singleton 0)).union (hm2 (measurableSet_singleton 0))) measurable_const
        (((hm1.sub hm2).div (hm1.add hm2)).pow_const 2)).aestronglyMeasurable
    · rw [𝒪, abs_of_nonneg (e12Rat_bounds _ _ _ _).1, norm_one]
      exact (e12Rat_bounds _ _ _ _).2
  have hI_exp := integral_nuProd_prod hint_log_phi
  have hLogPhi_parts := (integrable_nuProd_prod_iff (𝒶.comp (continuous_norm.measurable.comp
    ((hm_phi.comp measurable_fst).sub (hm_phi.comp measurable_snd))))).mp hint_log_phi
  have hFF_int : Integrable (fun p : ℝ × ℝ => 𝒞 ‖phi (false, p.1) - phi (false, p.2)‖) (lam0.prod lam0) :=
    hLogPhi_parts false false
  have hFT_int : Integrable (fun p : ℝ × ℝ => 𝒞 ‖phi (false, p.1) - phi (true, p.2)‖) (lam0.prod lam0) :=
    hLogPhi_parts false true
  have hTT_int : Integrable (fun p : ℝ × ℝ => 𝒞 ‖phi (true, p.1) - phi (true, p.2)‖) (lam0.prod lam0) :=
    hLogPhi_parts true true
  have hFF_le : 𝒞 L - 2 * 𝒞 2 +
      (∫ pr : ℝ × ℝ, e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2) ∂(lam0.prod lam0)) ≤
      ∫ pr : ℝ × ℝ, 𝒞 ‖phi (false, pr.1) - phi (false, pr.2)‖ ∂(lam0.prod lam0) := by
    have hpt : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), 𝒞 L + 𝒞 |alphaFn pr.1 - alphaFn pr.2| +
          e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2) ≤ 𝒞 ‖phi (false, pr.1) - phi (false, pr.2)‖ := by
      filter_upwards [hae_Ioo_prod, hae_alpha_diff] with pr hIoo hne
      have h1 := hlip_pp_re pr.1 hIoo.1 pr.2 hIoo.2
      have h2 := hlip_y pr.1 pr.2
      have hd1 : L * |alphaFn pr.1 - alphaFn pr.2| ≤ |(p pr.1).re - (p pr.2).re| :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_left a b) (abs_nonneg _)) h1
      have hd2 : L * |y pr.1 - y pr.2| ≤ |(p pr.1).im - (p pr.2).im| :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_right a b) (abs_nonneg _)) h2
      have hsq : L ^ 2 * ((alphaFn pr.1 - alphaFn pr.2) ^ 2 + (y pr.1 - y pr.2) ^ 2) ≤
          ((p pr.1).re - (p pr.2).re) ^ 2 + ((p pr.1).im - (p pr.2).im) ^ 2 := by
        have hs1 : L ^ 2 * (alphaFn pr.1 - alphaFn pr.2) ^ 2 ≤ ((p pr.1).re - (p pr.2).re) ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg hL_pos.le (abs_nonneg _)) hd1 2
        have hs2 : L ^ 2 * (y pr.1 - y pr.2) ^ 2 ≤ ((p pr.1).im - (p pr.2).im) ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg hL_pos.le (abs_nonneg _)) hd2 2
        linarith
      have hda_ne : alphaFn pr.1 - alphaFn pr.2 ≠ 0 := sub_ne_zero.mpr hne
      have hp_ne : phi (false, pr.1) ≠ phi (false, pr.2) := fun he => by
        have he' : p pr.1 = p pr.2 := he
        rw [he', sub_self, abs_zero] at hd1
        have h0 : |alphaFn pr.1 - alphaFn pr.2| ≤ 0 := nonpos_of_mul_nonpos_right hd1 hL_pos
        exact hda_ne (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
      have hnorm_ge := hlog_sq_norm (phi (false, pr.1)) (phi (false, pr.2)) hp_ne
      have hlhs_pos : 0 < L ^ 2 * ((alphaFn pr.1 - alphaFn pr.2) ^ 2 + (y pr.1 - y pr.2) ^ 2) :=
        mul_pos (sq_pos_of_pos hL_pos) (by positivity)
      have hlog1 := 𝒲 hlhs_pos hsq
      have hfac : L ^ 2 * ((alphaFn pr.1 - alphaFn pr.2) ^ 2 + (y pr.1 - y pr.2) ^ 2) =
          (L * |alphaFn pr.1 - alphaFn pr.2|) ^ 2 *
            (1 + ((y pr.1 - y pr.2) / (alphaFn pr.1 - alphaFn pr.2)) ^ 2) := by
        rw [mul_pow, sq_abs]; field_simp [hda_ne]
      dsimp [phi, phiMap] at hnorm_ge ⊢
      rw [hnorm_ge]
      have hlog2 : (1 / 2 : ℝ) * 𝒞 (L ^ 2 * ((alphaFn pr.1 - alphaFn pr.2) ^ 2 + (y pr.1 - y pr.2) ^ 2)) ≤
          (1 / 2 : ℝ) * 𝒞 (((p pr.1).re - (p pr.2).re) ^ 2 + ((p pr.1).im - (p pr.2).im) ^ 2) := by
        linarith
      rw [hfac, 𝒭 (pow_ne_zero 2 (mul_pos hL_pos (abs_pos.mpr hda_ne)).ne') (by positivity), 𝒰, 𝒭 hL_pos.ne' (abs_pos.mpr hda_ne).ne'] at hlog2
      have hrat := half_log_one_add_sq_ge ((y pr.1 - y pr.2) / (alphaFn pr.1 - alphaFn pr.2))
      have herat : e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2) =
          ((y pr.1 - y pr.2) / (alphaFn pr.1 - alphaFn pr.2)) ^ 2 /
            (2 + ((y pr.1 - y pr.2) / (alphaFn pr.1 - alphaFn pr.2)) ^ 2) := by
        unfold e1Rat; dsimp only; rw [if_neg hda_ne, div_pow]
      linarith
    have h12 : Integrable (fun pr : ℝ × ℝ => 𝒞 L + 𝒞 |alphaFn pr.1 - alphaFn pr.2|) (lam0.prod lam0) :=
      (integrable_const _).add hm_y_int.1
    have hint_lhs : Integrable (fun pr : ℝ × ℝ =>
        (𝒞 L + 𝒞 |alphaFn pr.1 - alphaFn pr.2|) +
          e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2)) (lam0.prod lam0) :=
      h12.add hm_e1_y
    have him := integral_mono_ae hint_lhs hFF_int hpt
    change (∫ pr : ℝ × ℝ, (𝒞 L + 𝒞 |alphaFn pr.1 - alphaFn pr.2|) +
        e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2) ∂(lam0.prod lam0)) ≤ _ at him
    rw [integral_add h12 hm_e1_y, integral_add (integrable_const _) hm_y_int.1,
      integral_const, probReal_univ, one_smul, hm_y_int.2] at him
    linarith
  have hTT_le : 𝒞 L - 2 * 𝒞 2 +
      (∫ pr : ℝ × ℝ, e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2) ∂(lam0.prod lam0)) ≤
      ∫ pr : ℝ × ℝ, 𝒞 ‖phi (true, pr.1) - phi (true, pr.2)‖ ∂(lam0.prod lam0) := by
    have hpt : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), 𝒞 L + 𝒞 |alphaFn pr.1 - alphaFn pr.2| +
          e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2) ≤ 𝒞 ‖phi (true, pr.1) - phi (true, pr.2)‖ := by
      filter_upwards [hae_Ioo_prod, hae_alpha_diff] with pr hIoo hne
      have h1 := hlip_u pr.1 pr.2
      have h2 := hlip_qq_im pr.1 hIoo.1 pr.2 hIoo.2
      have hd1 : L * |u pr.1 - u pr.2| ≤ |(q pr.1).re - (q pr.2).re| :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_left a b) (abs_nonneg _)) h1
      have hd2 : L * |alphaFn pr.1 - alphaFn pr.2| ≤ |(q pr.1).im - (q pr.2).im| :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_right a b) (abs_nonneg _)) h2
      have hsq : L ^ 2 * ((alphaFn pr.1 - alphaFn pr.2) ^ 2 + (u pr.1 - u pr.2) ^ 2) ≤
          ((q pr.1).re - (q pr.2).re) ^ 2 + ((q pr.1).im - (q pr.2).im) ^ 2 := by
        have hs1 : L ^ 2 * (u pr.1 - u pr.2) ^ 2 ≤ ((q pr.1).re - (q pr.2).re) ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg hL_pos.le (abs_nonneg _)) hd1 2
        have hs2 : L ^ 2 * (alphaFn pr.1 - alphaFn pr.2) ^ 2 ≤ ((q pr.1).im - (q pr.2).im) ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg hL_pos.le (abs_nonneg _)) hd2 2
        linarith
      have hda_ne : alphaFn pr.1 - alphaFn pr.2 ≠ 0 := sub_ne_zero.mpr hne
      have hp_ne : phi (true, pr.1) ≠ phi (true, pr.2) := fun he => by
        have he' : q pr.1 = q pr.2 := he
        rw [he', sub_self, abs_zero] at hd2
        have h0 : |alphaFn pr.1 - alphaFn pr.2| ≤ 0 := nonpos_of_mul_nonpos_right hd2 hL_pos
        exact hda_ne (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
      have hnorm_ge := hlog_sq_norm (phi (true, pr.1)) (phi (true, pr.2)) hp_ne
      have hlhs_pos : 0 < L ^ 2 * ((alphaFn pr.1 - alphaFn pr.2) ^ 2 + (u pr.1 - u pr.2) ^ 2) :=
        mul_pos (sq_pos_of_pos hL_pos) (by positivity)
      have hlog1 := 𝒲 hlhs_pos hsq
      have hfac : L ^ 2 * ((alphaFn pr.1 - alphaFn pr.2) ^ 2 + (u pr.1 - u pr.2) ^ 2) =
          (L * |alphaFn pr.1 - alphaFn pr.2|) ^ 2 *
            (1 + ((u pr.1 - u pr.2) / (alphaFn pr.1 - alphaFn pr.2)) ^ 2) := by
        rw [mul_pow, sq_abs]; field_simp [hda_ne]
      dsimp [phi, phiMap] at hnorm_ge ⊢
      rw [hnorm_ge]
      have hlog2 : (1 / 2 : ℝ) * 𝒞 (L ^ 2 * ((alphaFn pr.1 - alphaFn pr.2) ^ 2 + (u pr.1 - u pr.2) ^ 2)) ≤
          (1 / 2 : ℝ) * 𝒞 (((q pr.1).re - (q pr.2).re) ^ 2 + ((q pr.1).im - (q pr.2).im) ^ 2) := by
        linarith
      rw [hfac, 𝒭 (pow_ne_zero 2 (mul_pos hL_pos (abs_pos.mpr hda_ne)).ne') (by positivity), 𝒰, 𝒭 hL_pos.ne' (abs_pos.mpr hda_ne).ne'] at hlog2
      have hrat := half_log_one_add_sq_ge ((u pr.1 - u pr.2) / (alphaFn pr.1 - alphaFn pr.2))
      have herat : e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2) =
          ((u pr.1 - u pr.2) / (alphaFn pr.1 - alphaFn pr.2)) ^ 2 /
            (2 + ((u pr.1 - u pr.2) / (alphaFn pr.1 - alphaFn pr.2)) ^ 2) := by
        unfold e1Rat; dsimp only; rw [if_neg hda_ne, div_pow]
      linarith
    have h12 : Integrable (fun pr : ℝ × ℝ => 𝒞 L + 𝒞 |alphaFn pr.1 - alphaFn pr.2|) (lam0.prod lam0) :=
      (integrable_const _).add hm_y_int.1
    have hint_lhs : Integrable (fun pr : ℝ × ℝ =>
        (𝒞 L + 𝒞 |alphaFn pr.1 - alphaFn pr.2|) +
          e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2)) (lam0.prod lam0) :=
      h12.add hm_e1_u
    have him := integral_mono_ae hint_lhs hTT_int hpt
    change (∫ pr : ℝ × ℝ, (𝒞 L + 𝒞 |alphaFn pr.1 - alphaFn pr.2|) +
        e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2) ∂(lam0.prod lam0)) ≤ _ at him
    rw [integral_add h12 hm_e1_u, integral_add (integrable_const _) hm_y_int.1,
      integral_const, probReal_univ, one_smul, hm_y_int.2] at him
    linarith
  have hFT_le : 𝒞 L + (1 / 2 : ℝ) * 𝒞 2 - 2 * 𝒞 2 +
      (∫ pr : ℝ × ℝ, e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2) ∂(lam0.prod lam0)) ≤
      ∫ pr : ℝ × ℝ, 𝒞 ‖phi (false, pr.1) - phi (true, pr.2)‖ ∂(lam0.prod lam0) := by
    have hm_ya_swap : Integrable (fun pr : ℝ × ℝ => 𝒞 |y pr.1 - alphaFn pr.2|) (lam0.prod lam0) ∧
        (∫ pr : ℝ × ℝ, 𝒞 |y pr.1 - alphaFn pr.2| ∂(lam0.prod lam0)) = -2 * 𝒞 2 := by
      have hsw := integrable_and_integral_log_alpha_sub_fn hm_y hy_mem
      have hmp : MeasurePreserving Prod.swap (lam0.prod lam0) (lam0.prod lam0) := Measure.measurePreserving_swap
      have h1 : Integrable (fun pr : ℝ × ℝ => 𝒞 |y pr.1 - alphaFn pr.2|) (lam0.prod lam0) := by
        refine ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hsw.1).congr ?_
        refine ae_of_all _ fun pr => ?_
        dsimp only [𝒱, Prod.swap]
        rw [abs_sub_comm]
      have h2 : (∫ pr : ℝ × ℝ, 𝒞 |y pr.1 - alphaFn pr.2| ∂(lam0.prod lam0)) = -2 * 𝒞 2 := by
        rw [← hsw.2, ← hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
        refine integral_congr_ae (ae_of_all _ fun pr => ?_)
        dsimp only [𝒱, Prod.swap]
        rw [abs_sub_comm]
      exact ⟨h1, h2⟩
    have hpt : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), 𝒞 L + (1 / 2 : ℝ) * 𝒞 2 +
          (1 / 2 : ℝ) * 𝒞 |alphaFn pr.1 - u pr.2| +
          (1 / 2 : ℝ) * 𝒞 |y pr.1 - alphaFn pr.2| +
          e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2) ≤ 𝒞 ‖phi (false, pr.1) - phi (true, pr.2)‖ := by
      filter_upwards [hae_Ioo_prod, hae_alpha_u, hae_y_alpha] with pr hIoo hne1 hne2
      let A := |alphaFn pr.1 - u pr.2|
      let B := |y pr.1 - alphaFn pr.2|
      have hA : 0 < A := abs_pos.mpr (sub_ne_zero.mpr hne1)
      have hB : 0 < B := abs_pos.mpr (sub_ne_zero.mpr hne2)
      have hd1 : L * A ≤ |(p pr.1).re - (q pr.2).re| :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_left a b) (abs_nonneg _)) (hlip_pq_re pr.1 hIoo.1 pr.2)
      have hd2 : L * B ≤ |(p pr.1).im - (q pr.2).im| :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_right a b) (abs_nonneg _)) (hlip_pq_im pr.1 pr.2 hIoo.2)
      have hsq : L ^ 2 * (A ^ 2 + B ^ 2) ≤
          ((p pr.1).re - (q pr.2).re) ^ 2 + ((p pr.1).im - (q pr.2).im) ^ 2 := by
        have hs1 : L ^ 2 * A ^ 2 ≤ ((p pr.1).re - (q pr.2).re) ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg hL_pos.le hA.le) hd1 2
        have hs2 : L ^ 2 * B ^ 2 ≤ ((p pr.1).im - (q pr.2).im) ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg hL_pos.le hB.le) hd2 2
        linarith
      have hp_ne : phi (false, pr.1) ≠ phi (true, pr.2) := fun he => by
        have he' : p pr.1 = q pr.2 := he
        rw [he', sub_self, abs_zero] at hd1
        have h0 : A ≤ 0 := nonpos_of_mul_nonpos_right hd1 hL_pos
        linarith
      have hnorm_ge := hlog_sq_norm (phi (false, pr.1)) (phi (true, pr.2)) hp_ne
      have hlhs_pos : 0 < L ^ 2 * (A ^ 2 + B ^ 2) := mul_pos (sq_pos_of_pos hL_pos) (by positivity)
      have hlog1 := 𝒲 hlhs_pos hsq
      have hfac : L ^ 2 * (A ^ 2 + B ^ 2) =
          (L ^ 2 * (2 * A * B)) * ((A ^ 2 + B ^ 2) / (2 * A * B)) := by
        field_simp [hA.ne', hB.ne']
      dsimp [phi, phiMap] at hnorm_ge ⊢
      rw [hnorm_ge]
      have hlog2 : (1 / 2 : ℝ) * 𝒞 (L ^ 2 * (A ^ 2 + B ^ 2)) ≤
          (1 / 2 : ℝ) * 𝒞 (((p pr.1).re - (q pr.2).re) ^ 2 + ((p pr.1).im - (q pr.2).im) ^ 2) := by
        linarith
      rw [hfac, 𝒭 (mul_pos (sq_pos_of_pos hL_pos) (by positivity)).ne' (by positivity), 𝒭 (sq_pos_of_pos hL_pos).ne' (by positivity), 𝒭 (by positivity) hB.ne', 𝒭 (by norm_num) hA.ne', 𝒰] at hlog2
      have hrat := half_log_amgm_ge hA hB
      have herat : e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2) = ((A - B) / (A + B)) ^ 2 := by
        unfold e12Rat; dsimp only; rw [if_neg (not_or.mpr ⟨hA.ne', hB.ne'⟩)]
      linarith
    have h1 : Integrable (fun pr : ℝ × ℝ => 𝒞 L + (1 / 2 : ℝ) * 𝒞 2) (lam0.prod lam0) :=
      integrable_const _
    have h2 : Integrable (fun pr : ℝ × ℝ =>
        (𝒞 L + (1 / 2 : ℝ) * 𝒞 2) + (1 / 2 : ℝ) * 𝒞 |alphaFn pr.1 - u pr.2|) (lam0.prod lam0) :=
      h1.add (hm_u_int.1.const_mul _)
    have h123 : Integrable (fun pr : ℝ × ℝ =>
        ((𝒞 L + (1 / 2 : ℝ) * 𝒞 2) + (1 / 2 : ℝ) * 𝒞 |alphaFn pr.1 - u pr.2|) +
          (1 / 2 : ℝ) * 𝒞 |y pr.1 - alphaFn pr.2|) (lam0.prod lam0) :=
      h2.add (hm_ya_swap.1.const_mul _)
    have hint_lhs : Integrable (fun pr : ℝ × ℝ =>
        (((𝒞 L + (1 / 2 : ℝ) * 𝒞 2) + (1 / 2 : ℝ) * 𝒞 |alphaFn pr.1 - u pr.2|) +
          (1 / 2 : ℝ) * 𝒞 |y pr.1 - alphaFn pr.2|) +
          e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2)) (lam0.prod lam0) :=
      h123.add hm_e12
    have him := integral_mono_ae hint_lhs hFT_int hpt
    change (∫ pr : ℝ × ℝ, (((𝒞 L + (1 / 2 : ℝ) * 𝒞 2) +
        (1 / 2 : ℝ) * 𝒞 |alphaFn pr.1 - u pr.2|) +
        (1 / 2 : ℝ) * 𝒞 |y pr.1 - alphaFn pr.2|) +
        e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2) ∂(lam0.prod lam0)) ≤ _ at him
    rw [integral_add h123 hm_e12, integral_add h2 (hm_ya_swap.1.const_mul _),
      integral_add h1 (hm_u_int.1.const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, hm_u_int.2, hm_ya_swap.2] at him
    linarith
  have hTF_eq : (∫ pr : ℝ × ℝ, 𝒞 ‖phi (true, pr.1) - phi (false, pr.2)‖ ∂(lam0.prod lam0)) =
      ∫ pr : ℝ × ℝ, 𝒞 ‖phi (false, pr.1) - phi (true, pr.2)‖ ∂(lam0.prod lam0) := by
    have hmp : MeasurePreserving Prod.swap (lam0.prod lam0) (lam0.prod lam0) := Measure.measurePreserving_swap
    rw [← hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun pr => ?_)
    dsimp only [𝒱, Prod.swap]
    rw [norm_sub_rev]
  have hE_log : energyRat y u ≤ 2 * 𝒞 2 - (1 / 4 : ℝ) * 𝒞 2 - 𝒞 L := by
    unfold energyRat
    linarith
  have hL_log : 𝒞 (33 / 10 : ℝ) < 𝒞 L := 𝔵 (by norm_num) (by linarith)
  have hcomb : (7 / 4 : ℝ) * 𝒞 2 - 𝒞 (33 / 10 : ℝ) =
      (1 / 4 : ℝ) * 𝒞 (1280000 / 1185921 : ℝ) := by
    have hpow2 : 𝒞 ((2 : ℝ) ^ 7) = 7 * 𝒞 2 := by rw [𝒰]; norm_num
    have hpow3 : 𝒞 ((33 / 10 : ℝ) ^ 4) = 4 * 𝒞 (33 / 10 : ℝ) := by rw [𝒰]; norm_num
    have hdiv : 𝒞 (1280000 / 1185921 : ℝ) = 𝒞 ((2 : ℝ) ^ 7) - 𝒞 ((33 / 10 : ℝ) ^ 4) := by
      rw [← 𝔶 (by positivity) (by positivity)]
      congr 1; norm_num
    rw [hdiv, hpow2, hpow3]
    ring
  have hlog_ub : 𝒞 (1280000 / 1185921 : ℝ) ≤ 94079 / 1185921 := by
    have h1 := 𝓘 (by norm_num : (0 : ℝ) < 1280000 / 1185921)
    linarith
  refine ⟨z₀, hz₀, hy_mem, hu_mem, hm_y, hm_u, ?_⟩
  linarith

-- ============================================================================
-- Section 6A: 14-bucket discretization lower bound on energyRat
-- ============================================================================

private def wxList : List ℤ := [188, 79, 62, 53, 47, 40, 31, 31, 40, 47, 53, 62, 79, 188]
private def tNumList : List ℕ := [0, 188, 267, 329, 382, 429, 469, 500, 531, 571, 618, 671, 733, 812, 1000]
private def exLoList : List ℤ := [0, 846, 1657, 2440, 3188, 3893, 4513, 5000, 5485, 6105, 6810, 7558, 8341, 9152, 10000]
private def exHiList : List ℤ := [0, 848, 1659, 2442, 3190, 3895, 4515, 5000, 5487, 6107, 6812, 7560, 8343, 9154, 10000]
private def eyList : List ℤ := [0, 850, 1660, 2440, 3190, 3890, 4510, 5000, 5490, 6110, 6810, 7560, 8340, 9150, 10000]

private def getAt (xs : List ℤ) (k : ℕ) : ℤ :=
  match xs, k with
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAt xs k
  | [], _ => 0

private def getAtNat (xs : List ℕ) (k : ℕ) : ℕ :=
  match xs, k with
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAtNat xs k
  | [], _ => 0

private def distIv (alo ahi blo bhi : ℤ) : ℤ :=
  if ahi ≥ blo ∧ bhi ≥ alo then 0
  else if ahi < blo then blo - ahi else alo - bhi

private def maxdistIv (alo ahi blo bhi : ℤ) : ℤ :=
  let d1 := 𝒬 (alo - bhi)
  let d2 := 𝒬 (ahi - blo)
  𝒝 (if d1 ≥ d2 then d1 else d2)

private def M1Int (i j i2 j2 : ℕ) : ℤ :=
  let ylo := getAt eyList j
  let yhi := getAt eyList (j + 1)
  let y2lo := getAt eyList j2
  let y2hi := getAt eyList (j2 + 1)
  let dy := distIv ylo yhi y2lo y2hi
  if dy == 0 then 0 else
  let wi := getAt wxList i
  let wi2 := getAt wxList i2
  let xlo := getAt exLoList i
  let xhi := getAt exHiList (i + 1)
  let x2lo := getAt exLoList i2
  let x2hi := getAt exHiList (i2 + 1)
  let dx := maxdistIv xlo xhi x2lo x2hi
  (100 * wi * wi2 * dy * dy) / (2 * dx * dx + dy * dy)

private def M12Int (i j l k : ℕ) : ℤ :=
  let xlo := getAt exLoList i
  let xhi := getAt exHiList (i + 1)
  let ylo := getAt eyList j
  let yhi := getAt eyList (j + 1)
  let ulo := getAt eyList k
  let uhi := getAt eyList (k + 1)
  let vlo := getAt exLoList l
  let vhi := getAt exHiList (l + 1)
  let dxMin := distIv xlo xhi ulo uhi
  let dxMax := maxdistIv xlo xhi ulo uhi
  let dyMin := distIv ylo yhi vlo vhi
  let dyMax := maxdistIv ylo yhi vlo vhi
  if dxMax ≥ dyMin ∧ dyMax ≥ dxMin then 0 else
  let dlo := if dxMax < dyMin then dxMax else dyMax
  let dhi := if dxMax < dyMin then dyMin else dxMin
  let wi := getAt wxList i
  let wl := getAt wxList l
  let diff := dhi - dlo
  let sum := dhi + dlo
  (100 * wi * wl * diff * diff) / (sum * sum)

private lemma distIv_nonneg (alo ahi blo bhi : ℤ) : 0 ≤ distIv alo ahi blo bhi := by
  unfold distIv; split_ifs <;> omega

private lemma wxList_pos (i : Fin 14) : 0 < getAt wxList i.1 := by
  fin_cases i <;> decide

private lemma tNumList_diff (i : Fin 14) :
    (getAtNat tNumList (i.1 + 1) : ℤ) - getAtNat tNumList i.1 = getAt wxList i.1 := by
  fin_cases i <;> decide

private lemma tNumList_mono (i : Fin 14) :
    getAtNat tNumList i.1 ≤ getAtNat tNumList (i.1 + 1) := by
  fin_cases i <;> decide

private lemma tNumList_range (i : Fin 15) : getAtNat tNumList i.1 ≤ 1000 := by
  fin_cases i <;> decide

private lemma eyList_mono (i : Fin 14) : getAt eyList i.1 ≤ getAt eyList (i.1 + 1) := by
  fin_cases i <;> decide

private lemma M1Int_nonneg (i j i2 j2 : Fin 14) : 0 ≤ M1Int i.1 j.1 i2.1 j2.1 := by
  unfold M1Int
  dsimp only
  split_ifs with h
  · exact le_rfl
  · refine 𝓽 ?_ ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (wxList_pos i).le)
        (wxList_pos i2).le) (distIv_nonneg _ _ _ _)) (distIv_nonneg _ _ _ _)
    · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (𝒻 _)) (𝒻 _))
        (mul_self_nonneg _)

private lemma M12Int_nonneg (i j l k : Fin 14) : 0 ≤ M12Int i.1 j.1 l.1 k.1 := by
  unfold M12Int
  dsimp only
  by_cases h :
      maxdistIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt eyList k.1) (getAt eyList (k.1 + 1)) ≥
        distIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt exLoList l.1) (getAt exHiList (l.1 + 1)) ∧
      maxdistIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt exLoList l.1) (getAt exHiList (l.1 + 1)) ≥
        distIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt eyList k.1) (getAt eyList (k.1 + 1))
  · rw [if_pos h]
  · rw [if_neg h]
    refine 𝓽 ?_ (mul_self_nonneg _)
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (wxList_pos i).le) (wxList_pos l).le)
      (mul_self_nonneg _)

private noncomputable def tEdge (i : Fin 15) : ℝ := (getAtNat tNumList i.1 : ℝ) / 1000
private noncomputable def exLo (i : Fin 15) : ℝ := (getAt exLoList i.1 : ℝ) / 10000
private noncomputable def exHi (i : Fin 15) : ℝ := (getAt exHiList i.1 : ℝ) / 10000
private noncomputable def eyEdge (i : Fin 15) : ℝ := (getAt eyList i.1 : ℝ) / 10000

private lemma tEdge_mono : Monotone tEdge := by
  have haux : ∀ b : ℕ, b ≤ 14 → ∀ a : ℕ, a ≤ b →
      getAtNat tNumList a ≤ getAtNat tNumList b := by
    intro b hb
    induction b with
    | zero => intro a ha; rw [𝓦 ha]
    | succ k ih =>
      intro a ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) a (by omega)) (tNumList_mono ⟨k, by omega⟩)
  intro i j hij
  unfold tEdge
  exact div_le_div_of_nonneg_right (by exact_mod_cast haux j.1 (by omega) i.1 hij) (by norm_num)

private lemma eyEdge_mono : Monotone eyEdge := by
  have haux : ∀ b : ℕ, b ≤ 14 → ∀ a : ℕ, a ≤ b →
      getAt eyList a ≤ getAt eyList b := by
    intro b hb
    induction b with
    | zero => intro a ha; rw [𝓦 ha]
    | succ k ih =>
      intro a ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) a (by omega)) (eyList_mono ⟨k, by omega⟩)
  intro i j hij
  unfold eyEdge
  exact div_le_div_of_nonneg_right (by exact_mod_cast haux j.1 (by omega) i.1 hij) (by norm_num)

private lemma tEdge_bounds (i : Fin 15) : 0 ≤ tEdge i ∧ tEdge i ≤ 1 := by
  unfold tEdge
  refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩
  rw [div_le_one (by norm_num)]
  exact_mod_cast tNumList_range i

private lemma alphaFn_tEdge_bounds (i : Fin 15) :
    exLo i ≤ alphaFn (tEdge i) ∧ alphaFn (tEdge i) ≤ exHi i := by
  have h1m : ∀ a b : ℝ, a + b = 1 → alphaFn a = 1 - alphaFn b := fun a b hab => by
    have : a = 1 - b := by linarith
    rw [this, alphaFn_symm]
  have hmid : alphaFn (1 / 2 : ℝ) = 1 / 2 := by
    unfold alphaFn
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, 𝔺]
    norm_num
  fin_cases i
  · unfold tEdge exLo exHi alphaFn; norm_num [tNumList, exLoList, exHiList, getAt, getAtNat]
  · have h := alphaFn_bound_1
    unfold tEdge exLo exHi; norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢; exact h
  · have h := alphaFn_bound_2
    unfold tEdge exLo exHi; norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢; exact h
  · have h := alphaFn_bound_3
    unfold tEdge exLo exHi; norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢; exact h
  · have h := alphaFn_bound_4
    unfold tEdge exLo exHi; norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢; exact h
  · have h := alphaFn_bound_5
    unfold tEdge exLo exHi; norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢; exact h
  · have h := alphaFn_bound_6
    unfold tEdge exLo exHi; norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢; exact h
  · unfold tEdge exLo exHi
    norm_num [tNumList, exLoList, exHiList, getAt, getAtNat, hmid]
  · have h := alphaFn_bound_6
    unfold tEdge exLo exHi
    norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢
    rw [h1m (531 / 1000 : ℝ) (469 / 1000 : ℝ) (by norm_num)]
    constructor <;> linarith
  · have h := alphaFn_bound_5
    unfold tEdge exLo exHi
    norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢
    rw [h1m (571 / 1000 : ℝ) (429 / 1000 : ℝ) (by norm_num)]
    constructor <;> linarith
  · have h := alphaFn_bound_4
    unfold tEdge exLo exHi
    norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢
    rw [h1m (309 / 500 : ℝ) (191 / 500 : ℝ) (by norm_num)]
    constructor <;> linarith
  · have h := alphaFn_bound_3
    unfold tEdge exLo exHi
    norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢
    rw [h1m (671 / 1000 : ℝ) (329 / 1000 : ℝ) (by norm_num)]
    constructor <;> linarith
  · have h := alphaFn_bound_2
    unfold tEdge exLo exHi
    norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢
    rw [h1m (733 / 1000 : ℝ) (267 / 1000 : ℝ) (by norm_num)]
    constructor <;> linarith
  · have h := alphaFn_bound_1
    unfold tEdge exLo exHi
    norm_num [tNumList, exLoList, exHiList, getAt, getAtNat] at h ⊢
    rw [h1m (203 / 250 : ℝ) (47 / 250 : ℝ) (by norm_num)]
    constructor <;> linarith
  · unfold tEdge exLo exHi alphaFn; norm_num [tNumList, exLoList, exHiList, getAt, getAtNat]

private def tBucket (i : Fin 14) : Set ℝ :=
  Ioo (0 : ℝ) 1 ∩ Ico (tEdge i.castSucc) (tEdge i.succ)

private lemma measurableSet_tBucket (i : Fin 14) : MeasurableSet (tBucket i) :=
  measurableSet_Ioo.inter measurableSet_Ico

private lemma tBucket_disjoint : Pairwise fun i j : Fin 14 => Disjoint (tBucket i) (tBucket j) := by
  intro i j hij
  rw [𝓁]
  intro t hti htj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    linarith [hti.2.2, htj.2.1, tEdge_mono hle]
  · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    linarith [htj.2.2, hti.2.1, tEdge_mono hle]

private lemma lam0_tBucket (i : Fin 14) :
    lam0 (tBucket i) = 𝒾 ((getAt wxList i.1 : ℝ) / 1000) := by
  have hi1 : Ioo (tEdge i.castSucc) (tEdge i.succ) ⊆ tBucket i := fun t ht =>
    ⟨⟨lt_of_le_of_lt (tEdge_bounds i.castSucc).1 ht.1, lt_of_lt_of_le ht.2 (tEdge_bounds i.succ).2⟩,
     ht.1.le, ht.2⟩
  have hi2 : tBucket i ⊆ Icc (tEdge i.castSucc) (tEdge i.succ) := fun t ht =>
    ⟨ht.2.1, ht.2.2.le⟩
  have hdiff : tEdge i.succ - tEdge i.castSucc = (getAt wxList i.1 : ℝ) / 1000 := by
    unfold tEdge
    simp only [Fin.val_succ, Fin.val_castSucc]
    have hd := tNumList_diff i
    have hdr : ((getAtNat tNumList (i.1 + 1) : ℤ) - getAtNat tNumList i.1 : ℝ) = (getAt wxList i.1 : ℝ) := by
      exact_mod_cast hd
    push_cast at hdr
    linarith
  have hlam : lam0 (tBucket i) = volume (tBucket i) := by
    rw [lam0, Measure.restrict_apply (measurableSet_tBucket i)]
    have : tBucket i ∩ Ioo (0 : ℝ) 1 = tBucket i := Set.inter_eq_left.mpr fun _ h => h.1
    rw [this]
  rw [hlam]
  refine le_antisymm ?_ ?_
  · calc volume (tBucket i)
        ≤ volume (Icc (tEdge i.castSucc) (tEdge i.succ)) := measure_mono hi2
      _ = 𝒾 (tEdge i.succ - tEdge i.castSucc) := 𝔬
      _ = 𝒾 ((getAt wxList i.1 : ℝ) / 1000) := by rw [hdiff]
  · calc 𝒾 ((getAt wxList i.1 : ℝ) / 1000)
        = 𝒾 (tEdge i.succ - tEdge i.castSucc) := by rw [hdiff]
      _ = volume (Ioo (tEdge i.castSucc) (tEdge i.succ)) := 𝓻.symm
      _ ≤ volume (tBucket i) := measure_mono hi1

private lemma alphaFn_mem_bucket (i : Fin 14) {t : ℝ} (ht : t ∈ tBucket i) :
    exLo i.castSucc ≤ alphaFn t ∧ alphaFn t ≤ exHi i.succ := by
  have hmono := alphaFn_strictMonoOn.monotoneOn
  have ht0 := tEdge_bounds i.castSucc
  have ht1 := tEdge_bounds i.succ
  have hb0 := alphaFn_tEdge_bounds i.castSucc
  have hb1 := alphaFn_tEdge_bounds i.succ
  have hle1 : alphaFn (tEdge i.castSucc) ≤ alphaFn t :=
    hmono ht0 ⟨ht.1.1.le, ht.1.2.le⟩ ht.2.1
  have hle2 : alphaFn t ≤ alphaFn (tEdge i.succ) :=
    hmono ⟨ht.1.1.le, ht.1.2.le⟩ ht1 ht.2.2.le
  exact ⟨le_trans hb0.1 hle1, le_trans hle2 hb1.2⟩

private def yBucket (j : Fin 14) : Set ℝ :=
  if j.1 < 13 then Ico (eyEdge j.castSucc) (eyEdge j.succ)
  else Icc (eyEdge j.castSucc) (eyEdge j.succ)

private lemma measurableSet_yBucket (j : Fin 14) : MeasurableSet (yBucket j) := by
  unfold yBucket; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

private lemma yBucket_bounds {j : Fin 14} {v : ℝ} (hv : v ∈ yBucket j) :
    eyEdge j.castSucc ≤ v ∧ v ≤ eyEdge j.succ := by
  unfold yBucket at hv
  split_ifs at hv
  · exact ⟨hv.1, hv.2.le⟩
  · exact hv

private lemma yBucket_disjoint : Pairwise fun j₁ j₂ : Fin 14 => Disjoint (yBucket j₁) (yBucket j₂) := by
  intro j₁ j₂ hij
  rw [𝓁]
  intro v hv₁ hv₂
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hj1 : j₁.1 < 13 := by omega
    unfold yBucket at hv₁
    rw [if_pos hj1] at hv₁
    have hv₂b := yBucket_bounds hv₂
    have hle : j₁.succ ≤ j₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    linarith [hv₁.2, hv₂b.1, eyEdge_mono hle]
  · have hj2 : j₂.1 < 13 := by omega
    unfold yBucket at hv₂
    rw [if_pos hj2] at hv₂
    have hv₁b := yBucket_bounds hv₁
    have hle : j₂.succ ≤ j₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    linarith [hv₂.2, hv₁b.1, eyEdge_mono hle]

private lemma yBucket_covering {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : ∃ j : Fin 14, v ∈ yBucket j := by
  have he0 : eyEdge 0 = 0 := by unfold eyEdge; norm_num [eyList, getAt]
  have he14 : eyEdge 14 = 1 := by unfold eyEdge; norm_num [eyList, getAt]
  rcases eq_or_lt_of_le hv.2 with rfl | hvlt
  · refine ⟨⟨13, by omega⟩, ?_⟩
    unfold yBucket
    rw [if_neg (by decide)]
    exact ⟨by simpa [he14] using eyEdge_mono (show (⟨13, by omega⟩ : Fin 15) ≤ 14 by decide),
           by simp [he14]⟩
  · have aux : ∀ k : ℕ, ∀ hk : k ≤ 14, v < eyEdge ⟨k, 𝓴 hk⟩ →
        ∃ j : Fin 14, j.1 < k ∧ v ∈ yBucket j := by
      intro k hk hlt
      induction k with
      | zero =>
        change v < eyEdge 0 at hlt
        linarith [hv.1, he0]
      | succ m ih =>
        by_cases hm : v < eyEdge ⟨m, 𝓴 (by omega)⟩
        · obtain ⟨j, hj1, hj2⟩ := ih (by omega) hm
          exact ⟨j, Nat.lt_succ_of_lt hj1, hj2⟩
        · push Not at hm
          refine ⟨⟨m, by omega⟩, Nat.lt_succ_self m, ?_⟩
          unfold yBucket
          split_ifs
          · exact ⟨hm, hlt⟩
          · exact ⟨hm, hlt.le⟩
    obtain ⟨j, _, hj⟩ := aux 14 le_rfl (by simpa [he14] using hvlt)
    exact ⟨j, hj⟩

private abbrev Idx := Bool × Fin 14 × Fin 14

private def cell (y u : ℝ → ℝ) : Idx → Set ℝ
  | (false, i, j) => tBucket i ∩ y ⁻¹' yBucket j
  | (true, i, j) => tBucket i ∩ u ⁻¹' yBucket j

private lemma measurableSet_cell {y u : ℝ → ℝ} (hym : Measurable y) (hum : Measurable u) (a : Idx) :
    MeasurableSet (cell y u a) := by
  rcases a with ⟨p, i, j⟩
  cases p
  · exact (measurableSet_tBucket i).inter (hym (measurableSet_yBucket j))
  · exact (measurableSet_tBucket i).inter (hum (measurableSet_yBucket j))

private lemma cell_disjoint_side (y u : ℝ → ℝ) (p : Bool) :
    Pairwise fun a b : Fin 14 × Fin 14 => Disjoint (cell y u (p, a)) (cell y u (p, b)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  by_cases hi : i₁ = i₂
  · subst hi
    have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    cases p <;> exact Disjoint.mono 𝒼 𝒼
      ((yBucket_disjoint hj).preimage _)
  · cases p <;> exact Disjoint.mono 𝓨 𝓨 (tBucket_disjoint hi)

private noncomputable def zVec (y u : ℝ → ℝ) (a : Idx) : ℝ :=
  (lam0 (cell y u a)).toReal / ((getAt wxList a.2.1.1 : ℝ) / 1000)

private lemma zVec_nonneg (y u : ℝ → ℝ) (a : Idx) : 0 ≤ zVec y u a := by
  unfold zVec
  have hw : (0 : ℝ) < (getAt wxList a.2.1.1 : ℝ) / 1000 := by
    have : (0 : ℝ) < getAt wxList a.2.1.1 := by exact_mod_cast wxList_pos a.2.1
    linarith
  exact div_nonneg 𝓅 hw.le

private lemma zVec_row_sum {y u : ℝ → ℝ} (hy_mem : ∀ t, y t ∈ Icc (0 : ℝ) 1)
    (hu_mem : ∀ t, u t ∈ Icc (0 : ℝ) 1) (hym : Measurable y) (hum : Measurable u)
    (p : Bool) (i : Fin 14) :
    ∑ j : Fin 14, zVec y u (p, i, j) = 1 := by
  have helper : ∀ (g : ℝ → ℝ), Measurable g → (∀ t, g t ∈ Icc (0 : ℝ) 1) →
      ∑ j : Fin 14, (lam0 (tBucket i ∩ g ⁻¹' yBucket j)).toReal / ((getAt wxList i.1 : ℝ) / 1000) = 1 := by
    intro g hgm hg
    have hunion : (⋃ j ∈ (𝒳 : Finset (Fin 14)), (tBucket i ∩ g ⁻¹' yBucket j)) = tBucket i := by
      ext t
      simp only [Set.mem_iUnion, 𝒽, Set.mem_inter_iff, 𝓺, exists_prop, true_and]
      constructor
      · rintro ⟨_, ht, _⟩; exact ht
      · intro ht
        obtain ⟨j, hj⟩ := yBucket_covering (hg t)
        exact ⟨j, ht, hj⟩
    have hsum_meas : lam0 (tBucket i) = ∑ j : Fin 14, lam0 (tBucket i ∩ g ⁻¹' yBucket j) := by
      conv_lhs => rw [← hunion]
      exact measure_biUnion_finset (fun j₁ _ j₂ _ hne =>
        Disjoint.mono 𝒼 𝒼 ((yBucket_disjoint hne).preimage g))
        (fun j _ => (measurableSet_tBucket i).inter (hgm (measurableSet_yBucket j)))
    have hsum_real : (lam0 (tBucket i)).toReal = ∑ j : Fin 14, (lam0 (tBucket i ∩ g ⁻¹' yBucket j)).toReal := by
      rw [hsum_meas]
      exact 𝔍 fun j _ => ne_top_of_lt (measure_lt_top lam0 _)
    rw [← 𝔢, ← hsum_real, lam0_tBucket, 𝓛]
    · have hwpos : (0 : ℝ) < (getAt wxList i.1 : ℝ) / 1000 := by
        have : (0 : ℝ) < getAt wxList i.1 := by exact_mod_cast wxList_pos i
        linarith
      exact div_self hwpos.ne'
    · have : (0 : ℝ) < getAt wxList i.1 := by exact_mod_cast wxList_pos i
      linarith
  cases p
  · exact helper y hym hy_mem
  · exact helper u hum hu_mem

private lemma integral_prod_partition_ge {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : ι₁ → Set ℝ} {B : ι₂ → Set ℝ}
    (hAm : ∀ a, MeasurableSet (A a)) (hBm : ∀ b, MeasurableSet (B b))
    (hAd : Pairwise fun a₁ a₂ => Disjoint (A a₁) (A a₂))
    (hBd : Pairwise fun b₁ b₂ => Disjoint (B b₁) (B b₂))
    {F : ℝ × ℝ → ℝ} (hFi : Integrable F (lam0.prod lam0)) (hF0 : ∀ pr, 0 ≤ F pr)
    {S : Set (ℝ × ℝ)} (hS : ∀ᵐ pr ∂(lam0.prod lam0), pr ∈ S)
    {c : ι₁ → ι₂ → ℝ} (hc0 : ∀ a b, 0 ≤ c a b)
    (hcb : ∀ a b, ∀ x ∈ A a, ∀ y ∈ B b, (x, y) ∈ S → c a b ≤ F (x, y)) :
    ∑ a : ι₁, ∑ b : ι₂, (lam0 (A a)).toReal * (lam0 (B b)).toReal * c a b ≤
      ∫ pr : ℝ × ℝ, F pr ∂(lam0.prod lam0) := by
  let G : ℝ × ℝ → ℝ := fun pr =>
    ∑ a : ι₁, ∑ b : ι₂, (A a ×ˢ B b).indicator (fun _ => c a b) pr
  have hterm_int : ∀ a : ι₁, ∀ b : ι₂,
      Integrable (fun pr : ℝ × ℝ => (A a ×ˢ B b).indicator (fun _ => c a b) pr) (lam0.prod lam0) := by
    intro a b
    rw [integrable_indicator_iff ((hAm a).prod (hBm b))]
    exact (integrableOn_const (hs := measure_ne_top (lam0.prod lam0) _))
  have hGi : Integrable G (lam0.prod lam0) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm_int a b
  have hG_eq : ∫ pr : ℝ × ℝ, G pr ∂(lam0.prod lam0) =
      ∑ a : ι₁, ∑ b : ι₂, (lam0 (A a)).toReal * (lam0 (B b)).toReal * c a b := by
    dsimp [G]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm_int a b]
    refine 𝒠 rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hterm_int a b]
    refine 𝒠 rfl fun b _ => ?_
    rw [integral_indicator ((hAm a).prod (hBm b)), setIntegral_const, smul_eq_mul,
      Measure.real, Measure.prod_prod, 𝔏]
  have hle : ∀ᵐ pr ∂(lam0.prod lam0), G pr ≤ F pr := by
    filter_upwards [hS] with pr hprS
    dsimp [G]
    by_cases hex : ∃ a : ι₁, ∃ b : ι₂, pr ∈ A a ×ˢ B b
    · obtain ⟨a₀, b₀, hmem⟩ := hex
      have hsum_a : ∑ a : ι₁, ∑ b : ι₂, (A a ×ˢ B b).indicator (fun _ => c a b) pr = c a₀ b₀ := by
        rw [𝓣 a₀]
        · rw [𝓣 b₀]
          · exact Set.indicator_of_mem hmem _
          · intro b _ hne
            apply 𝓄
            intro hmem'
            exact (𝓁.mp (hBd hne)) hmem'.2 hmem.2
          · intro hn; exact absurd (𝒽 b₀) hn
        · intro a _ hne
          refine 𝓊 fun b _ => ?_
          apply 𝓄
          intro hmem'
          exact (𝓁.mp (hAd hne)) hmem'.1 hmem.1
        · intro hn; exact absurd (𝒽 a₀) hn
      rw [hsum_a]
      exact hcb a₀ b₀ pr.1 hmem.1 pr.2 hmem.2 hprS
    · push Not at hex
      have hzero : ∑ a : ι₁, ∑ b : ι₂, (A a ×ˢ B b).indicator (fun _ => c a b) pr = 0 := 𝓊 fun a _ => 𝓊 fun b _ => 𝓄 (hex a b) _
      rw [hzero]
      exact hF0 pr
  rw [← hG_eq]
  exact integral_mono_ae hGi hFi hle

private lemma distIv_le_abs {alo ahi blo bhi : ℤ} {a b : ℝ}
    (ha1 : (alo : ℝ) / 10000 ≤ a) (ha2 : a ≤ (ahi : ℝ) / 10000)
    (hb1 : (blo : ℝ) / 10000 ≤ b) (hb2 : b ≤ (bhi : ℝ) / 10000) :
    (distIv alo ahi blo bhi : ℝ) / 10000 ≤ |a - b| := by
  unfold distIv
  split_ifs with h1 h2
  · simp only [𝔄, zero_div]; exact abs_nonneg _
  · have h3 : (ahi : ℝ) / 10000 < (blo : ℝ) / 10000 := by
      have : (ahi : ℝ) < (blo : ℝ) := by exact_mod_cast h2
      linarith
    rw [abs_of_nonpos (by linarith)]
    push_cast; linarith
  · have hno : bhi < alo := by omega
    have h3 : (bhi : ℝ) / 10000 < (alo : ℝ) / 10000 := by
      have : (bhi : ℝ) < (alo : ℝ) := by exact_mod_cast hno
      linarith
    rw [abs_of_nonneg (by linarith)]
    push_cast; linarith

private lemma abs_le_maxdistIv {alo ahi blo bhi : ℤ} {a b : ℝ}
    (ha1 : (alo : ℝ) / 10000 ≤ a) (ha2 : a ≤ (ahi : ℝ) / 10000)
    (hb1 : (blo : ℝ) / 10000 ≤ b) (hb2 : b ≤ (bhi : ℝ) / 10000) :
    |a - b| ≤ (maxdistIv alo ahi blo bhi : ℝ) / 10000 := by
  unfold maxdistIv
  let n : ℕ := if 𝒬 (alo - bhi) ≥ 𝒬 (ahi - blo)
    then 𝒬 (alo - bhi) else 𝒬 (ahi - blo)
  have h1z : |(alo : ℤ) - bhi| ≤ (n : ℤ) := by
    rw [𝓷]; dsimp [n]; split_ifs <;> omega
  have h2z : |(ahi : ℤ) - blo| ≤ (n : ℤ) := by
    rw [𝓷]; dsimp [n]; split_ifs <;> omega
  have h1r : |(alo : ℝ) - bhi| ≤ (n : ℝ) := by exact_mod_cast h1z
  have h2r : |(ahi : ℝ) - blo| ≤ (n : ℝ) := by exact_mod_cast h2z
  rw [abs_le] at h1r h2r ⊢
  change -((n : ℝ) / 10000) ≤ a - b ∧ a - b ≤ (n : ℝ) / 10000
  constructor <;> linarith

private lemma e1Rat_ge_M1Int {i j i2 j2 : Fin 14} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : exLo i.castSucc ≤ x₁ ∧ x₁ ≤ exHi i.succ)
    (hx₂ : exLo i2.castSucc ≤ x₂ ∧ x₂ ≤ exHi i2.succ)
    (hy₁ : eyEdge j.castSucc ≤ y₁ ∧ y₁ ≤ eyEdge j.succ)
    (hy₂ : eyEdge j2.castSucc ≤ y₂ ∧ y₂ ≤ eyEdge j2.succ)
    (hxne : x₁ ≠ x₂) :
    (M1Int i.1 j.1 i2.1 j2.1 : ℝ) / (100 * (getAt wxList i.1 : ℝ) * (getAt wxList i2.1 : ℝ)) ≤
      e1Rat x₁ y₁ x₂ y₂ := by
  unfold M1Int
  dsimp only
  set dy := distIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt eyList j2.1) (getAt eyList (j2.1 + 1))
  by_cases hdy0 : dy = 0
  · simp [hdy0]; exact (e1Rat_bounds x₁ y₁ x₂ y₂).1
  · have hdy_pos : 0 < dy := lt_of_le_of_ne (distIv_nonneg _ _ _ _) (Ne.symm hdy0)
    have hif : (dy == 0) = false := by simp [hdy0]
    rw [if_neg (by simp [hdy0])]
    set wi := getAt wxList i.1
    set wi2 := getAt wxList i2.1
    set dx := maxdistIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt exLoList i2.1) (getAt exHiList (i2.1 + 1))
    have hdx_nn : 0 ≤ dx := by dsimp [dx, maxdistIv]; exact 𝒻 _
    have hwi_pos : 0 < (wi : ℝ) := by exact_mod_cast wxList_pos i
    have hwi2_pos : 0 < (wi2 : ℝ) := by exact_mod_cast wxList_pos i2
    have hdy_r : (dy : ℝ) / 10000 ≤ |y₁ - y₂| := distIv_le_abs hy₁.1 hy₁.2 hy₂.1 hy₂.2
    have hdx_r : |x₁ - x₂| ≤ (dx : ℝ) / 10000 := abs_le_maxdistIv hx₁.1 hx₁.2 hx₂.1 hx₂.2
    have hdy_pos_r : (0 : ℝ) < (dy : ℝ) / 10000 := by
      have : (0 : ℝ) < dy := by exact_mod_cast hdy_pos
      linarith
    have hdx_pos_r : 0 < |x₁ - x₂| := abs_pos.mpr (sub_ne_zero.mpr hxne)
    have he1 : e1Rat x₁ y₁ x₂ y₂ = |y₁ - y₂| ^ 2 / (2 * |x₁ - x₂| ^ 2 + |y₁ - y₂| ^ 2) := by
      unfold e1Rat; dsimp only
      rw [if_neg (sub_ne_zero.mpr hxne), sq_abs, sq_abs]
      have hne0 : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxne)
      field_simp [hne0]
    have hmono : ((dy : ℝ) / 10000) ^ 2 / (2 * ((dx : ℝ) / 10000) ^ 2 + ((dy : ℝ) / 10000) ^ 2) ≤
        e1Rat x₁ y₁ x₂ y₂ := by
      rw [he1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ((dy : ℝ) / 10000) ^ 2 * |x₁ - x₂| ^ 2 ≤ |y₁ - y₂| ^ 2 * ((dx : ℝ) / 10000) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hdy_pos_r.le hdy_r 2) (pow_le_pow_left₀ hdx_pos_r.le hdx_r 2)
          (sq_nonneg _) (sq_nonneg _)
      linarith
    have hden_pos : 0 < 2 * dx * dx + dy * dy := by nlinarith
    have hed := 𝓾 (100 * wi * wi2 * dy * dy) hden_pos.ne'
    have hed_r : (((100 * wi * wi2 * dy * dy) / (2 * dx * dx + dy * dy) : ℤ) : ℝ) *
        (2 * (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2) ≤
        100 * (wi : ℝ) * (wi2 : ℝ) * (dy : ℝ) ^ 2 := by
      have h1 : (((100 * wi * wi2 * dy * dy) / (2 * dx * dx + dy * dy) * (2 * dx * dx + dy * dy) : ℤ) : ℝ) ≤
          ((100 * wi * wi2 * dy * dy : ℤ) : ℝ) := by exact_mod_cast hed
      push_cast at h1
      ring_nf at h1 ⊢
      exact h1
    have hrat_eq : ((dy : ℝ) / 10000) ^ 2 / (2 * ((dx : ℝ) / 10000) ^ 2 + ((dy : ℝ) / 10000) ^ 2) =
        (dy : ℝ) ^ 2 / (2 * (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2) := by
      have hden_r : 2 * (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    have hcert : (((100 * wi * wi2 * dy * dy) / (2 * dx * dx + dy * dy) : ℤ) : ℝ) /
        (100 * (wi : ℝ) * (wi2 : ℝ)) ≤
        (dy : ℝ) ^ 2 / (2 * (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [hrat_eq] at hmono
    exact le_trans hcert hmono

private lemma e12Rat_ge_M12Int {i j l k : Fin 14} {x y u v : ℝ}
    (hx : exLo i.castSucc ≤ x ∧ x ≤ exHi i.succ)
    (hy : eyEdge j.castSucc ≤ y ∧ y ≤ eyEdge j.succ)
    (hu : eyEdge k.castSucc ≤ u ∧ u ≤ eyEdge k.succ)
    (hv : exLo l.castSucc ≤ v ∧ v ≤ exHi l.succ)
    (hxune : x ≠ u) (hyvne : y ≠ v) :
    (M12Int i.1 j.1 l.1 k.1 : ℝ) / (100 * (getAt wxList i.1 : ℝ) * (getAt wxList l.1 : ℝ)) ≤
      e12Rat x y u v := by
  unfold M12Int
  dsimp only
  set wi := getAt wxList i.1
  set wl := getAt wxList l.1
  set dxMin := distIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt eyList k.1) (getAt eyList (k.1 + 1))
  set dxMax := maxdistIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt eyList k.1) (getAt eyList (k.1 + 1))
  set dyMin := distIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt exLoList l.1) (getAt exHiList (l.1 + 1))
  set dyMax := maxdistIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt exLoList l.1) (getAt exHiList (l.1 + 1))
  by_cases hzero : dxMax ≥ dyMin ∧ dyMax ≥ dxMin
  · rw [if_pos hzero]; simp; exact (e12Rat_bounds x y u v).1
  · rw [if_neg hzero]
    have hwi_pos : 0 < (wi : ℝ) := by exact_mod_cast wxList_pos i
    have hwl_pos : 0 < (wl : ℝ) := by exact_mod_cast wxList_pos l
    have hdx_pos : 0 < |x - u| := abs_pos.mpr (sub_ne_zero.mpr hxune)
    have hdy_pos : 0 < |y - v| := abs_pos.mpr (sub_ne_zero.mpr hyvne)
    have hdx_lo : (dxMin : ℝ) / 10000 ≤ |x - u| := distIv_le_abs hx.1 hx.2 hu.1 hu.2
    have hdx_hi : |x - u| ≤ (dxMax : ℝ) / 10000 := abs_le_maxdistIv hx.1 hx.2 hu.1 hu.2
    have hdy_lo : (dyMin : ℝ) / 10000 ≤ |y - v| := distIv_le_abs hy.1 hy.2 hv.1 hv.2
    have hdy_hi : |y - v| ≤ (dyMax : ℝ) / 10000 := abs_le_maxdistIv hy.1 hy.2 hv.1 hv.2
    have he12 : e12Rat x y u v = ((|x - u| - |y - v|) / (|x - u| + |y - v|)) ^ 2 := by
      unfold e12Rat; dsimp only
      rw [if_neg (not_or.mpr ⟨hdx_pos.ne', hdy_pos.ne'⟩)]
    set dlo := if dxMax < dyMin then dxMax else dyMax
    set dhi := if dxMax < dyMin then dyMin else dxMin
    have hd_lt : dlo < dhi := by
      dsimp [dlo, dhi]
      by_cases h : dxMax < dyMin
      · simp [h]
      · simp [h]; omega
    have hsum_pos : 0 < dhi + dlo := by
      have : 0 ≤ dlo := by
        dsimp [dlo]; split_ifs <;> [exact 𝒻 _; exact 𝒻 _]
      omega
    have hed := 𝓾 (100 * wi * wl * (dhi - dlo) * (dhi - dlo)) (mul_pos hsum_pos hsum_pos).ne'
    have hcert : (((100 * wi * wl * (dhi - dlo) * (dhi - dlo)) / ((dhi + dlo) * (dhi + dlo)) : ℤ) : ℝ) /
        (100 * (wi : ℝ) * (wl : ℝ)) ≤
        ((dhi - dlo : ℝ) / (dhi + dlo)) ^ 2 := by
      have h1 : (((100 * wi * wl * (dhi - dlo) * (dhi - dlo)) / ((dhi + dlo) * (dhi + dlo)) *
          ((dhi + dlo) * (dhi + dlo)) : ℤ) : ℝ) ≤
          ((100 * wi * wl * (dhi - dlo) * (dhi - dlo) : ℤ) : ℝ) := by exact_mod_cast hed
      push_cast at h1
      have hsum_r : (0 : ℝ) < (dhi : ℝ) + (dlo : ℝ) := by exact_mod_cast hsum_pos
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmono : ((dhi - dlo : ℝ) / (dhi + dlo)) ^ 2 ≤ e12Rat x y u v := by
      rw [he12]
      have hratio_ge : ∀ a b : ℝ, 0 < a → a ≤ (dlo : ℝ) / 10000 → (dhi : ℝ) / 10000 ≤ b →
          ((dhi - dlo : ℝ) / (dhi + dlo)) ^ 2 ≤ ((b - a) / (b + a)) ^ 2 := by
        intro a b ha0 ha1 hb1
        have hd_lt_r : (dlo : ℝ) / 10000 < (dhi : ℝ) / 10000 := by
          have : (dlo : ℝ) < dhi := by exact_mod_cast hd_lt
          linarith
        have hsum_r : (0 : ℝ) < (dhi : ℝ) + (dlo : ℝ) := by exact_mod_cast hsum_pos
        have hr1 : ((dhi - dlo : ℝ) / (dhi + dlo)) =
            ((dhi : ℝ) / 10000 - (dlo : ℝ) / 10000) / ((dhi : ℝ) / 10000 + (dlo : ℝ) / 10000) := by
          field_simp [hsum_r.ne']
        rw [hr1]
        apply pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      by_cases hlt : dxMax < dyMin
      · have hd1 : dlo = dxMax := if_pos hlt
        have hd2 : dhi = dyMin := if_pos hlt
        rw [hd1, hd2]
        have h1 := hratio_ge |x - u| |y - v| hdx_pos (hd1 ▸ hdx_hi) (hd2 ▸ hdy_lo)
        calc (((dyMin : ℝ) - dxMax) / (dyMin + dxMax)) ^ 2
            ≤ ((|y - v| - |x - u|) / (|y - v| + |x - u|)) ^ 2 := by simpa [hd1, hd2] using h1
          _ = ((|x - u| - |y - v|) / (|x - u| + |y - v|)) ^ 2 := by
            have : (|y - v| - |x - u|) / (|y - v| + |x - u|) = -((|x - u| - |y - v|) / (|x - u| + |y - v|)) := by
              ring
            rw [this, neg_sq]
      · have hgt : dyMax < dxMin := by omega
        have hd1 : dlo = dyMax := if_neg hlt
        have hd2 : dhi = dxMin := if_neg hlt
        rw [hd1, hd2]
        simpa [hd1, hd2] using hratio_ge |y - v| |x - u| hdy_pos (hd1 ▸ hdy_hi) (hd2 ▸ hdx_lo)
    exact le_trans hcert hmono

private def M_int : Idx → Idx → ℤ
  | (false, i, j), (false, i2, j2) => M1Int i.1 j.1 i2.1 j2.1
  | (true, i, j), (true, i2, j2) => M1Int i.1 j.1 i2.1 j2.1
  | (false, i, j), (true, l, k) => M12Int i.1 j.1 l.1 k.1
  | (true, l, k), (false, i, j) => M12Int i.1 j.1 l.1 k.1

private lemma M_int_nonneg (a b : Idx) : 0 ≤ M_int a b := by
  rcases a with ⟨p, i, j⟩
  rcases b with ⟨q, l, k⟩
  cases p <;> cases q <;> [exact M1Int_nonneg i j l k; exact M12Int_nonneg i j l k;
    exact M12Int_nonneg l k i j; exact M1Int_nonneg i j l k]

private lemma energyRat_ge_M_int {y u : ℝ → ℝ}
    (hym : Measurable y) (hum : Measurable u)
    (hy_mem : ∀ t, y t ∈ Icc (0 : ℝ) 1) (hu_mem : ∀ t, u t ∈ Icc (0 : ℝ) 1) :
    ∑ a : Idx, ∑ b : Idx, zVec y u a * zVec y u b * (M_int a b : ℝ) ≤
      400000000 * energyRat y u := by
  have hcont_alpha : Continuous alphaFn := by unfold alphaFn; fun_prop
  have hm_e1_y : Integrable (fun pr : ℝ × ℝ => e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2)) (lam0.prod lam0) := by
    refine (integrable_const (1 : ℝ)).mono ?_ (ae_of_all _ fun pr => ?_)
    · unfold e1Rat
      have hm1 : Measurable (fun pr : ℝ × ℝ => (alphaFn pr.1 - alphaFn pr.2)) :=
        (hcont_alpha.measurable.comp measurable_fst).sub (hcont_alpha.measurable.comp measurable_snd)
      have hm2 : Measurable (fun pr : ℝ × ℝ => (y pr.1 - y pr.2)) :=
        (hym.comp measurable_fst).sub (hym.comp measurable_snd)
      exact (Measurable.ite (hm1 (measurableSet_singleton 0)) measurable_const
        (((hm2.pow_const 2).div (hm1.pow_const 2)).div (measurable_const.add ((hm2.pow_const 2).div (hm1.pow_const 2))))).aestronglyMeasurable
    · rw [𝒪, abs_of_nonneg (e1Rat_bounds _ _ _ _).1, norm_one]
      exact (e1Rat_bounds _ _ _ _).2
  have hm_e1_u : Integrable (fun pr : ℝ × ℝ => e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2)) (lam0.prod lam0) := by
    refine (integrable_const (1 : ℝ)).mono ?_ (ae_of_all _ fun pr => ?_)
    · unfold e1Rat
      have hm1 : Measurable (fun pr : ℝ × ℝ => (alphaFn pr.1 - alphaFn pr.2)) :=
        (hcont_alpha.measurable.comp measurable_fst).sub (hcont_alpha.measurable.comp measurable_snd)
      have hm2 : Measurable (fun pr : ℝ × ℝ => (u pr.1 - u pr.2)) :=
        (hum.comp measurable_fst).sub (hum.comp measurable_snd)
      exact (Measurable.ite (hm1 (measurableSet_singleton 0)) measurable_const
        (((hm2.pow_const 2).div (hm1.pow_const 2)).div (measurable_const.add ((hm2.pow_const 2).div (hm1.pow_const 2))))).aestronglyMeasurable
    · rw [𝒪, abs_of_nonneg (e1Rat_bounds _ _ _ _).1, norm_one]
      exact (e1Rat_bounds _ _ _ _).2
  have hm_e12 : Integrable (fun pr : ℝ × ℝ => e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2)) (lam0.prod lam0) := by
    refine (integrable_const (1 : ℝ)).mono ?_ (ae_of_all _ fun pr => ?_)
    · unfold e12Rat
      have hm1 : Measurable (fun pr : ℝ × ℝ => |alphaFn pr.1 - u pr.2|) :=
        continuous_abs.measurable.comp ((hcont_alpha.measurable.comp measurable_fst).sub (hum.comp measurable_snd))
      have hm2 : Measurable (fun pr : ℝ × ℝ => |y pr.1 - alphaFn pr.2|) :=
        continuous_abs.measurable.comp ((hym.comp measurable_fst).sub (hcont_alpha.measurable.comp measurable_snd))
      exact (Measurable.ite ((hm1 (measurableSet_singleton 0)).union (hm2 (measurableSet_singleton 0))) measurable_const
        (((hm1.sub hm2).div (hm1.add hm2)).pow_const 2)).aestronglyMeasurable
    · rw [𝒪, abs_of_nonneg (e12Rat_bounds _ _ _ _).1, norm_one]
      exact (e12Rat_bounds _ _ _ _).2
  have hae_alpha_diff : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), alphaFn pr.1 ≠ alphaFn pr.2 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards with t₁
      exact (alphaFn_ne_const_ae (alphaFn t₁)).mono fun t₂ ht₂ => Ne.symm ht₂
    · exact (isClosed_eq (hcont_alpha.comp continuous_fst) (hcont_alpha.comp continuous_snd)).measurableSet.compl
  have hae_alpha_u : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), alphaFn pr.1 ≠ u pr.2 := by
    have hm_au : MeasurableSet {pr : ℝ × ℝ | alphaFn pr.2 ≠ u pr.1} := by
      have hm1 : Measurable (fun pr : ℝ × ℝ => (alphaFn pr.2, u pr.1)) :=
        (hcont_alpha.measurable.comp measurable_snd).prodMk (hum.comp measurable_fst)
      exact (hm1 isClosed_diagonal.measurableSet).compl
    have hs : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), alphaFn pr.2 ≠ u pr.1 := by
      rw [Measure.ae_prod_iff_ae_ae hm_au]
      filter_upwards with t₂
      exact alphaFn_ne_const_ae (u t₂)
    exact (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (lam0.prod lam0) (lam0.prod lam0)).quasiMeasurePreserving.ae hs
  have hae_y_alpha : ∀ᵐ pr : ℝ × ℝ ∂(lam0.prod lam0), y pr.1 ≠ alphaFn pr.2 := by
    have hm_ya : MeasurableSet {pr : ℝ × ℝ | y pr.1 ≠ alphaFn pr.2} := by
      have hm1 : Measurable (fun pr : ℝ × ℝ => (y pr.1, alphaFn pr.2)) :=
        (hym.comp measurable_fst).prodMk (hcont_alpha.measurable.comp measurable_snd)
      exact (hm1 isClosed_diagonal.measurableSet).compl
    rw [Measure.ae_prod_iff_ae_ae hm_ya]
    filter_upwards with t₁
    exact (alphaFn_ne_const_ae (y t₁)).mono fun t₂ ht₂ => Ne.symm ht₂
  have hterm_eq : ∀ (p q : Bool) (a b : Fin 14 × Fin 14),
      100000000 * ((lam0 (cell y u (p, a))).toReal * (lam0 (cell y u (q, b))).toReal *
        ((M_int (p, a) (q, b) : ℝ) / (100 * (getAt wxList a.1.1 : ℝ) * (getAt wxList b.1.1 : ℝ)))) =
      zVec y u (p, a) * zVec y u (q, b) * (M_int (p, a) (q, b) : ℝ) := by
    intro p q ⟨i, j⟩ ⟨i2, j2⟩
    have hwi : (getAt wxList i.1 : ℝ) ≠ 0 := by exact_mod_cast (wxList_pos i).ne'
    have hwi2 : (getAt wxList i2.1 : ℝ) ≠ 0 := by exact_mod_cast (wxList_pos i2).ne'
    dsimp [zVec]
    field_simp [hwi, hwi2]
    ring
  have h11 : ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
      zVec y u (false, a) * zVec y u (false, b) * (M_int (false, a) (false, b) : ℝ) ≤
      100000000 * ∫ pr : ℝ × ℝ, e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2) ∂(lam0.prod lam0) := by
    have hp := integral_prod_partition_ge
      (A := fun a => cell y u (false, a)) (B := fun b => cell y u (false, b))
      (fun a => measurableSet_cell hym hum (false, a))
      (fun b => measurableSet_cell hym hum (false, b))
      (cell_disjoint_side y u false) (cell_disjoint_side y u false)
      hm_e1_y (fun pr => (e1Rat_bounds _ _ _ _).1)
      (S := {pr : ℝ × ℝ | alphaFn pr.1 ≠ alphaFn pr.2}) hae_alpha_diff
      (c := fun a b => (M_int (false, a) (false, b) : ℝ) /
        (100 * (getAt wxList a.1.1 : ℝ) * (getAt wxList b.1.1 : ℝ)))
      (fun a b => div_nonneg (by exact_mod_cast M_int_nonneg (false, a) (false, b))
        (by have := (wxList_pos a.1).le; have := (wxList_pos b.1).le; positivity))
      (fun ⟨i, j⟩ ⟨i2, j2⟩ t₁ ht₁ t₂ ht₂ hne => by
        exact e1Rat_ge_M1Int (alphaFn_mem_bucket i ht₁.1) (alphaFn_mem_bucket i2 ht₂.1)
          (yBucket_bounds ht₁.2) (yBucket_bounds ht₂.2) hne)
    calc ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
          zVec y u (false, a) * zVec y u (false, b) * (M_int (false, a) (false, b) : ℝ)
        = ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
            100000000 * ((lam0 (cell y u (false, a))).toReal * (lam0 (cell y u (false, b))).toReal *
              ((M_int (false, a) (false, b) : ℝ) / (100 * (getAt wxList a.1.1 : ℝ) * (getAt wxList b.1.1 : ℝ)))) := by
          refine 𝒠 rfl fun a _ => 𝒠 rfl fun b _ => (hterm_eq false false a b).symm
      _ = 100000000 * ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
            (lam0 (cell y u (false, a))).toReal * (lam0 (cell y u (false, b))).toReal *
              ((M_int (false, a) (false, b) : ℝ) / (100 * (getAt wxList a.1.1 : ℝ) * (getAt wxList b.1.1 : ℝ))) := by
          simp_rw [← 𝒦]
      _ ≤ 100000000 * ∫ pr : ℝ × ℝ, e1Rat (alphaFn pr.1) (y pr.1) (alphaFn pr.2) (y pr.2) ∂(lam0.prod lam0) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
  have h22 : ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
      zVec y u (true, a) * zVec y u (true, b) * (M_int (true, a) (true, b) : ℝ) ≤
      100000000 * ∫ pr : ℝ × ℝ, e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2) ∂(lam0.prod lam0) := by
    have hp := integral_prod_partition_ge
      (A := fun a => cell y u (true, a)) (B := fun b => cell y u (true, b))
      (fun a => measurableSet_cell hym hum (true, a))
      (fun b => measurableSet_cell hym hum (true, b))
      (cell_disjoint_side y u true) (cell_disjoint_side y u true)
      hm_e1_u (fun pr => (e1Rat_bounds _ _ _ _).1)
      (S := {pr : ℝ × ℝ | alphaFn pr.1 ≠ alphaFn pr.2}) hae_alpha_diff
      (c := fun a b => (M_int (true, a) (true, b) : ℝ) /
        (100 * (getAt wxList a.1.1 : ℝ) * (getAt wxList b.1.1 : ℝ)))
      (fun a b => div_nonneg (by exact_mod_cast M_int_nonneg (true, a) (true, b))
        (by have := (wxList_pos a.1).le; have := (wxList_pos b.1).le; positivity))
      (fun ⟨i, j⟩ ⟨i2, j2⟩ t₁ ht₁ t₂ ht₂ hne => by
        exact e1Rat_ge_M1Int (alphaFn_mem_bucket i ht₁.1) (alphaFn_mem_bucket i2 ht₂.1)
          (yBucket_bounds ht₁.2) (yBucket_bounds ht₂.2) hne)
    calc ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
          zVec y u (true, a) * zVec y u (true, b) * (M_int (true, a) (true, b) : ℝ)
        = 100000000 * ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
            (lam0 (cell y u (true, a))).toReal * (lam0 (cell y u (true, b))).toReal *
              ((M_int (true, a) (true, b) : ℝ) / (100 * (getAt wxList a.1.1 : ℝ) * (getAt wxList b.1.1 : ℝ))) := by
          simp_rw [𝒦]; refine 𝒠 rfl fun a _ => 𝒠 rfl fun b _ => (hterm_eq true true a b).symm
      _ ≤ 100000000 * ∫ pr : ℝ × ℝ, e1Rat (alphaFn pr.1) (u pr.1) (alphaFn pr.2) (u pr.2) ∂(lam0.prod lam0) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
  have h12 : ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
      zVec y u (false, a) * zVec y u (true, b) * (M_int (false, a) (true, b) : ℝ) ≤
      100000000 * ∫ pr : ℝ × ℝ, e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2) ∂(lam0.prod lam0) := by
    have hp := integral_prod_partition_ge
      (A := fun a => cell y u (false, a)) (B := fun b => cell y u (true, b))
      (fun a => measurableSet_cell hym hum (false, a))
      (fun b => measurableSet_cell hym hum (true, b))
      (cell_disjoint_side y u false) (cell_disjoint_side y u true)
      hm_e12 (fun pr => (e12Rat_bounds _ _ _ _).1)
      (S := {pr : ℝ × ℝ | alphaFn pr.1 ≠ u pr.2 ∧ y pr.1 ≠ alphaFn pr.2})
      (hae_alpha_u.and hae_y_alpha)
      (c := fun a b => (M_int (false, a) (true, b) : ℝ) /
        (100 * (getAt wxList a.1.1 : ℝ) * (getAt wxList b.1.1 : ℝ)))
      (fun a b => div_nonneg (by exact_mod_cast M_int_nonneg (false, a) (true, b))
        (by have := (wxList_pos a.1).le; have := (wxList_pos b.1).le; positivity))
      (fun ⟨i, j⟩ ⟨l, k⟩ t₁ ht₁ t₂ ht₂ hne => by
        exact e12Rat_ge_M12Int (alphaFn_mem_bucket i ht₁.1) (yBucket_bounds ht₁.2)
          (yBucket_bounds ht₂.2) (alphaFn_mem_bucket l ht₂.1) hne.1 hne.2)
    calc ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
          zVec y u (false, a) * zVec y u (true, b) * (M_int (false, a) (true, b) : ℝ)
        = 100000000 * ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
            (lam0 (cell y u (false, a))).toReal * (lam0 (cell y u (true, b))).toReal *
              ((M_int (false, a) (true, b) : ℝ) / (100 * (getAt wxList a.1.1 : ℝ) * (getAt wxList b.1.1 : ℝ))) := by
          simp_rw [𝒦]; refine 𝒠 rfl fun a _ => 𝒠 rfl fun b _ => (hterm_eq false true a b).symm
      _ ≤ 100000000 * ∫ pr : ℝ × ℝ, e12Rat (alphaFn pr.1) (y pr.1) (u pr.2) (alphaFn pr.2) ∂(lam0.prod lam0) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
  have h21 : ∑ b : Fin 14 × Fin 14, ∑ a : Fin 14 × Fin 14,
      zVec y u (true, b) * zVec y u (false, a) * (M_int (true, b) (false, a) : ℝ) =
      ∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
        zVec y u (false, a) * zVec y u (true, b) * (M_int (false, a) (true, b) : ℝ) := by
    rw [𝓃]
    refine 𝒠 rfl fun ⟨i, j⟩ _ => 𝒠 rfl fun ⟨l, k⟩ _ => ?_
    have hm : M_int (true, (l, k)) (false, (i, j)) = M_int (false, (i, j)) (true, (l, k)) := rfl
    rw [hm]
    ring
  have hsplit : ∑ a : Idx, ∑ b : Idx, zVec y u a * zVec y u b * (M_int a b : ℝ) =
      (∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
        zVec y u (false, a) * zVec y u (false, b) * (M_int (false, a) (false, b) : ℝ)) +
      (∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
        zVec y u (false, a) * zVec y u (true, b) * (M_int (false, a) (true, b) : ℝ)) +
      (∑ b : Fin 14 × Fin 14, ∑ a : Fin 14 × Fin 14,
        zVec y u (true, b) * zVec y u (false, a) * (M_int (true, b) (false, a) : ℝ)) +
      (∑ a : Fin 14 × Fin 14, ∑ b : Fin 14 × Fin 14,
        zVec y u (true, a) * zVec y u (true, b) * (M_int (true, a) (true, b) : ℝ)) := by
    simp only [𝓙, 𝓍, 𝒩]
    ring
  unfold energyRat
  linarith

private def V0_g0 : List (List Int) := [
  [𝒜 16, 𝒜 22, 𝒜 2, 𝒝 67, 𝒝 89, 𝒝 96, 𝒝 47, 𝒜 82, 𝒝 60, 𝒝 17, 𝒜 6, 𝒝 17, 𝒝 13, 𝒝 79, 𝒝 9, 𝒝 206, 𝒜 720],
  [𝒝 27, 𝒝 7, 𝒝 14, 𝒜 15, 𝒜 60, 𝒝 80, 𝒝 116, 𝒜 72, 𝒜 44, 𝒜 29, 𝒝 42, 𝒜 53, 𝒝 5, 𝒜 25, 𝒝 24, 𝒝 164, 𝒜 746],
  [𝒝 0, 𝒝 30, 𝒜 52, 𝒜 55, 𝒜 1, 𝒜 37, 𝒝 14, 𝒜 63, 𝒜 155, 𝒜 45, 𝒝 65, 𝒝 43, 𝒜 4, 𝒜 4, 𝒝 30, 𝒝 108, 𝒜 727],
  [𝒜 10, 𝒜 5, 𝒝 7, 𝒜 6, 𝒝 27, 𝒜 103, 𝒜 30, 𝒝 71, 𝒜 104, 𝒜 13, 𝒝 68, 𝒝 30, 𝒝 4, 𝒝 150, 𝒜 8, 𝒝 126, 𝒜 697],
  [𝒜 11, 𝒜 18, 𝒝 14, 𝒜 2, 𝒝 7, 𝒜 71, 𝒜 39, 𝒝 64, 𝒜 26, 𝒝 5, 𝒜 21, 𝒝 61, 𝒝 15, 𝒝 99, 𝒜 70, 𝒝 215, 𝒜 670],
  [𝒝 23, 𝒜 33, 𝒝 10, 𝒝 6, 𝒜 23, 𝒝 4, 𝒜 41, 𝒝 47, 𝒝 77, 𝒝 49, 𝒜 44, 𝒝 67, 𝒜 24, 𝒝 76, 𝒝 41, 𝒝 261, 𝒜 662],
  [𝒜 13, 𝒝 48, 𝒝 14, 𝒝 17, 𝒜 29, 𝒝 55, 𝒜 41, 𝒝 20, 𝒝 158, 𝒝 32, 𝒜 70, 𝒝 74, 𝒝 97, 𝒝 72, 𝒝 101, 𝒝 273, 𝒜 659]
]
private def V0_g1 : List (List Int) := [
  [𝒜 5, 𝒜 4, 𝒜 5, 𝒜 62, 𝒜 80, 𝒝 48, 𝒜 161, 𝒝 49, 𝒝 89, 𝒝 19, 𝒜 45, 𝒜 104, 𝒝 9, 𝒜 118, 𝒜 9, 𝒜 89, 𝒜 150],
  [𝒜 16, 𝒜 10, 𝒜 16, 𝒜 25, 𝒝 60, 𝒝 24, 𝒜 118, 𝒝 45, 𝒝 31, 𝒜 6, 𝒜 27, 𝒜 185, 𝒝 3, 𝒜 196, 𝒜 0, 𝒜 158, 𝒜 150],
  [𝒝 11, 𝒝 0, 𝒝 7, 𝒝 46, 𝒝 74, 𝒜 13, 𝒜 102, 𝒝 18, 𝒝 19, 𝒜 8, 𝒜 7, 𝒜 148, 𝒜 2, 𝒜 218, 𝒜 6, 𝒜 204, 𝒜 144],
  [𝒝 1, 𝒝 7, 𝒝 21, 𝒝 65, 𝒜 52, 𝒜 31, 𝒜 16, 𝒝 6, 𝒜 1, 𝒜 9, 𝒜 9, 𝒜 196, 𝒜 9, 𝒜 168, 𝒜 8, 𝒜 204, 𝒜 137],
  [𝒝 4, 𝒝 6, 𝒜 5, 𝒝 50, 𝒜 56, 𝒜 1, 𝒝 30, 𝒝 17, 𝒜 27, 𝒜 14, 𝒜 21, 𝒜 206, 𝒜 4, 𝒜 193, 𝒜 29, 𝒜 163, 𝒜 141],
  [𝒜 16, 𝒝 16, 𝒝 1, 𝒜 5, 𝒝 7, 𝒝 9, 𝒝 77, 𝒜 12, 𝒜 37, 𝒝 2, 𝒝 1, 𝒜 231, 𝒜 20, 𝒜 199, 𝒝 8, 𝒜 142, 𝒜 145],
  [𝒜 0, 𝒜 16, 𝒝 12, 𝒜 59, 𝒝 34, 𝒝 1, 𝒝 89, 𝒜 49, 𝒜 30, 𝒜 24, 𝒝 13, 𝒜 262, 𝒝 23, 𝒜 207, 𝒝 27, 𝒜 139, 𝒜 143]
]
private def V0_g2 : List (List Int) := [
  [𝒝 33, 𝒝 32, 𝒜 27, 𝒝 18, 𝒝 42, 𝒜 89, 𝒝 79, 𝒝 192, 𝒝 121, 𝒝 64, 𝒜 69, 𝒝 40, 𝒜 15, 𝒜 76, 𝒝 40, 𝒜 198, 𝒜 76],
  [𝒜 9, 𝒜 15, 𝒝 20, 𝒜 14, 𝒝 1, 𝒜 21, 𝒝 115, 𝒝 138, 𝒝 71, 𝒝 38, 𝒜 10, 𝒝 69, 𝒜 29, 𝒜 135, 𝒝 39, 𝒜 290, 𝒜 48],
  [𝒜 34, 𝒜 14, 𝒝 22, 𝒜 5, 𝒜 20, 𝒝 7, 𝒝 53, 𝒝 62, 𝒝 56, 𝒝 34, 𝒝 9, 𝒝 174, 𝒜 44, 𝒜 157, 𝒝 42, 𝒜 350, 𝒜 28],
  [𝒜 10, 𝒜 21, 𝒜 10, 𝒝 4, 𝒜 44, 𝒝 52, 𝒝 26, 𝒜 3, 𝒝 30, 𝒝 11, 𝒝 10, 𝒝 190, 𝒜 40, 𝒜 153, 𝒝 39, 𝒜 365, 𝒜 30],
  [𝒝 11, 𝒜 1, 𝒜 42, 𝒝 16, 𝒜 3, 𝒝 63, 𝒜 11, 𝒜 39, 𝒜 22, 𝒜 10, 𝒝 14, 𝒝 184, 𝒜 34, 𝒜 189, 𝒝 27, 𝒜 351, 𝒜 37],
  [𝒝 1, 𝒝 28, 𝒝 5, 𝒜 4, 𝒝 14, 𝒝 7, 𝒜 52, 𝒜 68, 𝒜 55, 𝒜 27, 𝒝 48, 𝒝 186, 𝒜 52, 𝒜 199, 𝒝 49, 𝒜 342, 𝒜 36],
  [𝒝 17, 𝒝 3, 𝒝 37, 𝒜 4, 𝒝 38, 𝒜 18, 𝒜 58, 𝒜 66, 𝒜 72, 𝒜 37, 𝒝 80, 𝒝 209, 𝒜 22, 𝒜 215, 𝒝 61, 𝒜 345, 𝒜 33]
]
private def V0_g3 : List (List Int) := [
  [𝒝 2, 𝒝 14, 𝒝 35, 𝒝 13, 𝒜 10, 𝒜 127, 𝒜 7, 𝒜 198, 𝒜 2, 𝒝 0, 𝒜 229, 𝒝 26, 𝒜 0, 𝒝 79, 𝒝 25, 𝒜 164, 𝒝 0],
  [𝒜 1, 𝒜 25, 𝒜 5, 𝒝 24, 𝒜 27, 𝒜 27, 𝒝 6, 𝒜 149, 𝒜 6, 𝒜 9, 𝒜 181, 𝒜 16, 𝒜 3, 𝒝 155, 𝒝 6, 𝒜 235, 𝒝 48],
  [𝒝 3, 𝒝 0, 𝒜 34, 𝒜 0, 𝒝 15, 𝒝 42, 𝒜 18, 𝒜 66, 𝒝 35, 𝒝 8, 𝒜 89, 𝒜 26, 𝒜 11, 𝒝 259, 𝒝 3, 𝒜 277, 𝒝 81],
  [𝒝 5, 𝒝 9, 𝒝 5, 𝒜 23, 𝒝 24, 𝒝 81, 𝒝 1, 𝒜 14, 𝒝 30, 𝒝 6, 𝒜 15, 𝒜 46, 𝒜 9, 𝒝 350, 𝒝 4, 𝒜 301, 𝒝 88],
  [𝒝 9, 𝒝 22, 𝒝 5, 𝒜 11, 𝒝 25, 𝒝 44, 𝒝 3, 𝒝 17, 𝒝 5, 𝒝 1, 𝒝 47, 𝒜 50, 𝒜 9, 𝒝 376, 𝒜 5, 𝒜 311, 𝒝 92],
  [𝒝 4, 𝒜 3, 𝒝 10, 𝒝 0, 𝒜 9, 𝒜 6, 𝒝 7, 𝒝 57, 𝒜 9, 𝒜 12, 𝒝 81, 𝒜 54, 𝒜 23, 𝒝 385, 𝒝 11, 𝒜 320, 𝒝 98],
  [𝒜 18, 𝒜 4, 𝒝 1, 𝒝 11, 𝒜 24, 𝒜 33, 𝒜 5, 𝒝 68, 𝒜 31, 𝒜 14, 𝒝 90, 𝒜 61, 𝒜 5, 𝒝 406, 𝒝 20, 𝒜 330, 𝒝 103]
]
private def V0_g4 : List (List Int) := [
  [𝒜 22, 𝒜 12, 𝒜 8, 𝒝 29, 𝒜 26, 𝒜 57, 𝒜 24, 𝒜 98, 𝒝 50, 𝒝 110, 𝒝 335, 𝒜 23, 𝒜 10, 𝒜 1, 𝒜 177, 𝒝 85, 𝒝 108],
  [𝒝 37, 𝒝 11, 𝒝 9, 𝒝 32, 𝒜 7, 𝒝 10, 𝒜 10, 𝒜 52, 𝒝 55, 𝒝 99, 𝒝 196, 𝒜 34, 𝒜 4, 𝒜 20, 𝒜 255, 𝒝 92, 𝒝 154],
  [𝒝 5, 𝒝 16, 𝒝 2, 𝒜 16, 𝒝 15, 𝒝 15, 𝒝 1, 𝒜 16, 𝒝 52, 𝒝 43, 𝒝 50, 𝒝 7, 𝒝 27, 𝒜 40, 𝒜 345, 𝒝 115, 𝒝 189],
  [𝒜 5, 𝒝 13, 𝒝 54, 𝒜 43, 𝒝 18, 𝒝 11, 𝒝 26, 𝒜 12, 𝒝 26, 𝒝 13, 𝒜 18, 𝒝 32, 𝒝 62, 𝒜 27, 𝒜 416, 𝒝 147, 𝒝 204],
  [𝒜 3, 𝒝 3, 𝒝 11, 𝒜 25, 𝒝 10, 𝒝 6, 𝒝 3, 𝒝 1, 𝒜 8, 𝒜 18, 𝒜 63, 𝒝 31, 𝒝 76, 𝒜 35, 𝒜 461, 𝒝 164, 𝒝 215],
  [𝒝 0, 𝒜 16, 𝒜 24, 𝒝 5, 𝒜 8, 𝒜 4, 𝒝 11, 𝒝 27, 𝒜 23, 𝒜 20, 𝒜 87, 𝒝 36, 𝒝 82, 𝒜 35, 𝒜 482, 𝒝 168, 𝒝 225],
  [𝒜 10, 𝒝 0, 𝒜 33, 𝒝 35, 𝒜 3, 𝒝 8, 𝒝 10, 𝒝 29, 𝒜 43, 𝒜 33, 𝒜 98, 𝒝 39, 𝒝 93, 𝒜 35, 𝒜 500, 𝒝 175, 𝒝 229]
]
private def V0_g5 : List (List Int) := [
  [𝒜 12, 𝒝 1, 𝒝 9, 𝒝 42, 𝒝 14, 𝒝 46, 𝒝 11, 𝒝 55, 𝒜 42, 𝒜 320, 𝒝 43, 𝒝 24, 𝒜 48, 𝒝 13, 𝒝 40, 𝒝 153, 𝒝 165],
  [𝒝 17, 𝒝 15, 𝒝 27, 𝒝 15, 𝒜 29, 𝒝 1, 𝒜 31, 𝒝 65, 𝒝 17, 𝒜 252, 𝒝 22, 𝒝 5, 𝒜 104, 𝒜 5, 𝒝 70, 𝒝 183, 𝒝 201],
  [𝒜 9, 𝒝 1, 𝒜 26, 𝒜 23, 𝒜 7, 𝒜 16, 𝒜 0, 𝒝 22, 𝒝 0, 𝒜 93, 𝒝 4, 𝒝 0, 𝒜 201, 𝒜 12, 𝒝 121, 𝒝 212, 𝒝 235],
  [𝒝 22, 𝒜 34, 𝒝 5, 𝒜 8, 𝒝 2, 𝒜 14, 𝒜 2, 𝒜 16, 𝒝 3, 𝒜 14, 𝒜 1, 𝒜 4, 𝒜 264, 𝒜 9, 𝒝 150, 𝒝 251, 𝒝 254],
  [𝒝 22, 𝒜 17, 𝒜 6, 𝒝 9, 𝒝 9, 𝒝 8, 𝒜 0, 𝒜 2, 𝒜 0, 𝒝 55, 𝒜 13, 𝒜 10, 𝒜 307, 𝒜 18, 𝒝 165, 𝒝 276, 𝒝 271],
  [𝒜 4, 𝒝 17, 𝒜 8, 𝒝 0, 𝒝 8, 𝒝 3, 𝒝 7, 𝒜 20, 𝒝 6, 𝒝 95, 𝒜 29, 𝒜 9, 𝒜 342, 𝒜 21, 𝒝 178, 𝒝 291, 𝒝 279],
  [𝒜 39, 𝒝 26, 𝒝 13, 𝒜 4, 𝒝 9, 𝒝 9, 𝒝 10, 𝒜 24, 𝒝 13, 𝒝 91, 𝒜 34, 𝒜 9, 𝒜 365, 𝒜 24, 𝒝 184, 𝒝 298, 𝒝 281]
]
private def V0_g6 : List (List Int) := [
  [𝒜 10, 𝒜 5, 𝒝 30, 𝒝 28, 𝒜 0, 𝒝 89, 𝒜 22, 𝒝 91, 𝒜 241, 𝒝 143, 𝒜 50, 𝒝 12, 𝒝 126, 𝒝 1, 𝒝 122, 𝒝 92, 𝒝 191],
  [𝒝 23, 𝒝 9, 𝒝 15, 𝒝 4, 𝒜 2, 𝒝 33, 𝒜 27, 𝒝 66, 𝒜 154, 𝒝 139, 𝒜 48, 𝒝 2, 𝒝 167, 𝒜 14, 𝒝 162, 𝒝 111, 𝒝 214],
  [𝒝 4, 𝒜 13, 𝒜 20, 𝒜 6, 𝒜 15, 𝒜 31, 𝒝 16, 𝒝 39, 𝒜 59, 𝒝 49, 𝒜 9, 𝒝 12, 𝒝 190, 𝒜 15, 𝒝 202, 𝒝 117, 𝒝 234],
  [𝒜 24, 𝒝 16, 𝒜 13, 𝒝 32, 𝒜 8, 𝒜 27, 𝒝 5, 𝒜 22, 𝒜 1, 𝒝 24, 𝒝 18, 𝒝 6, 𝒝 254, 𝒜 20, 𝒝 234, 𝒝 137, 𝒝 248],
  [𝒜 7, 𝒝 20, 𝒜 10, 𝒝 11, 𝒝 2, 𝒜 8, 𝒝 7, 𝒜 16, 𝒝 40, 𝒜 16, 𝒝 18, 𝒝 5, 𝒝 291, 𝒜 30, 𝒝 267, 𝒝 158, 𝒝 263],
  [𝒝 11, 𝒜 11, 𝒜 8, 𝒜 21, 𝒝 6, 𝒜 10, 𝒝 10, 𝒜 37, 𝒝 75, 𝒜 38, 𝒝 26, 𝒝 2, 𝒝 320, 𝒜 34, 𝒝 287, 𝒝 169, 𝒝 269],
  [𝒝 0, 𝒜 17, 𝒝 19, 𝒜 22, 𝒝 22, 𝒜 1, 𝒝 9, 𝒜 51, 𝒝 94, 𝒜 48, 𝒝 38, 𝒜 0, 𝒝 335, 𝒜 38, 𝒝 293, 𝒝 175, 𝒝 269]
]
private def V0 : List (List Int) := V0_g0 ++ V0_g1 ++ V0_g2 ++ V0_g3 ++ V0_g4 ++ V0_g5 ++ V0_g6

private def V1_g0 : List (List Int) := [
  [𝒜 11, 𝒜 8, 𝒝 12, 𝒝 4, 𝒝 75, 𝒜 11, 𝒜 2, 𝒜 57, 𝒝 11, 𝒜 290, 𝒜 172, 𝒝 15, 𝒜 37, 𝒝 5, 𝒜 297, 𝒜 134, 𝒝 203, 𝒜 278],
  [𝒝 4, 𝒝 24, 𝒝 33, 𝒜 50, 𝒜 70, 𝒝 0, 𝒜 1, 𝒝 13, 𝒝 4, 𝒜 172, 𝒜 87, 𝒜 69, 𝒜 4, 𝒝 98, 𝒜 129, 𝒜 130, 𝒝 270, 𝒜 359],
  [𝒝 5, 𝒝 6, 𝒜 20, 𝒝 57, 𝒝 27, 𝒜 27, 𝒜 85, 𝒜 30, 𝒝 27, 𝒜 60, 𝒜 27, 𝒝 25, 𝒝 17, 𝒝 162, 𝒝 29, 𝒜 130, 𝒝 350, 𝒜 464],
  [𝒜 7, 𝒝 11, 𝒜 2, 𝒜 7, 𝒜 47, 𝒜 8, 𝒜 22, 𝒝 48, 𝒝 16, 𝒝 23, 𝒝 15, 𝒜 39, 𝒝 0, 𝒝 56, 𝒝 132, 𝒜 88, 𝒝 383, 𝒜 564],
  [𝒝 10, 𝒜 38, 𝒜 3, 𝒜 22, 𝒜 6, 𝒜 0, 𝒝 5, 𝒝 43, 𝒜 18, 𝒝 77, 𝒝 1, 𝒜 54, 𝒝 18, 𝒝 107, 𝒝 119, 𝒝 4, 𝒝 320, 𝒜 645],
  [𝒜 27, 𝒜 39, 𝒝 4, 𝒝 1, 𝒝 9, 𝒝 22, 𝒝 8, 𝒝 8, 𝒜 21, 𝒝 70, 𝒝 46, 𝒜 72, 𝒜 18, 𝒝 117, 𝒝 139, 𝒜 62, 𝒝 227, 𝒜 705],
  [𝒝 26, 𝒝 44, 𝒜 4, 𝒝 17, 𝒝 28, 𝒝 38, 𝒝 40, 𝒜 50, 𝒜 2, 𝒝 83, 𝒝 73, 𝒜 94, 𝒝 106, 𝒝 93, 𝒝 157, 𝒜 93, 𝒝 197, 𝒜 724]
]
private def V1_g1 : List (List Int) := [
  [𝒝 6, 𝒜 12, 𝒝 30, 𝒝 80, 𝒜 101, 𝒝 93, 𝒜 4, 𝒜 9, 𝒜 1, 𝒝 40, 𝒝 22, 𝒝 117, 𝒜 31, 𝒜 133, 𝒜 153, 𝒜 3, 𝒝 13, 𝒜 97],
  [𝒝 4, 𝒜 27, 𝒜 8, 𝒜 3, 𝒝 46, 𝒝 147, 𝒝 41, 𝒝 21, 𝒜 7, 𝒝 84, 𝒝 38, 𝒝 96, 𝒜 33, 𝒜 128, 𝒜 118, 𝒝 9, 𝒝 26, 𝒜 153],
  [𝒝 2, 𝒝 18, 𝒝 20, 𝒜 60, 𝒝 5, 𝒝 91, 𝒝 29, 𝒝 21, 𝒜 6, 𝒝 61, 𝒝 27, 𝒝 189, 𝒜 32, 𝒜 134, 𝒜 76, 𝒝 8, 𝒝 49, 𝒜 208],
  [𝒜 17, 𝒝 20, 𝒝 4, 𝒝 1, 𝒝 57, 𝒝 22, 𝒝 25, 𝒝 17, 𝒝 18, 𝒝 7, 𝒝 14, 𝒝 212, 𝒜 37, 𝒜 196, 𝒜 51, 𝒝 37, 𝒝 68, 𝒜 248],
  [𝒜 25, 𝒝 36, 𝒜 25, 𝒝 18, 𝒝 8, 𝒜 27, 𝒝 10, 𝒜 14, 𝒝 4, 𝒝 2, 𝒜 21, 𝒝 227, 𝒜 27, 𝒜 172, 𝒜 54, 𝒝 69, 𝒝 53, 𝒜 281],
  [𝒝 19, 𝒝 14, 𝒜 19, 𝒝 2, 𝒜 16, 𝒜 89, 𝒝 15, 𝒜 6, 𝒜 10, 𝒝 2, 𝒝 3, 𝒝 244, 𝒜 37, 𝒜 169, 𝒜 46, 𝒝 42, 𝒝 20, 𝒜 301],
  [𝒝 14, 𝒜 47, 𝒝 19, 𝒜 14, 𝒜 34, 𝒜 105, 𝒝 25, 𝒝 10, 𝒝 15, 𝒜 7, 𝒜 7, 𝒝 272, 𝒝 10, 𝒜 184, 𝒜 41, 𝒝 30, 𝒝 2, 𝒜 308]
]
private def V1_g2 : List (List Int) := [
  [𝒝 20, 𝒝 6, 𝒝 4, 𝒜 49, 𝒝 31, 𝒜 48, 𝒜 227, 𝒜 73, 𝒝 24, 𝒝 152, 𝒝 90, 𝒜 13, 𝒜 17, 𝒜 109, 𝒜 127, 𝒝 66, 𝒜 57, 𝒜 123],
  [𝒜 41, 𝒝 20, 𝒜 9, 𝒜 15, 𝒜 21, 𝒜 12, 𝒜 134, 𝒜 84, 𝒜 12, 𝒝 106, 𝒝 40, 𝒜 102, 𝒜 33, 𝒜 139, 𝒜 161, 𝒝 80, 𝒜 78, 𝒜 151],
  [𝒝 9, 𝒜 18, 𝒝 24, 𝒝 60, 𝒝 25, 𝒜 35, 𝒜 75, 𝒜 56, 𝒜 3, 𝒝 42, 𝒝 5, 𝒜 118, 𝒜 41, 𝒜 169, 𝒜 177, 𝒝 96, 𝒜 82, 𝒜 179],
  [𝒝 15, 𝒜 2, 𝒝 38, 𝒝 2, 𝒜 2, 𝒝 1, 𝒜 4, 𝒜 27, 𝒜 5, 𝒜 36, 𝒜 13, 𝒜 157, 𝒜 68, 𝒜 245, 𝒜 172, 𝒝 119, 𝒜 78, 𝒜 209],
  [𝒝 12, 𝒝 32, 𝒝 16, 𝒝 12, 𝒜 22, 𝒝 0, 𝒝 35, 𝒝 8, 𝒝 4, 𝒜 27, 𝒜 20, 𝒜 148, 𝒜 73, 𝒜 256, 𝒜 179, 𝒝 152, 𝒜 98, 𝒜 235],
  [𝒝 6, 𝒝 0, 𝒜 23, 𝒜 4, 𝒝 0, 𝒝 13, 𝒝 69, 𝒝 32, 𝒜 28, 𝒜 35, 𝒜 12, 𝒜 152, 𝒜 80, 𝒜 266, 𝒜 178, 𝒝 135, 𝒜 121, 𝒜 248],
  [𝒜 11, 𝒜 25, 𝒜 60, 𝒜 20, 𝒜 1, 𝒝 0, 𝒝 78, 𝒝 42, 𝒜 14, 𝒜 20, 𝒜 33, 𝒜 177, 𝒜 53, 𝒜 292, 𝒜 180, 𝒝 128, 𝒜 136, 𝒜 250]
]
private def V1_g3 : List (List Int) := [
  [𝒜 3, 𝒝 0, 𝒝 20, 𝒝 38, 𝒝 28, 𝒜 50, 𝒜 3, 𝒝 250, 𝒝 158, 𝒝 5, 𝒝 197, 𝒜 31, 𝒝 4, 𝒝 27, 𝒜 120, 𝒝 22, 𝒜 111, 𝒜 104],
  [𝒜 3, 𝒝 10, 𝒝 3, 𝒜 23, 𝒜 5, 𝒜 28, 𝒝 58, 𝒝 157, 𝒝 99, 𝒜 34, 𝒝 140, 𝒜 43, 𝒝 19, 𝒝 118, 𝒜 195, 𝒝 10, 𝒜 150, 𝒜 109],
  [𝒜 4, 𝒝 22, 𝒜 22, 𝒝 5, 𝒝 0, 𝒜 19, 𝒝 38, 𝒝 63, 𝒝 43, 𝒜 0, 𝒝 66, 𝒝 30, 𝒝 42, 𝒝 201, 𝒜 252, 𝒝 5, 𝒜 174, 𝒜 116],
  [𝒝 8, 𝒝 6, 𝒝 13, 𝒜 22, 𝒝 0, 𝒝 28, 𝒝 29, 𝒜 11, 𝒜 4, 𝒝 13, 𝒝 14, 𝒝 33, 𝒝 45, 𝒝 227, 𝒜 298, 𝒝 26, 𝒜 197, 𝒜 136],
  [𝒜 3, 𝒜 8, 𝒝 19, 𝒜 14, 𝒝 15, 𝒝 13, 𝒝 4, 𝒜 49, 𝒜 30, 𝒝 20, 𝒜 9, 𝒝 37, 𝒝 52, 𝒝 260, 𝒜 339, 𝒝 55, 𝒜 232, 𝒜 153],
  [𝒝 6, 𝒜 7, 𝒜 7, 𝒝 7, 𝒜 13, 𝒝 5, 𝒜 6, 𝒜 58, 𝒜 37, 𝒝 37, 𝒜 30, 𝒝 42, 𝒝 48, 𝒝 268, 𝒜 351, 𝒝 51, 𝒜 258, 𝒜 162],
  [𝒜 2, 𝒜 6, 𝒜 25, 𝒝 21, 𝒜 17, 𝒜 0, 𝒜 8, 𝒜 45, 𝒜 62, 𝒝 57, 𝒜 25, 𝒝 45, 𝒝 75, 𝒝 276, 𝒜 366, 𝒝 51, 𝒜 276, 𝒜 160]
]
private def V1_g4 : List (List Int) := [
  [𝒝 10, 𝒝 19, 𝒝 37, 𝒝 23, 𝒝 48, 𝒜 24, 𝒝 61, 𝒝 122, 𝒜 60, 𝒝 234, 𝒜 277, 𝒜 33, 𝒝 11, 𝒜 12, 𝒜 54, 𝒜 206, 𝒜 16, 𝒝 17],
  [𝒜 4, 𝒝 1, 𝒝 3, 𝒜 18, 𝒜 26, 𝒜 61, 𝒝 39, 𝒝 57, 𝒜 25, 𝒝 151, 𝒜 183, 𝒜 35, 𝒜 1, 𝒜 12, 𝒜 78, 𝒜 300, 𝒜 21, 𝒝 37],
  [𝒜 0, 𝒜 14, 𝒜 50, 𝒜 3, 𝒜 12, 𝒜 20, 𝒝 10, 𝒝 21, 𝒜 5, 𝒝 73, 𝒜 51, 𝒜 13, 𝒜 32, 𝒜 38, 𝒜 70, 𝒜 409, 𝒜 12, 𝒝 44],
  [𝒜 33, 𝒝 22, 𝒜 4, 𝒝 9, 𝒜 22, 𝒝 24, 𝒜 8, 𝒜 19, 𝒝 9, 𝒝 17, 𝒝 13, 𝒜 6, 𝒜 64, 𝒜 66, 𝒜 81, 𝒜 480, 𝒜 20, 𝒝 48],
  [𝒜 11, 𝒝 18, 𝒝 13, 𝒝 10, 𝒝 0, 𝒝 4, 𝒜 17, 𝒜 25, 𝒝 26, 𝒜 14, 𝒝 71, 𝒜 4, 𝒜 77, 𝒜 72, 𝒜 97, 𝒜 522, 𝒜 42, 𝒝 55],
  [𝒝 1, 𝒜 6, 𝒝 13, 𝒜 0, 𝒝 3, 𝒝 4, 𝒜 6, 𝒜 18, 𝒝 9, 𝒜 30, 𝒝 112, 𝒜 3, 𝒜 78, 𝒜 74, 𝒜 101, 𝒜 552, 𝒜 54, 𝒝 62],
  [𝒝 42, 𝒜 29, 𝒜 14, 𝒜 13, 𝒝 15, 𝒝 14, 𝒜 14, 𝒜 20, 𝒝 13, 𝒜 34, 𝒝 94, 𝒜 3, 𝒜 80, 𝒜 79, 𝒜 99, 𝒜 575, 𝒜 62, 𝒝 67]
]
private def V1_g5 : List (List Int) := [
  [𝒜 17, 𝒝 9, 𝒝 31, 𝒜 10, 𝒝 25, 𝒜 36, 𝒝 80, 𝒜 12, 𝒜 296, 𝒝 12, 𝒝 177, 𝒜 15, 𝒝 31, 𝒜 20, 𝒜 75, 𝒜 11, 𝒝 213, 𝒝 109],
  [𝒝 5, 𝒜 2, 𝒝 3, 𝒝 17, 𝒜 1, 𝒜 61, 𝒝 33, 𝒝 9, 𝒜 240, 𝒜 17, 𝒝 124, 𝒜 20, 𝒝 82, 𝒜 18, 𝒜 102, 𝒜 18, 𝒝 260, 𝒝 144],
  [𝒜 2, 𝒜 10, 𝒜 35, 𝒝 16, 𝒜 7, 𝒝 8, 𝒝 29, 𝒝 5, 𝒜 89, 𝒜 9, 𝒝 48, 𝒜 8, 𝒝 174, 𝒜 39, 𝒜 134, 𝒝 3, 𝒝 318, 𝒝 168],
  [𝒝 23, 𝒝 23, 𝒜 7, 𝒜 8, 𝒜 6, 𝒝 9, 𝒜 8, 𝒝 3, 𝒜 8, 𝒝 5, 𝒝 22, 𝒝 0, 𝒝 237, 𝒜 64, 𝒜 163, 𝒝 14, 𝒝 349, 𝒝 192],
  [𝒝 27, 𝒝 5, 𝒝 1, 𝒜 11, 𝒝 3, 𝒝 4, 𝒜 2, 𝒝 11, 𝒝 59, 𝒝 25, 𝒜 9, 𝒜 7, 𝒝 280, 𝒜 77, 𝒜 185, 𝒝 11, 𝒝 363, 𝒝 213],
  [𝒜 10, 𝒜 11, 𝒝 1, 𝒝 1, 𝒜 5, 𝒝 7, 𝒜 19, 𝒝 12, 𝒝 81, 𝒝 31, 𝒜 20, 𝒜 13, 𝒝 316, 𝒜 86, 𝒜 197, 𝒝 11, 𝒝 375, 𝒝 226],
  [𝒜 25, 𝒜 12, 𝒝 4, 𝒝 0, 𝒝 5, 𝒝 19, 𝒜 40, 𝒝 26, 𝒝 102, 𝒝 21, 𝒜 30, 𝒜 12, 𝒝 337, 𝒜 91, 𝒜 202, 𝒝 14, 𝒝 377, 𝒝 231]
]
private def V1_g6 : List (List Int) := [
  [𝒜 5, 𝒝 1, 𝒝 19, 𝒝 4, 𝒜 3, 𝒜 37, 𝒝 170, 𝒜 195, 𝒝 151, 𝒝 106, 𝒝 74, 𝒜 39, 𝒜 107, 𝒝 35, 𝒜 56, 𝒝 42, 𝒝 215, 𝒝 104],
  [𝒜 3, 𝒝 4, 𝒜 13, 𝒜 5, 𝒝 3, 𝒜 45, 𝒝 107, 𝒜 127, 𝒝 144, 𝒝 68, 𝒝 33, 𝒜 31, 𝒜 152, 𝒝 57, 𝒜 76, 𝒝 50, 𝒝 253, 𝒝 129],
  [𝒝 27, 𝒝 9, 𝒜 16, 𝒝 13, 𝒝 10, 𝒝 5, 𝒝 48, 𝒜 46, 𝒝 45, 𝒝 21, 𝒝 8, 𝒜 7, 𝒜 189, 𝒝 61, 𝒜 102, 𝒝 69, 𝒝 280, 𝒝 152],
  [𝒜 10, 𝒜 29, 𝒝 30, 𝒜 8, 𝒝 6, 𝒝 1, 𝒜 10, 𝒝 7, 𝒝 27, 𝒝 25, 𝒜 6, 𝒝 5, 𝒜 253, 𝒝 64, 𝒜 120, 𝒝 84, 𝒝 302, 𝒝 167],
  [𝒜 13, 𝒜 15, 𝒝 11, 𝒜 7, 𝒝 3, 𝒜 7, 𝒜 32, 𝒝 58, 𝒝 1, 𝒝 30, 𝒜 9, 𝒝 10, 𝒜 293, 𝒝 73, 𝒜 136, 𝒝 93, 𝒝 322, 𝒝 184],
  [𝒜 0, 𝒝 6, 𝒜 14, 𝒝 3, 𝒜 3, 𝒝 9, 𝒜 48, 𝒝 73, 𝒜 44, 𝒝 15, 𝒜 2, 𝒝 14, 𝒜 322, 𝒝 79, 𝒜 146, 𝒝 103, 𝒝 337, 𝒝 198],
  [𝒝 19, 𝒝 23, 𝒜 25, 𝒝 3, 𝒜 11, 𝒝 32, 𝒜 63, 𝒝 82, 𝒜 42, 𝒝 7, 𝒜 23, 𝒝 19, 𝒜 339, 𝒝 84, 𝒜 147, 𝒝 105, 𝒝 339, 𝒝 203]
]
private def V1 : List (List Int) := V1_g0 ++ V1_g1 ++ V1_g2 ++ V1_g3 ++ V1_g4 ++ V1_g5 ++ V1_g6

private def V2_g0 : List (List Int) := [
  [𝒝 13, 𝒜 14, 𝒜 12, 𝒝 7, 𝒝 54, 𝒝 30, 𝒝 106, 𝒜 95, 𝒜 20, 𝒝 3, 𝒝 37, 𝒝 3, 𝒝 138, 𝒜 119, 𝒝 134, 𝒜 176],
  [𝒜 7, 𝒝 5, 𝒝 1, 𝒜 5, 𝒜 36, 𝒝 4, 𝒝 32, 𝒜 79, 𝒜 26, 𝒝 178, 𝒝 49, 𝒜 9, 𝒝 180, 𝒜 128, 𝒝 100, 𝒜 123],
  [𝒜 0, 𝒝 19, 𝒜 0, 𝒝 6, 𝒜 7, 𝒜 34, 𝒜 66, 𝒝 75, 𝒝 28, 𝒝 159, 𝒜 124, 𝒜 15, 𝒝 119, 𝒜 126, 𝒝 94, 𝒜 134],
  [𝒜 15, 𝒝 11, 𝒝 7, 𝒝 2, 𝒝 42, 𝒜 21, 𝒜 74, 𝒝 16, 𝒝 8, 𝒜 56, 𝒜 155, 𝒜 4, 𝒝 66, 𝒜 104, 𝒝 86, 𝒜 172],
  [𝒜 21, 𝒜 2, 𝒝 10, 𝒜 16, 𝒜 9, 𝒝 19, 𝒝 14, 𝒜 12, 𝒝 4, 𝒜 154, 𝒜 154, 𝒝 2, 𝒝 28, 𝒜 57, 𝒝 54, 𝒜 178],
  [𝒜 0, 𝒝 0, 𝒜 25, 𝒝 0, 𝒜 61, 𝒝 69, 𝒝 34, 𝒜 23, 𝒝 6, 𝒜 140, 𝒜 117, 𝒜 2, 𝒝 30, 𝒜 34, 𝒝 26, 𝒜 122],
  [𝒝 36, 𝒝 2, 𝒜 12, 𝒝 9, 𝒜 21, 𝒝 34, 𝒝 29, 𝒝 3, 𝒜 55, 𝒜 43, 𝒜 46, 𝒜 11, 𝒝 16, 𝒜 6, 𝒝 10, 𝒜 40]
]
private def V2_g1 : List (List Int) := [
  [𝒜 6, 𝒜 28, 𝒝 14, 𝒜 14, 𝒜 55, 𝒝 66, 𝒝 67, 𝒝 182, 𝒝 48, 𝒝 1, 𝒝 103, 𝒝 4, 𝒜 58, 𝒝 11, 𝒝 3, 𝒜 28],
  [𝒜 22, 𝒝 3, 𝒜 3, 𝒜 10, 𝒝 46, 𝒝 51, 𝒜 10, 𝒝 137, 𝒝 50, 𝒜 45, 𝒝 127, 𝒝 6, 𝒜 40, 𝒝 3, 𝒝 19, 𝒜 30],
  [𝒝 0, 𝒝 19, 𝒜 21, 𝒝 29, 𝒝 62, 𝒝 7, 𝒜 40, 𝒝 43, 𝒝 20, 𝒜 103, 𝒝 126, 𝒝 6, 𝒜 0, 𝒜 14, 𝒝 40, 𝒜 41],
  [𝒝 15, 𝒜 0, 𝒜 5, 𝒝 2, 𝒝 5, 𝒜 47, 𝒜 35, 𝒜 40, 𝒜 33, 𝒜 94, 𝒝 166, 𝒝 1, 𝒜 15, 𝒜 32, 𝒝 38, 𝒜 56],
  [𝒝 2, 𝒝 3, 𝒝 11, 𝒜 20, 𝒜 57, 𝒜 65, 𝒜 9, 𝒜 52, 𝒜 43, 𝒜 37, 𝒝 165, 𝒝 3, 𝒜 9, 𝒝 0, 𝒝 21, 𝒜 68],
  [𝒜 18, 𝒝 2, 𝒝 1, 𝒝 4, 𝒜 80, 𝒜 43, 𝒝 10, 𝒜 52, 𝒜 29, 𝒜 2, 𝒝 132, 𝒝 4, 𝒜 11, 𝒜 8, 𝒜 5, 𝒜 51],
  [𝒜 7, 𝒝 7, 𝒜 0, 𝒝 10, 𝒜 25, 𝒜 15, 𝒝 10, 𝒜 14, 𝒜 27, 𝒝 0, 𝒝 43, 𝒜 13, 𝒜 0, 𝒜 2, 𝒜 5, 𝒜 17]
]
private def V2_g2 : List (List Int) := [
  [𝒜 31, 𝒝 17, 𝒜 13, 𝒜 33, 𝒝 19, 𝒝 75, 𝒜 109, 𝒜 99, 𝒜 22, 𝒝 57, 𝒝 28, 𝒝 2, 𝒜 200, 𝒝 144, 𝒜 99, 𝒝 37],
  [𝒜 0, 𝒝 12, 𝒝 11, 𝒜 3, 𝒝 31, 𝒝 43, 𝒝 14, 𝒜 85, 𝒜 23, 𝒝 44, 𝒜 53, 𝒝 5, 𝒜 240, 𝒝 116, 𝒜 71, 𝒝 4],
  [𝒝 7, 𝒜 13, 𝒝 0, 𝒜 16, 𝒝 26, 𝒝 30, 𝒝 70, 𝒜 43, 𝒜 15, 𝒜 2, 𝒜 45, 𝒝 3, 𝒜 207, 𝒝 66, 𝒜 32, 𝒜 11],
  [𝒝 7, 𝒜 24, 𝒝 6, 𝒝 15, 𝒜 30, 𝒜 10, 𝒝 59, 𝒝 7, 𝒝 10, 𝒝 51, 𝒜 49, 𝒝 4, 𝒜 201, 𝒝 45, 𝒜 17, 𝒜 25],
  [𝒝 13, 𝒜 17, 𝒜 6, 𝒝 22, 𝒜 41, 𝒜 38, 𝒝 17, 𝒝 50, 𝒝 21, 𝒝 96, 𝒜 48, 𝒜 0, 𝒜 147, 𝒝 63, 𝒜 22, 𝒜 32],
  [𝒝 11, 𝒝 34, 𝒜 24, 𝒝 19, 𝒜 28, 𝒜 50, 𝒜 5, 𝒝 64, 𝒝 17, 𝒝 78, 𝒜 32, 𝒜 0, 𝒜 105, 𝒝 41, 𝒜 48, 𝒜 25],
  [𝒝 12, 𝒝 15, 𝒜 0, 𝒝 5, 𝒜 15, 𝒜 19, 𝒜 14, 𝒝 24, 𝒜 3, 𝒝 30, 𝒜 21, 𝒜 19, 𝒜 45, 𝒝 16, 𝒜 23, 𝒜 1]
]
private def V2_g3 : List (List Int) := [
  [𝒜 8, 𝒝 12, 𝒜 25, 𝒝 42, 𝒝 70, 𝒜 132, 𝒝 62, 𝒝 7, 𝒝 6, 𝒜 66, 𝒜 27, 𝒝 6, 𝒝 40, 𝒝 260, 𝒜 266, 𝒝 173],
  [𝒜 3, 𝒜 9, 𝒝 20, 𝒜 4, 𝒜 21, 𝒜 12, 𝒝 39, 𝒜 8, 𝒝 1, 𝒜 16, 𝒜 78, 𝒜 2, 𝒝 155, 𝒝 281, 𝒜 264, 𝒝 137],
  [𝒜 3, 𝒝 13, 𝒝 1, 𝒜 17, 𝒜 52, 𝒝 63, 𝒝 32, 𝒝 6, 𝒝 0, 𝒜 4, 𝒝 14, 𝒜 3, 𝒝 191, 𝒝 257, 𝒜 212, 𝒝 95],
  [𝒜 1, 𝒝 27, 𝒜 13, 𝒜 25, 𝒜 30, 𝒝 53, 𝒜 0, 𝒝 2, 𝒜 5, 𝒝 50, 𝒝 26, 𝒜 2, 𝒝 140, 𝒝 188, 𝒜 148, 𝒝 50],
  [𝒝 6, 𝒜 25, 𝒜 9, 𝒝 7, 𝒝 39, 𝒝 49, 𝒜 77, 𝒝 5, 𝒝 2, 𝒝 64, 𝒝 34, 𝒜 7, 𝒝 113, 𝒝 143, 𝒜 109, 𝒝 20],
  [𝒝 24, 𝒜 52, 𝒝 13, 𝒝 1, 𝒝 65, 𝒝 21, 𝒜 79, 𝒜 6, 𝒜 2, 𝒝 32, 𝒝 13, 𝒜 4, 𝒝 72, 𝒝 80, 𝒜 98, 𝒝 18],
  [𝒝 11, 𝒜 23, 𝒝 10, 𝒝 1, 𝒝 21, 𝒝 6, 𝒜 34, 𝒜 3, 𝒝 1, 𝒝 5, 𝒝 2, 𝒜 10, 𝒝 26, 𝒝 22, 𝒜 33, 𝒝 7]
]
private def V2_g4 : List (List Int) := [
  [𝒝 33, 𝒝 28, 𝒝 70, 𝒝 48, 𝒜 63, 𝒝 37, 𝒜 76, 𝒜 15, 𝒝 0, 𝒜 81, 𝒜 12, 𝒜 4, 𝒜 19, 𝒜 189, 𝒜 143, 𝒝 356],
  [𝒜 30, 𝒜 36, 𝒜 46, 𝒜 11, 𝒜 41, 𝒜 17, 𝒜 29, 𝒜 16, 𝒝 4, 𝒜 15, 𝒜 44, 𝒜 2, 𝒜 1, 𝒜 279, 𝒜 151, 𝒝 358],
  [𝒝 12, 𝒜 23, 𝒜 41, 𝒝 23, 𝒝 7, 𝒝 18, 𝒝 9, 𝒜 6, 𝒜 5, 𝒝 25, 𝒝 16, 𝒝 8, 𝒝 14, 𝒜 290, 𝒜 136, 𝒝 326],
  [𝒜 10, 𝒝 24, 𝒜 3, 𝒜 11, 𝒝 33, 𝒝 16, 𝒝 60, 𝒜 1, 𝒝 4, 𝒝 43, 𝒝 14, 𝒝 8, 𝒜 5, 𝒜 233, 𝒜 98, 𝒝 248],
  [𝒜 17, 𝒝 25, 𝒝 29, 𝒜 39, 𝒝 69, 𝒝 1, 𝒝 61, 𝒝 20, 𝒝 9, 𝒝 30, 𝒝 8, 𝒝 6, 𝒝 18, 𝒜 165, 𝒜 67, 𝒝 168],
  [𝒝 10, 𝒝 9, 𝒝 35, 𝒜 59, 𝒝 45, 𝒜 8, 𝒝 59, 𝒝 11, 𝒜 0, 𝒝 11, 𝒜 5, 𝒝 4, 𝒝 3, 𝒜 110, 𝒜 39, 𝒝 104],
  [𝒜 0, 𝒜 1, 𝒝 10, 𝒜 25, 𝒝 16, 𝒜 1, 𝒝 25, 𝒝 3, 𝒜 2, 𝒝 2, 𝒜 2, 𝒝 0, 𝒜 1, 𝒜 27, 𝒜 8, 𝒝 30]
]
private def V2_g5 : List (List Int) := [
  [𝒝 32, 𝒝 14, 𝒜 46, 𝒜 109, 𝒜 11, 𝒜 20, 𝒜 30, 𝒝 58, 𝒜 110, 𝒜 34, 𝒜 40, 𝒜 20, 𝒜 3, 𝒝 107, 𝒝 283, 𝒝 267],
  [𝒜 46, 𝒜 28, 𝒝 19, 𝒝 16, 𝒜 23, 𝒜 25, 𝒜 15, 𝒜 1, 𝒜 41, 𝒜 12, 𝒜 34, 𝒜 64, 𝒝 14, 𝒝 137, 𝒝 340, 𝒝 277],
  [𝒝 11, 𝒜 13, 𝒝 30, 𝒝 3, 𝒝 16, 𝒜 24, 𝒝 14, 𝒜 14, 𝒝 6, 𝒝 18, 𝒝 7, 𝒜 95, 𝒝 23, 𝒝 129, 𝒝 337, 𝒝 265],
  [𝒝 9, 𝒝 16, 𝒝 14, 𝒝 30, 𝒝 15, 𝒝 27, 𝒝 24, 𝒜 17, 𝒝 50, 𝒝 17, 𝒝 5, 𝒜 79, 𝒝 5, 𝒝 111, 𝒝 286, 𝒝 216],
  [𝒜 12, 𝒝 11, 𝒜 20, 𝒝 48, 𝒝 9, 𝒝 53, 𝒝 25, 𝒜 19, 𝒝 58, 𝒝 8, 𝒝 12, 𝒜 64, 𝒝 12, 𝒝 77, 𝒝 219, 𝒝 147],
  [𝒝 2, 𝒝 24, 𝒜 33, 𝒝 47, 𝒜 4, 𝒝 42, 𝒝 15, 𝒜 12, 𝒝 44, 𝒝 4, 𝒝 12, 𝒜 42, 𝒝 12, 𝒝 32, 𝒝 127, 𝒝 80],
  [𝒜 3, 𝒝 13, 𝒜 17, 𝒝 20, 𝒜 0, 𝒝 17, 𝒝 4, 𝒜 5, 𝒝 11, 𝒝 0, 𝒝 4, 𝒜 15, 𝒝 2, 𝒝 8, 𝒝 38, 𝒝 25]
]
private def V2_g6 : List (List Int) := [
  [𝒝 37, 𝒜 6, 𝒜 15, 𝒜 34, 𝒜 14, 𝒜 7, 𝒜 13, 𝒜 68, 𝒝 225, 𝒜 14, 𝒝 1, 𝒝 158, 𝒝 3, 𝒝 39, 𝒝 82, 𝒝 64],
  [𝒜 16, 𝒝 3, 𝒜 5, 𝒜 19, 𝒜 24, 𝒜 25, 𝒜 7, 𝒜 35, 𝒝 113, 𝒜 8, 𝒜 1, 𝒝 247, 𝒝 11, 𝒝 42, 𝒝 96, 𝒝 68],
  [𝒜 22, 𝒜 1, 𝒝 24, 𝒜 2, 𝒝 5, 𝒜 9, 𝒜 4, 𝒝 7, 𝒝 0, 𝒝 11, 𝒝 2, 𝒝 327, 𝒝 20, 𝒝 30, 𝒝 86, 𝒝 58],
  [𝒝 22, 𝒝 8, 𝒝 5, 𝒝 25, 𝒝 12, 𝒝 13, 𝒝 10, 𝒝 25, 𝒜 81, 𝒝 15, 𝒜 8, 𝒝 267, 𝒝 10, 𝒝 30, 𝒝 82, 𝒝 57],
  [𝒝 3, 𝒜 4, 𝒜 19, 𝒝 44, 𝒝 11, 𝒝 29, 𝒝 14, 𝒝 24, 𝒜 115, 𝒝 12, 𝒜 13, 𝒝 210, 𝒝 7, 𝒝 22, 𝒝 59, 𝒝 42],
  [𝒜 4, 𝒝 2, 𝒝 3, 𝒝 25, 𝒜 0, 𝒝 33, 𝒜 0, 𝒝 18, 𝒜 88, 𝒝 9, 𝒜 8, 𝒝 132, 𝒝 0, 𝒝 12, 𝒝 39, 𝒝 23],
  [𝒜 3, 𝒝 3, 𝒜 1, 𝒝 2, 𝒜 0, 𝒝 12, 𝒜 5, 𝒝 7, 𝒜 32, 𝒝 2, 𝒜 3, 𝒝 46, 𝒜 1, 𝒝 3, 𝒝 14, 𝒝 9]
]
private def V2 : List (List Int) := V2_g0 ++ V2_g1 ++ V2_g2 ++ V2_g3 ++ V2_g4 ++ V2_g5 ++ V2_g6

private def V3_g0 : List (List Int) := [
  [𝒜 20, 𝒝 6, 𝒝 12, 𝒜 3, 𝒜 4, 𝒜 6, 𝒝 4, 𝒜 37, 𝒜 156, 𝒜 13, 𝒜 58, 𝒜 11, 𝒜 128, 𝒝 208, 𝒝 192, 𝒝 187, 𝒝 639],
  [𝒝 26, 𝒝 16, 𝒝 20, 𝒝 1, 𝒜 17, 𝒜 0, 𝒝 30, 𝒜 14, 𝒝 0, 𝒝 7, 𝒝 95, 𝒜 8, 𝒜 124, 𝒝 127, 𝒝 97, 𝒝 110, 𝒝 676],
  [𝒜 13, 𝒜 40, 𝒜 57, 𝒝 2, 𝒜 14, 𝒝 24, 𝒝 19, 𝒝 47, 𝒜 20, 𝒜 18, 𝒝 38, 𝒜 1, 𝒜 104, 𝒝 78, 𝒝 32, 𝒝 39, 𝒝 576],
  [𝒝 17, 𝒜 0, 𝒝 21, 𝒝 21, 𝒝 41, 𝒜 2, 𝒝 17, 𝒜 15, 𝒝 47, 𝒝 18, 𝒝 98, 𝒝 0, 𝒜 68, 𝒝 31, 𝒜 8, 𝒜 23, 𝒝 438],
  [𝒜 16, 𝒝 43, 𝒝 21, 𝒜 7, 𝒝 13, 𝒜 15, 𝒜 30, 𝒝 46, 𝒝 80, 𝒝 4, 𝒝 94, 𝒝 1, 𝒜 52, 𝒝 40, 𝒝 10, 𝒜 44, 𝒝 313],
  [𝒜 5, 𝒜 9, 𝒝 12, 𝒜 1, 𝒝 11, 𝒜 14, 𝒜 106, 𝒝 34, 𝒝 51, 𝒝 2, 𝒝 78, 𝒜 2, 𝒜 42, 𝒝 37, 𝒝 43, 𝒜 24, 𝒝 189],
  [𝒝 40, 𝒜 25, 𝒜 4, 𝒝 9, 𝒝 5, 𝒝 0, 𝒜 60, 𝒝 19, 𝒝 11, 𝒝 61, 𝒝 26, 𝒜 11, 𝒜 15, 𝒝 1, 𝒝 16, 𝒜 4, 𝒝 59]
]
private def V3_g1 : List (List Int) := [
  [𝒜 1, 𝒜 30, 𝒜 15, 𝒝 8, 𝒝 42, 𝒝 29, 𝒝 31, 𝒜 74, 𝒝 213, 𝒝 31, 𝒜 93, 𝒝 5, 𝒝 71, 𝒝 43, 𝒝 65, 𝒝 70, 𝒝 347],
  [𝒜 17, 𝒝 25, 𝒜 11, 𝒜 26, 𝒜 42, 𝒜 26, 𝒜 33, 𝒜 17, 𝒝 134, 𝒝 18, 𝒜 147, 𝒝 10, 𝒝 97, 𝒝 12, 𝒝 43, 𝒝 52, 𝒝 326],
  [𝒝 18, 𝒜 11, 𝒝 52, 𝒝 7, 𝒜 46, 𝒜 29, 𝒜 29, 𝒝 10, 𝒝 26, 𝒝 5, 𝒜 178, 𝒝 2, 𝒝 89, 𝒜 24, 𝒝 24, 𝒝 21, 𝒝 256],
  [𝒝 7, 𝒝 16, 𝒜 35, 𝒜 5, 𝒜 3, 𝒜 6, 𝒜 15, 𝒝 6, 𝒜 36, 𝒜 21, 𝒜 197, 𝒝 4, 𝒝 39, 𝒜 38, 𝒜 19, 𝒜 18, 𝒝 185],
  [𝒝 7, 𝒜 16, 𝒝 1, 𝒝 33, 𝒝 29, 𝒜 1, 𝒝 3, 𝒝 7, 𝒜 69, 𝒜 20, 𝒜 175, 𝒝 2, 𝒝 33, 𝒜 14, 𝒜 16, 𝒜 33, 𝒝 130],
  [𝒝 0, 𝒜 3, 𝒝 29, 𝒜 14, 𝒝 47, 𝒝 41, 𝒝 30, 𝒜 6, 𝒜 65, 𝒜 6, 𝒜 126, 𝒜 6, 𝒝 24, 𝒜 12, 𝒝 11, 𝒜 27, 𝒝 79],
  [𝒜 8, 𝒝 15, 𝒝 13, 𝒜 5, 𝒝 19, 𝒝 26, 𝒝 12, 𝒝 2, 𝒜 18, 𝒝 16, 𝒜 44, 𝒜 17, 𝒝 9, 𝒜 8, 𝒝 6, 𝒜 12, 𝒝 23]
]
private def V3_g2 : List (List Int) := [
  [𝒝 7, 𝒝 29, 𝒜 45, 𝒝 10, 𝒝 20, 𝒝 19, 𝒜 11, 𝒝 186, 𝒜 11, 𝒜 34, 𝒝 41, 𝒝 9, 𝒝 184, 𝒜 81, 𝒜 17, 𝒝 48, 𝒝 306],
  [𝒝 22, 𝒜 6, 𝒝 33, 𝒝 18, 𝒝 41, 𝒜 13, 𝒜 32, 𝒝 44, 𝒜 49, 𝒜 15, 𝒝 30, 𝒝 15, 𝒝 283, 𝒜 87, 𝒜 14, 𝒝 54, 𝒝 274],
  [𝒜 15, 𝒜 3, 𝒜 11, 𝒜 35, 𝒜 5, 𝒝 5, 𝒝 0, 𝒜 33, 𝒜 61, 𝒜 6, 𝒝 74, 𝒝 19, 𝒝 287, 𝒜 77, 𝒜 8, 𝒝 52, 𝒝 242],
  [𝒜 15, 𝒜 19, 𝒝 21, 𝒜 16, 𝒜 34, 𝒝 18, 𝒝 27, 𝒜 51, 𝒜 20, 𝒝 14, 𝒝 83, 𝒝 13, 𝒝 196, 𝒜 82, 𝒜 30, 𝒝 19, 𝒝 185],
  [𝒝 8, 𝒜 5, 𝒝 2, 𝒜 4, 𝒜 33, 𝒝 7, 𝒝 45, 𝒜 72, 𝒜 5, 𝒝 22, 𝒝 84, 𝒝 12, 𝒝 147, 𝒜 54, 𝒜 35, 𝒜 23, 𝒝 120],
  [𝒜 13, 𝒝 19, 𝒜 14, 𝒝 28, 𝒜 3, 𝒜 27, 𝒝 47, 𝒜 71, 𝒝 17, 𝒝 21, 𝒝 59, 𝒝 9, 𝒝 108, 𝒜 55, 𝒜 12, 𝒜 22, 𝒝 65],
  [𝒜 9, 𝒝 2, 𝒜 2, 𝒝 24, 𝒜 5, 𝒜 13, 𝒝 12, 𝒜 21, 𝒝 0, 𝒝 15, 𝒝 30, 𝒜 12, 𝒝 49, 𝒜 25, 𝒜 5, 𝒜 10, 𝒝 16]
]
private def V3_g3 : List (List Int) := [
  [𝒝 26, 𝒝 14, 𝒜 22, 𝒜 5, 𝒜 20, 𝒜 37, 𝒜 83, 𝒜 123, 𝒜 62, 𝒝 33, 𝒝 39, 𝒜 6, 𝒜 77, 𝒜 275, 𝒜 195, 𝒜 51, 𝒝 225],
  [𝒜 17, 𝒝 31, 𝒜 2, 𝒜 12, 𝒝 38, 𝒝 5, 𝒝 0, 𝒜 48, 𝒜 11, 𝒝 5, 𝒜 53, 𝒜 5, 𝒜 109, 𝒜 337, 𝒜 203, 𝒜 22, 𝒝 212],
  [𝒝 6, 𝒜 24, 𝒝 3, 𝒝 45, 𝒝 26, 𝒝 22, 𝒝 50, 𝒝 1, 𝒝 12, 𝒜 1, 𝒝 10, 𝒜 5, 𝒜 81, 𝒜 337, 𝒜 173, 𝒝 0, 𝒝 200],
  [𝒜 7, 𝒝 0, 𝒝 24, 𝒜 9, 𝒜 5, 𝒝 10, 𝒝 15, 𝒝 52, 𝒝 33, 𝒜 15, 𝒜 14, 𝒜 7, 𝒜 97, 𝒜 290, 𝒜 157, 𝒜 13, 𝒝 158],
  [𝒜 26, 𝒜 13, 𝒝 1, 𝒜 16, 𝒜 39, 𝒝 6, 𝒝 4, 𝒝 71, 𝒝 14, 𝒜 16, 𝒜 12, 𝒜 2, 𝒜 72, 𝒜 175, 𝒜 114, 𝒜 36, 𝒝 109],
  [𝒜 2, 𝒜 34, 𝒝 17, 𝒜 6, 𝒜 69, 𝒜 10, 𝒝 8, 𝒝 79, 𝒝 5, 𝒜 19, 𝒜 3, 𝒝 0, 𝒜 49, 𝒜 119, 𝒜 59, 𝒜 45, 𝒝 49],
  [𝒝 6, 𝒜 11, 𝒝 4, 𝒜 2, 𝒜 28, 𝒜 2, 𝒝 3, 𝒝 37, 𝒝 1, 𝒜 10, 𝒜 0, 𝒜 9, 𝒜 15, 𝒜 35, 𝒜 18, 𝒜 16, 𝒝 15]
]
private def V3_g4 : List (List Int) := [
  [𝒝 29, 𝒜 8, 𝒝 1, 𝒜 91, 𝒝 42, 𝒜 50, 𝒝 75, 𝒝 34, 𝒝 8, 𝒜 4, 𝒜 0, 𝒝 2, 𝒜 15, 𝒝 134, 𝒜 225, 𝒜 323, 𝒝 140],
  [𝒝 6, 𝒝 42, 𝒜 11, 𝒝 38, 𝒜 30, 𝒝 23, 𝒝 27, 𝒜 0, 𝒜 1, 𝒝 7, 𝒜 42, 𝒝 5, 𝒝 28, 𝒝 193, 𝒜 263, 𝒜 332, 𝒝 132],
  [𝒜 22, 𝒜 4, 𝒝 18, 𝒝 39, 𝒜 4, 𝒜 8, 𝒝 11, 𝒝 18, 𝒜 8, 𝒜 8, 𝒝 13, 𝒜 5, 𝒝 40, 𝒝 189, 𝒜 260, 𝒜 307, 𝒝 122],
  [𝒜 3, 𝒜 10, 𝒝 14, 𝒝 22, 𝒜 9, 𝒜 3, 𝒜 56, 𝒜 5, 𝒝 0, 𝒝 3, 𝒜 9, 𝒜 6, 𝒝 21, 𝒝 151, 𝒜 210, 𝒜 253, 𝒝 97],
  [𝒜 14, 𝒜 25, 𝒜 15, 𝒜 12, 𝒝 8, 𝒝 35, 𝒜 60, 𝒜 36, 𝒜 22, 𝒝 5, 𝒝 8, 𝒜 5, 𝒝 19, 𝒝 115, 𝒜 139, 𝒜 192, 𝒝 66],
  [𝒜 9, 𝒜 24, 𝒜 14, 𝒜 12, 𝒝 11, 𝒝 29, 𝒜 29, 𝒜 50, 𝒜 14, 𝒝 12, 𝒝 7, 𝒜 11, 𝒜 2, 𝒝 65, 𝒜 87, 𝒜 122, 𝒝 34],
  [𝒜 2, 𝒜 1, 𝒜 6, 𝒜 5, 𝒝 5, 𝒝 11, 𝒜 9, 𝒜 11, 𝒜 4, 𝒝 6, 𝒝 3, 𝒜 4, 𝒝 5, 𝒝 23, 𝒜 28, 𝒜 40, 𝒝 11]
]
private def V3_g5 : List (List Int) := [
  [𝒝 28, 𝒝 23, 𝒝 17, 𝒜 11, 𝒜 38, 𝒝 116, 𝒜 0, 𝒜 30, 𝒝 20, 𝒜 111, 𝒝 17, 𝒝 17, 𝒜 11, 𝒜 82, 𝒝 252, 𝒜 303, 𝒝 59],
  [𝒝 13, 𝒜 12, 𝒜 33, 𝒝 0, 𝒜 6, 𝒜 26, 𝒜 0, 𝒜 17, 𝒜 3, 𝒜 36, 𝒜 17, 𝒝 63, 𝒜 2, 𝒜 112, 𝒝 307, 𝒜 323, 𝒝 53],
  [𝒜 26, 𝒜 2, 𝒝 8, 𝒝 4, 𝒝 34, 𝒝 1, 𝒜 42, 𝒝 8, 𝒜 1, 𝒝 15, 𝒝 17, 𝒝 95, 𝒜 0, 𝒜 117, 𝒝 292, 𝒜 314, 𝒝 46],
  [𝒜 9, 𝒜 2, 𝒝 18, 𝒜 6, 𝒝 23, 𝒜 31, 𝒜 6, 𝒝 11, 𝒜 21, 𝒝 46, 𝒝 1, 𝒝 78, 𝒜 6, 𝒜 94, 𝒝 246, 𝒜 266, 𝒝 35],
  [𝒜 8, 𝒝 3, 𝒜 11, 𝒝 17, 𝒜 2, 𝒜 43, 𝒝 47, 𝒝 11, 𝒜 10, 𝒝 48, 𝒜 0, 𝒝 63, 𝒜 5, 𝒜 62, 𝒝 191, 𝒜 194, 𝒝 26],
  [𝒝 0, 𝒜 4, 𝒜 1, 𝒝 26, 𝒜 30, 𝒜 41, 𝒝 52, 𝒝 10, 𝒜 10, 𝒝 31, 𝒜 5, 𝒝 43, 𝒜 8, 𝒜 29, 𝒝 112, 𝒜 109, 𝒝 15],
  [𝒝 16, 𝒜 5, 𝒜 5, 𝒝 3, 𝒜 8, 𝒜 14, 𝒝 12, 𝒝 3, 𝒜 0, 𝒝 16, 𝒜 2, 𝒝 15, 𝒜 3, 𝒜 10, 𝒝 34, 𝒜 33, 𝒝 5]
]
private def V3_g6 : List (List Int) := [
  [𝒜 11, 𝒝 3, 𝒝 12, 𝒜 15, 𝒜 9, 𝒝 39, 𝒝 18, 𝒝 50, 𝒜 28, 𝒝 232, 𝒜 12, 𝒜 155, 𝒝 9, 𝒜 28, 𝒝 76, 𝒜 72, 𝒝 16],
  [𝒝 22, 𝒝 10, 𝒜 12, 𝒝 3, 𝒜 11, 𝒝 10, 𝒝 9, 𝒝 10, 𝒜 6, 𝒝 121, 𝒜 18, 𝒜 246, 𝒝 16, 𝒜 34, 𝒝 88, 𝒜 80, 𝒝 11],
  [𝒝 7, 𝒜 5, 𝒜 12, 𝒝 8, 𝒝 7, 𝒜 6, 𝒜 24, 𝒝 1, 𝒝 2, 𝒝 2, 𝒝 5, 𝒜 327, 𝒝 20, 𝒜 28, 𝒝 74, 𝒜 70, 𝒝 10],
  [𝒜 33, 𝒝 0, 𝒝 13, 𝒜 0, 𝒝 9, 𝒜 16, 𝒜 1, 𝒜 13, 𝒝 8, 𝒜 81, 𝒝 12, 𝒜 266, 𝒝 15, 𝒜 26, 𝒝 71, 𝒜 69, 𝒝 8],
  [𝒜 9, 𝒜 4, 𝒝 2, 𝒝 3, 𝒝 6, 𝒜 29, 𝒝 20, 𝒜 16, 𝒝 7, 𝒜 124, 𝒝 14, 𝒜 208, 𝒝 15, 𝒜 16, 𝒝 55, 𝒜 52, 𝒝 6],
  [𝒝 17, 𝒝 0, 𝒝 1, 𝒜 0, 𝒝 0, 𝒜 23, 𝒝 14, 𝒜 10, 𝒝 12, 𝒜 98, 𝒝 9, 𝒜 128, 𝒝 15, 𝒜 9, 𝒝 31, 𝒜 28, 𝒝 3],
  [𝒝 18, 𝒜 1, 𝒝 3, 𝒜 1, 𝒝 0, 𝒜 9, 𝒝 6, 𝒜 0, 𝒝 7, 𝒜 32, 𝒝 3, 𝒜 44, 𝒝 7, 𝒜 2, 𝒝 9, 𝒜 8, 𝒝 0]
]
private def V3 : List (List Int) := V3_g0 ++ V3_g1 ++ V3_g2 ++ V3_g3 ++ V3_g4 ++ V3_g5 ++ V3_g6

private def V4top_g0 : List (List Int) := [
  [𝒝 23, 𝒝 8, 𝒝 4, 𝒜 14, 𝒝 13, 𝒝 7, 𝒜 54, 𝒜 20, 𝒜 31, 𝒝 57, 𝒜 4, 𝒜 99, 𝒝 63, 𝒝 13, 𝒜 63, 𝒜 47, 𝒜 18, 𝒜 37, 𝒜 86, 𝒜 99, 𝒝 9, 𝒜 19, 𝒜 157, 𝒜 22, 𝒜 3, 𝒜 8, 𝒝 208, 𝒜 150, 𝒝 61, 𝒝 306, 𝒜 64, 𝒝 6, 𝒝 115, 𝒜 208],
  [𝒜 11, 𝒜 16, 𝒝 1, 𝒝 9, 𝒜 20, 𝒜 35, 𝒝 29, 𝒝 55, 𝒝 57, 𝒝 31, 𝒝 15, 𝒝 4, 𝒝 52, 𝒝 127, 𝒜 61, 𝒝 115, 𝒜 75, 𝒜 47, 𝒝 15, 𝒜 1, 𝒜 13, 𝒜 4, 𝒜 171, 𝒝 121, 𝒝 9, 𝒝 4, 𝒝 219, 𝒜 110, 𝒜 79, 𝒝 336, 𝒜 155, 𝒜 20, 𝒝 134, 𝒜 111],
  [𝒝 29, 𝒜 10, 𝒝 25, 𝒜 19, 𝒝 19, 𝒝 24, 𝒜 16, 𝒝 2, 𝒝 0, 𝒝 2, 𝒝 101, 𝒝 39, 𝒝 0, 𝒝 4, 𝒜 26, 𝒝 6, 𝒜 112, 𝒜 66, 𝒝 99, 𝒝 86, 𝒜 24, 𝒝 0, 𝒜 140, 𝒝 9, 𝒝 4, 𝒜 14, 𝒝 139, 𝒜 35, 𝒜 129, 𝒝 282, 𝒜 214, 𝒜 59, 𝒝 176, 𝒜 18],
  [𝒜 5, 𝒜 8, 𝒜 20, 𝒝 29, 𝒜 22, 𝒝 19, 𝒝 12, 𝒝 14, 𝒜 5, 𝒜 18, 𝒜 5, 𝒜 1, 𝒜 4, 𝒜 61, 𝒝 26, 𝒜 13, 𝒜 21, 𝒜 21, 𝒝 60, 𝒝 193, 𝒜 54, 𝒝 41, 𝒜 100, 𝒝 39, 𝒝 7, 𝒜 16, 𝒝 106, 𝒜 58, 𝒝 59, 𝒝 195, 𝒜 136, 𝒜 74, 𝒝 213, 𝒝 50],
  [𝒝 4, 𝒜 3, 𝒜 22, 𝒝 11, 𝒝 8, 𝒜 7, 𝒜 26, 𝒝 1, 𝒝 6, 𝒜 12, 𝒜 98, 𝒜 16, 𝒝 1, 𝒜 63, 𝒝 23, 𝒜 22, 𝒝 45, 𝒜 6, 𝒝 41, 𝒝 212, 𝒝 27, 𝒝 1, 𝒜 89, 𝒝 20, 𝒜 0, 𝒜 4, 𝒝 99, 𝒜 58, 𝒝 1, 𝒝 199, 𝒝 21, 𝒝 36, 𝒝 194, 𝒝 67],
  [𝒜 9, 𝒝 11, 𝒝 36, 𝒜 12, 𝒝 19, 𝒜 20, 𝒝 5, 𝒜 13, 𝒝 17, 𝒜 11, 𝒜 119, 𝒜 19, 𝒜 8, 𝒜 57, 𝒝 8, 𝒜 33, 𝒝 54, 𝒜 17, 𝒝 25, 𝒝 160, 𝒝 20, 𝒜 52, 𝒜 68, 𝒝 19, 𝒜 11, 𝒜 6, 𝒝 81, 𝒜 63, 𝒝 28, 𝒝 105, 𝒜 55, 𝒝 128, 𝒝 115, 𝒝 45],
  [𝒜 3, 𝒝 9, 𝒝 18, 𝒜 38, 𝒜 25, 𝒝 7, 𝒝 22, 𝒝 0, 𝒝 14, 𝒝 6, 𝒜 39, 𝒜 15, 𝒝 4, 𝒜 16, 𝒝 2, 𝒜 13, 𝒝 26, 𝒜 10, 𝒝 4, 𝒝 62, 𝒝 14, 𝒜 37, 𝒜 27, 𝒝 1, 𝒝 105, 𝒜 6, 𝒝 18, 𝒜 25, 𝒝 13, 𝒝 30, 𝒜 22, 𝒝 49, 𝒝 37, 𝒝 15]
]
private def V4top_g1 : List (List Int) := [
  [𝒝 36, 𝒝 9, 𝒝 24, 𝒜 1, 𝒜 22, 𝒝 15, 𝒝 12, 𝒝 24, 𝒝 50, 𝒜 39, 𝒜 34, 𝒝 90, 𝒜 71, 𝒝 88, 𝒝 223, 𝒜 26, 𝒝 78, 𝒝 96, 𝒝 77, 𝒜 74, 𝒝 11, 𝒜 15, 𝒝 92, 𝒜 40, 𝒜 3, 𝒜 7, 𝒝 58, 𝒜 86, 𝒝 65, 𝒝 194, 𝒜 18, 𝒝 5, 𝒝 11, 𝒜 50],
  [𝒜 11, 𝒝 11, 𝒜 3, 𝒜 28, 𝒝 58, 𝒝 11, 𝒜 35, 𝒜 16, 𝒜 31, 𝒝 30, 𝒜 37, 𝒝 57, 𝒜 66, 𝒜 36, 𝒝 142, 𝒝 1, 𝒝 99, 𝒝 136, 𝒝 68, 𝒜 107, 𝒝 10, 𝒜 1, 𝒝 59, 𝒝 54, 𝒝 5, 𝒜 15, 𝒝 63, 𝒜 65, 𝒜 9, 𝒝 183, 𝒜 60, 𝒜 4, 𝒝 14, 𝒜 8],
  [𝒜 15, 𝒜 13, 𝒜 2, 𝒝 21, 𝒜 25, 𝒜 40, 𝒝 24, 𝒜 0, 𝒜 23, 𝒝 72, 𝒜 7, 𝒝 13, 𝒜 16, 𝒜 70, 𝒝 66, 𝒜 22, 𝒝 117, 𝒝 154, 𝒝 74, 𝒜 164, 𝒝 5, 𝒜 20, 𝒝 49, 𝒜 40, 𝒜 3, 𝒜 10, 𝒝 36, 𝒜 55, 𝒜 37, 𝒝 133, 𝒜 75, 𝒜 20, 𝒝 36, 𝒝 18],
  [𝒜 1, 𝒜 14, 𝒝 8, 𝒝 5, 𝒝 1, 𝒜 7, 𝒜 16, 𝒝 22, 𝒝 14, 𝒝 18, 𝒝 17, 𝒜 51, 𝒝 19, 𝒜 19, 𝒜 45, 𝒜 3, 𝒝 128, 𝒝 153, 𝒝 30, 𝒜 192, 𝒜 0, 𝒜 2, 𝒝 37, 𝒜 18, 𝒜 3, 𝒜 5, 𝒝 37, 𝒜 38, 𝒝 35, 𝒝 88, 𝒜 47, 𝒜 28, 𝒝 57, 𝒝 37],
  [𝒜 10, 𝒝 10, 𝒜 4, 𝒜 14, 𝒜 8, 𝒝 4, 𝒝 5, 𝒝 5, 𝒝 19, 𝒜 65, 𝒝 50, 𝒜 63, 𝒝 32, 𝒝 26, 𝒜 85, 𝒜 9, 𝒝 102, 𝒝 121, 𝒝 21, 𝒜 180, 𝒝 30, 𝒜 2, 𝒝 33, 𝒜 13, 𝒜 1, 𝒜 2, 𝒝 15, 𝒜 21, 𝒝 10, 𝒝 81, 𝒝 14, 𝒝 15, 𝒝 56, 𝒝 38],
  [𝒝 12, 𝒝 15, 𝒜 16, 𝒝 29, 𝒜 2, 𝒝 19, 𝒝 9, 𝒜 3, 𝒝 24, 𝒜 65, 𝒝 63, 𝒜 50, 𝒝 57, 𝒝 63, 𝒜 74, 𝒝 15, 𝒝 73, 𝒝 79, 𝒝 21, 𝒜 128, 𝒝 15, 𝒜 45, 𝒝 27, 𝒜 10, 𝒜 7, 𝒝 7, 𝒝 5, 𝒜 17, 𝒝 22, 𝒝 37, 𝒜 12, 𝒝 47, 𝒝 33, 𝒝 23],
  [𝒝 9, 𝒝 2, 𝒜 12, 𝒝 38, 𝒝 19, 𝒝 8, 𝒝 3, 𝒜 3, 𝒝 1, 𝒜 34, 𝒝 24, 𝒜 18, 𝒝 17, 𝒝 23, 𝒜 20, 𝒝 13, 𝒝 31, 𝒝 26, 𝒝 3, 𝒜 43, 𝒝 7, 𝒜 17, 𝒝 5, 𝒜 6, 𝒝 41, 𝒜 0, 𝒜 2, 𝒜 3, 𝒝 9, 𝒝 10, 𝒜 5, 𝒝 18, 𝒝 11, 𝒝 8]
]
private def V4top_g2 : List (List Int) := [
  [𝒝 13, 𝒝 19, 𝒝 6, 𝒜 12, 𝒝 9, 𝒝 28, 𝒝 3, 𝒝 32, 𝒜 6, 𝒜 26, 𝒝 8, 𝒝 100, 𝒜 44, 𝒜 97, 𝒜 218, 𝒜 32, 𝒝 17, 𝒝 18, 𝒝 37, 𝒝 64, 𝒜 12, 𝒝 30, 𝒝 300, 𝒜 63, 𝒜 5, 𝒜 19, 𝒜 135, 𝒜 36, 𝒝 97, 𝒝 175, 𝒜 6, 𝒝 8, 𝒜 31, 𝒜 5],
  [𝒜 26, 𝒜 21, 𝒜 3, 𝒜 8, 𝒜 16, 𝒜 27, 𝒝 30, 𝒜 15, 𝒝 13, 𝒜 30, 𝒜 12, 𝒜 25, 𝒝 13, 𝒜 64, 𝒜 92, 𝒝 24, 𝒜 11, 𝒜 23, 𝒜 18, 𝒝 95, 𝒜 8, 𝒝 37, 𝒝 384, 𝒜 28, 𝒜 0, 𝒜 8, 𝒜 95, 𝒜 49, 𝒝 47, 𝒝 188, 𝒜 40, 𝒜 1, 𝒜 22, 𝒝 24],
  [𝒝 0, 𝒝 20, 𝒜 7, 𝒝 18, 𝒝 14, 𝒝 9, 𝒜 21, 𝒜 6, 𝒝 4, 𝒝 48, 𝒜 6, 𝒜 80, 𝒝 42, 𝒜 3, 𝒜 4, 𝒜 19, 𝒜 22, 𝒜 54, 𝒜 72, 𝒝 63, 𝒜 7, 𝒝 29, 𝒝 319, 𝒜 86, 𝒜 5, 𝒜 5, 𝒜 37, 𝒜 59, 𝒝 13, 𝒝 177, 𝒜 59, 𝒜 10, 𝒜 1, 𝒝 49],
  [𝒝 18, 𝒝 9, 𝒝 8, 𝒜 1, 𝒜 1, 𝒜 22, 𝒜 22, 𝒝 4, 𝒝 42, 𝒝 25, 𝒜 4, 𝒜 17, 𝒝 39, 𝒝 83, 𝒝 59, 𝒝 10, 𝒜 49, 𝒜 69, 𝒜 91, 𝒝 39, 𝒜 2, 𝒝 26, 𝒝 246, 𝒜 53, 𝒜 2, 𝒜 5, 𝒜 31, 𝒜 48, 𝒝 52, 𝒝 129, 𝒜 39, 𝒜 17, 𝒝 18, 𝒝 56],
  [𝒜 12, 𝒝 6, 𝒝 32, 𝒜 7, 𝒝 5, 𝒝 2, 𝒜 20, 𝒝 5, 𝒝 6, 𝒝 5, 𝒝 48, 𝒝 33, 𝒝 17, 𝒝 122, 𝒝 85, 𝒝 16, 𝒜 54, 𝒜 67, 𝒜 60, 𝒝 54, 𝒝 0, 𝒝 30, 𝒝 192, 𝒜 36, 𝒜 1, 𝒜 9, 𝒜 46, 𝒜 17, 𝒝 27, 𝒝 86, 𝒝 8, 𝒝 12, 𝒝 21, 𝒝 41],
  [𝒝 2, 𝒜 11, 𝒜 41, 𝒜 2, 𝒝 10, 𝒝 20, 𝒜 36, 𝒝 4, 𝒜 46, 𝒜 26, 𝒝 56, 𝒝 49, 𝒜 6, 𝒝 88, 𝒝 87, 𝒝 14, 𝒜 42, 𝒜 46, 𝒜 41, 𝒝 34, 𝒜 3, 𝒝 2, 𝒝 147, 𝒜 24, 𝒜 3, 𝒜 1, 𝒜 52, 𝒜 5, 𝒝 33, 𝒝 51, 𝒜 9, 𝒝 32, 𝒝 13, 𝒝 25],
  [𝒜 3, 𝒜 2, 𝒜 21, 𝒜 1, 𝒜 1, 𝒜 5, 𝒜 21, 𝒝 2, 𝒜 16, 𝒜 17, 𝒝 16, 𝒝 14, 𝒜 3, 𝒝 26, 𝒝 32, 𝒝 10, 𝒜 23, 𝒜 34, 𝒜 12, 𝒝 12, 𝒜 1, 𝒝 1, 𝒝 63, 𝒜 13, 𝒝 25, 𝒜 3, 𝒜 25, 𝒝 3, 𝒝 15, 𝒝 12, 𝒜 2, 𝒝 13, 𝒝 5, 𝒝 8]
]
private def V4top_g3 : List (List Int) := [
  [𝒝 5, 𝒝 25, 𝒝 17, 𝒜 3, 𝒜 18, 𝒜 42, 𝒜 4, 𝒜 5, 𝒜 83, 𝒜 3, 𝒝 59, 𝒜 169, 𝒝 78, 𝒜 13, 𝒝 139, 𝒜 14, 𝒜 1, 𝒜 8, 𝒝 1, 𝒝 46, 𝒝 0, 𝒜 0, 𝒜 58, 𝒝 10, 𝒝 2, 𝒜 46, 𝒜 444, 𝒝 173, 𝒝 131, 𝒝 62, 𝒝 32, 𝒝 10, 𝒜 68, 𝒝 24],
  [𝒜 28, 𝒜 18, 𝒜 7, 𝒜 9, 𝒜 7, 𝒝 1, 𝒜 24, 𝒝 25, 𝒝 32, 𝒜 73, 𝒜 13, 𝒜 33, 𝒝 19, 𝒜 23, 𝒝 46, 𝒝 24, 𝒝 1, 𝒝 0, 𝒝 6, 𝒝 22, 𝒝 8, 𝒜 8, 𝒜 134, 𝒝 90, 𝒝 8, 𝒜 57, 𝒜 509, 𝒝 160, 𝒝 100, 𝒝 105, 𝒝 1, 𝒝 4, 𝒜 55, 𝒝 52],
  [𝒝 24, 𝒜 14, 𝒝 11, 𝒝 1, 𝒝 13, 𝒝 49, 𝒝 14, 𝒜 3, 𝒝 40, 𝒜 34, 𝒜 25, 𝒝 34, 𝒜 13, 𝒝 27, 𝒜 18, 𝒜 18, 𝒝 1, 𝒜 11, 𝒜 17, 𝒜 13, 𝒝 16, 𝒜 15, 𝒜 168, 𝒝 45, 𝒝 2, 𝒜 51, 𝒜 473, 𝒝 113, 𝒝 80, 𝒝 127, 𝒜 21, 𝒜 3, 𝒜 35, 𝒝 68],
  [𝒜 12, 𝒝 10, 𝒜 19, 𝒝 12, 𝒝 30, 𝒝 15, 𝒝 27, 𝒜 12, 𝒝 32, 𝒝 28, 𝒜 17, 𝒝 68, 𝒜 32, 𝒝 25, 𝒜 51, 𝒝 14, 𝒜 13, 𝒜 4, 𝒜 6, 𝒜 43, 𝒝 15, 𝒜 9, 𝒜 142, 𝒝 42, 𝒝 1, 𝒜 44, 𝒜 373, 𝒝 78, 𝒝 95, 𝒝 102, 𝒜 10, 𝒜 6, 𝒜 16, 𝒝 64],
  [𝒝 1, 𝒝 23, 𝒜 5, 𝒜 8, 𝒝 8, 𝒜 26, 𝒜 27, 𝒝 7, 𝒜 17, 𝒝 72, 𝒝 15, 𝒝 79, 𝒜 45, 𝒜 19, 𝒜 71, 𝒝 8, 𝒜 30, 𝒜 8, 𝒝 5, 𝒜 57, 𝒜 3, 𝒜 11, 𝒜 105, 𝒝 31, 𝒝 2, 𝒜 35, 𝒜 248, 𝒝 61, 𝒝 56, 𝒝 73, 𝒝 15, 𝒝 10, 𝒜 4, 𝒝 50],
  [𝒝 17, 𝒝 7, 𝒝 15, 𝒜 2, 𝒜 35, 𝒜 42, 𝒜 23, 𝒝 16, 𝒜 28, 𝒝 71, 𝒝 9, 𝒝 58, 𝒜 33, 𝒜 47, 𝒜 67, 𝒝 10, 𝒜 32, 𝒜 7, 𝒜 0, 𝒜 39, 𝒝 4, 𝒝 2, 𝒜 67, 𝒝 19, 𝒝 2, 𝒜 22, 𝒜 162, 𝒝 53, 𝒝 41, 𝒝 26, 𝒜 0, 𝒝 23, 𝒜 1, 𝒝 28],
  [𝒝 3, 𝒝 3, 𝒝 6, 𝒝 2, 𝒜 15, 𝒜 26, 𝒜 25, 𝒝 3, 𝒜 11, 𝒝 31, 𝒝 2, 𝒝 19, 𝒜 5, 𝒜 23, 𝒜 33, 𝒝 1, 𝒜 13, 𝒜 0, 𝒝 2, 𝒜 12, 𝒝 1, 𝒜 2, 𝒜 25, 𝒝 6, 𝒝 13, 𝒜 6, 𝒜 48, 𝒝 20, 𝒝 15, 𝒝 8, 𝒜 0, 𝒝 8, 𝒜 0, 𝒝 9]
]
private def V4top_g4 : List (List Int) := [
  [𝒝 5, 𝒝 10, 𝒝 20, 𝒝 36, 𝒜 68, 𝒝 15, 𝒜 95, 𝒜 75, 𝒝 68, 𝒜 10, 𝒝 2, 𝒝 75, 𝒝 62, 𝒜 14, 𝒜 21, 𝒝 7, 𝒝 14, 𝒝 22, 𝒝 24, 𝒝 2, 𝒜 1, 𝒝 1, 𝒜 2, 𝒜 10, 𝒜 1, 𝒝 13, 𝒝 145, 𝒝 473, 𝒝 75, 𝒜 195, 𝒝 79, 𝒝 9, 𝒜 97, 𝒝 51],
  [𝒜 20, 𝒜 1, 𝒜 16, 𝒜 20, 𝒝 27, 𝒜 3, 𝒜 18, 𝒝 105, 𝒜 19, 𝒜 29, 𝒜 6, 𝒝 2, 𝒜 15, 𝒜 0, 𝒝 0, 𝒜 14, 𝒝 11, 𝒝 1, 𝒜 8, 𝒝 15, 𝒝 1, 𝒝 2, 𝒝 12, 𝒝 28, 𝒝 4, 𝒝 35, 𝒝 230, 𝒝 550, 𝒝 59, 𝒜 173, 𝒝 53, 𝒝 5, 𝒜 85, 𝒝 70],
  [𝒝 20, 𝒝 7, 𝒝 3, 𝒝 5, 𝒜 9, 𝒜 26, 𝒝 18, 𝒜 16, 𝒜 71, 𝒜 9, 𝒜 32, 𝒝 29, 𝒜 20, 𝒝 25, 𝒜 34, 𝒜 16, 𝒝 5, 𝒜 17, 𝒜 40, 𝒝 0, 𝒝 16, 𝒜 7, 𝒝 10, 𝒜 0, 𝒝 1, 𝒝 50, 𝒝 228, 𝒝 524, 𝒝 54, 𝒜 139, 𝒝 36, 𝒝 3, 𝒜 70, 𝒝 78],
  [𝒜 18, 𝒜 12, 𝒜 3, 𝒝 3, 𝒝 14, 𝒝 3, 𝒝 54, 𝒜 20, 𝒜 7, 𝒝 15, 𝒜 0, 𝒜 20, 𝒜 4, 𝒜 11, 𝒝 11, 𝒝 17, 𝒜 15, 𝒜 12, 𝒜 12, 𝒜 11, 𝒝 14, 𝒜 5, 𝒝 11, 𝒜 10, 𝒝 0, 𝒝 29, 𝒝 191, 𝒝 418, 𝒝 63, 𝒜 105, 𝒝 37, 𝒝 5, 𝒜 51, 𝒝 72],
  [𝒝 4, 𝒜 5, 𝒝 3, 𝒜 25, 𝒝 34, 𝒝 10, 𝒝 22, 𝒝 7, 𝒝 59, 𝒝 29, 𝒝 37, 𝒜 60, 𝒜 7, 𝒜 31, 𝒝 35, 𝒜 1, 𝒜 30, 𝒜 17, 𝒝 3, 𝒜 0, 𝒜 4, 𝒝 8, 𝒜 3, 𝒝 1, 𝒝 1, 𝒝 11, 𝒝 149, 𝒝 297, 𝒝 40, 𝒜 74, 𝒝 34, 𝒝 12, 𝒜 35, 𝒝 51],
  [𝒝 17, 𝒝 14, 𝒝 1, 𝒜 24, 𝒝 29, 𝒝 30, 𝒝 25, 𝒝 6, 𝒝 53, 𝒝 15, 𝒝 15, 𝒜 68, 𝒝 3, 𝒜 18, 𝒝 34, 𝒝 8, 𝒜 23, 𝒜 14, 𝒜 11, 𝒝 0, 𝒜 15, 𝒝 11, 𝒜 11, 𝒝 1, 𝒝 3, 𝒝 11, 𝒝 94, 𝒝 189, 𝒝 23, 𝒜 50, 𝒝 18, 𝒝 11, 𝒜 19, 𝒝 29],
  [𝒝 4, 𝒝 12, 𝒝 3, 𝒜 6, 𝒝 11, 𝒝 9, 𝒝 5, 𝒜 0, 𝒝 21, 𝒝 4, 𝒝 10, 𝒜 22, 𝒜 0, 𝒜 6, 𝒝 11, 𝒝 1, 𝒜 3, 𝒜 6, 𝒜 5, 𝒝 3, 𝒜 0, 𝒜 2, 𝒝 2, 𝒝 0, 𝒝 1, 𝒝 2, 𝒝 29, 𝒝 57, 𝒝 7, 𝒜 15, 𝒝 6, 𝒝 1, 𝒜 6, 𝒝 9]
]
private def V4top_g5 : List (List Int) := [
  [𝒜 7, 𝒝 52, 𝒜 1, 𝒝 19, 𝒜 9, 𝒝 10, 𝒜 25, 𝒜 6, 𝒝 45, 𝒝 42, 𝒝 20, 𝒜 101, 𝒜 203, 𝒝 61, 𝒜 30, 𝒜 9, 𝒜 27, 𝒜 20, 𝒝 13, 𝒝 20, 𝒜 7, 𝒝 3, 𝒜 19, 𝒜 15, 𝒜 8, 𝒜 233, 𝒝 24, 𝒜 173, 𝒜 135, 𝒜 403, 𝒝 115, 𝒝 11, 𝒜 111, 𝒝 65],
  [𝒜 29, 𝒜 57, 𝒝 7, 𝒜 18, 𝒝 9, 𝒜 18, 𝒜 34, 𝒝 32, 𝒝 1, 𝒝 1, 𝒝 3, 𝒜 8, 𝒜 11, 𝒝 16, 𝒜 15, 𝒜 31, 𝒝 1, 𝒜 16, 𝒜 30, 𝒜 1, 𝒝 2, 𝒝 2, 𝒜 16, 𝒝 23, 𝒜 4, 𝒜 340, 𝒝 24, 𝒜 207, 𝒜 169, 𝒜 392, 𝒝 96, 𝒝 8, 𝒜 100, 𝒝 77],
  [𝒝 53, 𝒜 13, 𝒝 9, 𝒝 1, 𝒝 6, 𝒜 2, 𝒝 43, 𝒝 0, 𝒜 15, 𝒜 23, 𝒝 2, 𝒜 11, 𝒝 2, 𝒜 22, 𝒜 2, 𝒝 18, 𝒝 0, 𝒜 12, 𝒜 22, 𝒝 5, 𝒝 8, 𝒜 6, 𝒜 9, 𝒝 3, 𝒜 6, 𝒜 381, 𝒝 33, 𝒜 192, 𝒜 161, 𝒜 362, 𝒝 79, 𝒝 8, 𝒜 86, 𝒝 87],
  [𝒜 0, 𝒝 5, 𝒜 8, 𝒝 4, 𝒜 15, 𝒝 5, 𝒝 11, 𝒜 29, 𝒝 3, 𝒜 24, 𝒜 14, 𝒝 28, 𝒝 73, 𝒜 28, 𝒝 21, 𝒝 7, 𝒜 10, 𝒜 6, 𝒝 6, 𝒜 0, 𝒝 2, 𝒜 8, 𝒜 1, 𝒜 6, 𝒜 7, 𝒜 326, 𝒝 31, 𝒜 159, 𝒜 118, 𝒜 294, 𝒝 73, 𝒝 10, 𝒜 67, 𝒝 72],
  [𝒜 26, 𝒝 25, 𝒜 12, 𝒜 13, 𝒝 4, 𝒝 16, 𝒜 23, 𝒝 12, 𝒜 9, 𝒜 19, 𝒜 22, 𝒝 64, 𝒝 103, 𝒜 19, 𝒝 19, 𝒝 8, 𝒝 3, 𝒝 7, 𝒜 2, 𝒝 3, 𝒝 0, 𝒝 4, 𝒜 12, 𝒜 0, 𝒜 4, 𝒜 240, 𝒝 35, 𝒜 127, 𝒜 88, 𝒜 206, 𝒝 51, 𝒝 10, 𝒜 47, 𝒝 48],
  [𝒜 2, 𝒝 23, 𝒝 9, 𝒝 2, 𝒝 0, 𝒝 4, 𝒜 5, 𝒝 24, 𝒜 41, 𝒜 9, 𝒜 11, 𝒝 62, 𝒝 98, 𝒜 6, 𝒝 14, 𝒝 7, 𝒝 0, 𝒝 8, 𝒝 2, 𝒜 4, 𝒝 11, 𝒜 4, 𝒜 16, 𝒝 0, 𝒜 2, 𝒜 128, 𝒝 28, 𝒜 72, 𝒜 49, 𝒜 116, 𝒝 28, 𝒝 5, 𝒜 26, 𝒝 26],
  [𝒝 13, 𝒝 1, 𝒝 3, 𝒝 15, 𝒝 0, 𝒝 5, 𝒝 4, 𝒝 5, 𝒜 13, 𝒝 0, 𝒜 7, 𝒝 26, 𝒝 36, 𝒜 3, 𝒝 3, 𝒝 5, 𝒝 3, 𝒝 0, 𝒝 2, 𝒜 3, 𝒝 0, 𝒜 1, 𝒜 2, 𝒜 0, 𝒜 3, 𝒜 37, 𝒝 8, 𝒜 21, 𝒜 16, 𝒜 36, 𝒝 9, 𝒝 1, 𝒜 7, 𝒝 8]
]
private def V4top_g6 : List (List Int) := [
  [𝒝 32, 𝒝 37, 𝒝 1, 𝒜 12, 𝒝 14, 𝒜 22, 𝒝 37, 𝒝 20, 𝒜 25, 𝒝 26, 𝒜 19, 𝒝 60, 𝒝 152, 𝒝 26, 𝒜 6, 𝒜 12, 𝒜 1, 𝒝 0, 𝒝 7, 𝒜 8, 𝒜 0, 𝒜 5, 𝒜 31, 𝒝 1, 𝒝 10, 𝒝 317, 𝒜 35, 𝒜 197, 𝒜 90, 𝒜 294, 𝒝 86, 𝒝 15, 𝒜 89, 𝒝 54],
  [𝒜 59, 𝒜 36, 𝒝 4, 𝒜 7, 𝒝 8, 𝒜 2, 𝒜 24, 𝒜 8, 𝒝 31, 𝒝 29, 𝒝 3, 𝒝 25, 𝒝 49, 𝒝 20, 𝒝 4, 𝒜 23, 𝒜 4, 𝒜 8, 𝒜 20, 𝒜 14, 𝒝 3, 𝒝 0, 𝒜 17, 𝒝 26, 𝒝 12, 𝒝 389, 𝒜 43, 𝒜 205, 𝒜 108, 𝒜 280, 𝒝 74, 𝒝 10, 𝒜 84, 𝒝 61],
  [𝒝 24, 𝒜 0, 𝒜 3, 𝒜 2, 𝒝 13, 𝒝 20, 𝒝 3, 𝒝 12, 𝒝 3, 𝒜 1, 𝒝 6, 𝒝 5, 𝒝 8, 𝒜 35, 𝒝 19, 𝒝 24, 𝒜 5, 𝒜 2, 𝒜 14, 𝒝 0, 𝒝 6, 𝒜 3, 𝒜 26, 𝒝 19, 𝒝 10, 𝒝 454, 𝒜 45, 𝒜 179, 𝒜 101, 𝒜 251, 𝒝 57, 𝒝 8, 𝒜 70, 𝒝 65],
  [𝒜 6, 𝒝 14, 𝒜 2, 𝒝 22, 𝒜 18, 𝒝 16, 𝒜 11, 𝒝 0, 𝒝 8, 𝒜 31, 𝒜 3, 𝒜 24, 𝒜 63, 𝒜 16, 𝒝 2, 𝒜 3, 𝒜 19, 𝒜 13, 𝒝 14, 𝒝 12, 𝒜 1, 𝒜 2, 𝒜 13, 𝒝 15, 𝒝 13, 𝒝 370, 𝒜 39, 𝒜 159, 𝒜 78, 𝒜 215, 𝒝 55, 𝒝 8, 𝒜 55, 𝒝 56],
  [𝒜 1, 𝒜 13, 𝒜 0, 𝒜 6, 𝒜 11, 𝒜 12, 𝒜 18, 𝒝 0, 𝒜 20, 𝒜 34, 𝒝 0, 𝒜 44, 𝒜 94, 𝒝 16, 𝒜 19, 𝒜 16, 𝒜 1, 𝒜 7, 𝒝 2, 𝒝 24, 𝒜 0, 𝒝 14, 𝒜 10, 𝒝 10, 𝒝 9, 𝒝 276, 𝒜 31, 𝒜 119, 𝒜 53, 𝒜 146, 𝒝 38, 𝒝 10, 𝒜 42, 𝒝 38],
  [𝒝 30, 𝒜 10, 𝒝 18, 𝒜 5, 𝒜 20, 𝒜 16, 𝒜 4, 𝒜 13, 𝒜 29, 𝒜 29, 𝒝 0, 𝒜 37, 𝒜 70, 𝒝 10, 𝒜 14, 𝒜 7, 𝒝 8, 𝒜 11, 𝒝 1, 𝒝 19, 𝒝 4, 𝒜 11, 𝒜 2, 𝒝 6, 𝒝 2, 𝒝 156, 𝒜 21, 𝒜 69, 𝒜 27, 𝒜 81, 𝒝 25, 𝒝 2, 𝒜 23, 𝒝 20],
  [𝒝 29, 𝒜 5, 𝒝 11, 𝒝 6, 𝒜 14, 𝒝 4, 𝒝 11, 𝒜 13, 𝒜 6, 𝒜 9, 𝒜 5, 𝒜 2, 𝒜 24, 𝒝 3, 𝒜 9, 𝒜 0, 𝒝 4, 𝒜 2, 𝒝 1, 𝒝 6, 𝒝 3, 𝒜 2, 𝒝 3, 𝒝 2, 𝒝 1, 𝒝 53, 𝒜 6, 𝒜 21, 𝒜 8, 𝒜 24, 𝒝 8, 𝒝 1, 𝒜 7, 𝒝 6]
]
private def V4top : List (List Int) := V4top_g0 ++ V4top_g1 ++ V4top_g2 ++ V4top_g3 ++ V4top_g4 ++ V4top_g5 ++ V4top_g6

private def V4bot_g0 : List (List Int) := [
  [𝒝 12, 𝒜 16, 𝒜 8, 𝒝 17, 𝒜 5, 𝒝 27, 𝒝 22, 𝒝 16, 𝒝 5, 𝒝 156, 𝒜 76, 𝒜 27, 𝒝 41, 𝒝 133, 𝒜 20, 𝒜 43, 𝒝 72, 𝒝 89, 𝒝 205, 𝒝 145, 𝒜 84, 𝒝 19, 𝒝 124, 𝒜 14, 𝒜 3, 𝒜 6, 𝒜 241, 𝒝 161, 𝒝 59, 𝒜 351, 𝒝 154, 𝒝 6, 𝒝 165, 𝒜 776],
  [𝒝 13, 𝒜 6, 𝒝 31, 𝒜 36, 𝒝 43, 𝒜 10, 𝒜 29, 𝒜 7, 𝒝 6, 𝒜 64, 𝒝 27, 𝒜 26, 𝒝 28, 𝒝 36, 𝒜 82, 𝒝 107, 𝒝 7, 𝒝 79, 𝒝 160, 𝒜 12, 𝒝 7, 𝒜 9, 𝒝 40, 𝒜 4, 𝒝 2, 𝒝 8, 𝒜 90, 𝒝 89, 𝒝 17, 𝒜 257, 𝒝 132, 𝒝 47, 𝒝 134, 𝒜 935],
  [𝒜 6, 𝒝 11, 𝒜 6, 𝒝 8, 𝒜 8, 𝒜 42, 𝒝 16, 𝒝 8, 𝒜 3, 𝒜 66, 𝒝 97, 𝒝 59, 𝒜 39, 𝒜 24, 𝒝 84, 𝒝 125, 𝒜 62, 𝒜 0, 𝒝 70, 𝒝 82, 𝒜 9, 𝒝 10, 𝒝 5, 𝒜 5, 𝒝 4, 𝒝 7, 𝒜 7, 𝒝 0, 𝒝 42, 𝒜 176, 𝒝 107, 𝒝 47, 𝒝 193, 𝒜 1040],
  [𝒝 2, 𝒝 14, 𝒜 12, 𝒜 0, 𝒝 6, 𝒝 0, 𝒜 14, 𝒝 7, 𝒜 2, 𝒝 33, 𝒝 55, 𝒝 0, 𝒜 14, 𝒜 189, 𝒝 25, 𝒝 31, 𝒜 29, 𝒜 1, 𝒝 4, 𝒝 4, 𝒜 7, 𝒝 18, 𝒜 14, 𝒜 63, 𝒜 2, 𝒝 17, 𝒝 53, 𝒜 79, 𝒝 77, 𝒜 70, 𝒝 86, 𝒝 42, 𝒝 267, 𝒜 1118],
  [𝒜 1, 𝒜 9, 𝒜 1, 𝒝 6, 𝒜 5, 𝒝 26, 𝒝 11, 𝒜 13, 𝒝 41, 𝒝 13, 𝒝 10, 𝒜 40, 𝒝 27, 𝒜 107, 𝒝 49, 𝒜 21, 𝒜 15, 𝒜 15, 𝒜 47, 𝒜 30, 𝒝 3, 𝒝 19, 𝒜 27, 𝒜 97, 𝒜 7, 𝒝 9, 𝒝 33, 𝒜 82, 𝒝 111, 𝒝 26, 𝒝 71, 𝒝 37, 𝒝 316, 𝒜 1151],
  [𝒜 11, 𝒜 2, 𝒝 0, 𝒝 1, 𝒜 13, 𝒝 9, 𝒜 5, 𝒜 15, 𝒝 28, 𝒜 16, 𝒜 45, 𝒝 38, 𝒝 43, 𝒝 23, 𝒝 5, 𝒜 54, 𝒝 12, 𝒜 36, 𝒜 103, 𝒜 48, 𝒝 15, 𝒜 16, 𝒜 47, 𝒜 124, 𝒜 14, 𝒝 0, 𝒝 18, 𝒜 27, 𝒝 137, 𝒝 78, 𝒝 63, 𝒝 25, 𝒝 340, 𝒜 1176],
  [𝒜 8, 𝒝 0, 𝒝 3, 𝒝 1, 𝒜 1, 𝒜 9, 𝒝 9, 𝒝 20, 𝒜 62, 𝒜 32, 𝒜 65, 𝒝 7, 𝒜 75, 𝒝 151, 𝒜 61, 𝒜 82, 𝒝 13, 𝒜 69, 𝒜 142, 𝒜 59, 𝒝 42, 𝒜 27, 𝒜 69, 𝒜 143, 𝒜 20, 𝒜 34, 𝒝 48, 𝒜 11, 𝒝 152, 𝒝 106, 𝒝 62, 𝒝 22, 𝒝 343, 𝒜 1184]
]
private def V4bot_g1 : List (List Int) := [
  [𝒝 19, 𝒜 4, 𝒜 32, 𝒜 24, 𝒝 37, 𝒜 85, 𝒜 1, 𝒜 16, 𝒝 74, 𝒝 13, 𝒝 32, 𝒝 43, 𝒜 5, 𝒜 10, 𝒝 15, 𝒜 177, 𝒝 67, 𝒜 29, 𝒜 172, 𝒜 21, 𝒝 21, 𝒝 19, 𝒝 55, 𝒝 145, 𝒝 19, 𝒜 4, 𝒜 92, 𝒝 87, 𝒜 128, 𝒜 96, 𝒜 21, 𝒝 20, 𝒝 63, 𝒜 179],
  [𝒜 3, 𝒝 14, 𝒝 10, 𝒝 15, 𝒜 17, 𝒝 5, 𝒝 45, 𝒜 6, 𝒝 14, 𝒜 20, 𝒝 88, 𝒝 37, 𝒝 5, 𝒜 22, 𝒝 12, 𝒜 220, 𝒝 22, 𝒜 53, 𝒜 101, 𝒜 7, 𝒝 1, 𝒝 13, 𝒝 12, 𝒝 221, 𝒝 32, 𝒜 1, 𝒜 41, 𝒝 71, 𝒜 175, 𝒜 69, 𝒜 59, 𝒝 4, 𝒝 94, 𝒜 237],
  [𝒜 3, 𝒜 25, 𝒝 27, 𝒝 4, 𝒝 12, 𝒝 74, 𝒜 27, 𝒝 10, 𝒜 51, 𝒜 1, 𝒝 0, 𝒜 14, 𝒝 13, 𝒜 29, 𝒝 3, 𝒜 167, 𝒝 26, 𝒜 18, 𝒜 13, 𝒜 11, 𝒜 4, 𝒝 6, 𝒝 28, 𝒝 262, 𝒝 33, 𝒝 3, 𝒜 10, 𝒝 60, 𝒜 224, 𝒜 44, 𝒜 87, 𝒜 13, 𝒝 135, 𝒜 278],
  [𝒝 26, 𝒜 0, 𝒝 0, 𝒝 22, 𝒜 54, 𝒜 11, 𝒜 20, 𝒝 45, 𝒝 6, 𝒜 40, 𝒜 54, 𝒜 31, 𝒝 11, 𝒜 5, 𝒜 3, 𝒜 33, 𝒝 7, 𝒝 10, 𝒜 2, 𝒜 4, 𝒝 14, 𝒝 6, 𝒝 68, 𝒝 287, 𝒝 31, 𝒝 7, 𝒝 23, 𝒝 32, 𝒜 231, 𝒜 3, 𝒜 128, 𝒜 9, 𝒝 164, 𝒜 309],
  [𝒝 1, 𝒝 47, 𝒜 16, 𝒝 11, 𝒝 3, 𝒝 0, 𝒜 20, 𝒝 46, 𝒝 22, 𝒜 11, 𝒜 47, 𝒜 32, 𝒝 4, 𝒝 12, 𝒜 7, 𝒝 47, 𝒜 6, 𝒝 10, 𝒝 0, 𝒜 9, 𝒝 4, 𝒝 6, 𝒝 73, 𝒝 305, 𝒝 29, 𝒝 4, 𝒜 7, 𝒝 9, 𝒜 209, 𝒝 46, 𝒜 133, 𝒜 8, 𝒝 186, 𝒜 333],
  [𝒜 15, 𝒝 34, 𝒜 6, 𝒝 1, 𝒝 17, 𝒝 15, 𝒝 3, 𝒝 0, 𝒜 20, 𝒝 10, 𝒜 29, 𝒝 1, 𝒜 5, 𝒝 3, 𝒝 1, 𝒝 115, 𝒜 28, 𝒝 8, 𝒝 18, 𝒜 37, 𝒝 9, 𝒝 3, 𝒝 86, 𝒝 325, 𝒝 27, 𝒝 5, 𝒜 3, 𝒝 43, 𝒜 185, 𝒝 86, 𝒜 140, 𝒜 12, 𝒝 201, 𝒜 346],
  [𝒜 1, 𝒜 35, 𝒝 5, 𝒜 17, 𝒜 1, 𝒜 12, 𝒝 22, 𝒜 99, 𝒜 21, 𝒝 35, 𝒜 0, 𝒝 0, 𝒜 21, 𝒝 27, 𝒜 4, 𝒝 118, 𝒜 62, 𝒝 5, 𝒝 43, 𝒜 50, 𝒝 10, 𝒜 18, 𝒝 95, 𝒝 369, 𝒝 33, 𝒜 36, 𝒝 9, 𝒝 56, 𝒜 183, 𝒝 104, 𝒜 143, 𝒜 14, 𝒝 201, 𝒜 348]
]
private def V4bot_g2 : List (List Int) := [
  [𝒜 2, 𝒜 4, 𝒝 36, 𝒝 9, 𝒜 9, 𝒝 38, 𝒝 22, 𝒝 21, 𝒜 9, 𝒝 28, 𝒝 15, 𝒝 17, 𝒜 23, 𝒜 42, 𝒝 24, 𝒝 166, 𝒝 126, 𝒝 19, 𝒜 328, 𝒜 19, 𝒝 22, 𝒝 35, 𝒝 27, 𝒜 27, 𝒜 27, 𝒝 11, 𝒜 96, 𝒝 73, 𝒜 106, 𝒜 116, 𝒜 112, 𝒜 39, 𝒝 169, 𝒝 24],
  [𝒝 26, 𝒜 11, 𝒜 2, 𝒝 8, 𝒝 21, 𝒝 21, 𝒜 26, 𝒜 8, 𝒜 8, 𝒝 29, 𝒜 23, 𝒝 4, 𝒜 4, 𝒜 26, 𝒜 1, 𝒝 154, 𝒝 81, 𝒝 14, 𝒜 214, 𝒝 47, 𝒜 41, 𝒝 39, 𝒜 27, 𝒜 86, 𝒜 24, 𝒝 17, 𝒜 80, 𝒝 86, 𝒜 207, 𝒜 100, 𝒜 200, 𝒜 83, 𝒝 233, 𝒝 30],
  [𝒜 10, 𝒝 14, 𝒜 28, 𝒝 3, 𝒜 18, 𝒜 27, 𝒝 20, 𝒜 2, 𝒝 23, 𝒜 17, 𝒜 66, 𝒜 10, 𝒝 0, 𝒜 1, 𝒜 5, 𝒝 74, 𝒝 68, 𝒝 41, 𝒜 74, 𝒝 31, 𝒜 20, 𝒜 5, 𝒜 68, 𝒜 147, 𝒜 26, 𝒝 21, 𝒜 51, 𝒝 90, 𝒜 273, 𝒜 84, 𝒜 268, 𝒜 111, 𝒝 281, 𝒝 34],
  [𝒜 5, 𝒜 6, 𝒝 4, 𝒜 23, 𝒝 7, 𝒜 5, 𝒜 11, 𝒜 18, 𝒜 0, 𝒜 51, 𝒜 48, 𝒜 15, 𝒝 12, 𝒝 48, 𝒜 15, 𝒜 0, 𝒝 44, 𝒝 23, 𝒝 26, 𝒝 33, 𝒜 11, 𝒜 8, 𝒜 8, 𝒜 194, 𝒜 14, 𝒝 22, 𝒜 34, 𝒝 81, 𝒜 343, 𝒜 43, 𝒜 309, 𝒜 117, 𝒝 307, 𝒝 14],
  [𝒝 5, 𝒝 12, 𝒝 11, 𝒜 36, 𝒝 10, 𝒜 17, 𝒜 18, 𝒜 25, 𝒜 6, 𝒜 41, 𝒜 8, 𝒝 8, 𝒜 4, 𝒝 33, 𝒜 8, 𝒜 29, 𝒝 9, 𝒝 10, 𝒝 63, 𝒝 15, 𝒝 6, 𝒜 20, 𝒝 0, 𝒜 178, 𝒜 7, 𝒝 17, 𝒜 73, 𝒝 69, 𝒜 371, 𝒝 3, 𝒜 337, 𝒜 129, 𝒝 328, 𝒜 3],
  [𝒝 5, 𝒝 10, 𝒝 8, 𝒝 11, 𝒜 0, 𝒜 9, 𝒝 6, 𝒝 2, 𝒜 0, 𝒝 9, 𝒝 53, 𝒝 10, 𝒝 0, 𝒜 7, 𝒝 5, 𝒜 63, 𝒜 30, 𝒜 1, 𝒝 86, 𝒝 2, 𝒜 5, 𝒜 11, 𝒜 0, 𝒜 187, 𝒜 6, 𝒝 23, 𝒜 68, 𝒝 111, 𝒜 371, 𝒝 36, 𝒜 349, 𝒜 126, 𝒝 344, 𝒜 9],
  [𝒜 20, 𝒜 4, 𝒜 11, 𝒝 29, 𝒜 2, 𝒝 17, 𝒝 10, 𝒝 25, 𝒜 1, 𝒝 51, 𝒝 72, 𝒝 1, 𝒜 2, 𝒜 23, 𝒝 18, 𝒜 59, 𝒜 35, 𝒜 1, 𝒝 98, 𝒝 2, 𝒜 33, 𝒜 26, 𝒜 4, 𝒜 213, 𝒜 8, 𝒜 25, 𝒜 64, 𝒝 132, 𝒜 393, 𝒝 52, 𝒜 362, 𝒜 129, 𝒝 347, 𝒜 8]
]
private def V4bot_g3 : List (List Int) := [
  [𝒝 6, 𝒜 29, 𝒝 20, 𝒝 29, 𝒜 6, 𝒝 8, 𝒜 5, 𝒝 46, 𝒝 2, 𝒝 1, 𝒜 46, 𝒜 15, 𝒜 0, 𝒜 56, 𝒝 27, 𝒝 34, 𝒜 148, 𝒜 89, 𝒝 51, 𝒜 193, 𝒝 387, 𝒜 116, 𝒝 113, 𝒜 60, 𝒜 10, 𝒝 3, 𝒜 69, 𝒝 38, 𝒝 34, 𝒜 124, 𝒜 24, 𝒜 182, 𝒝 352, 𝒝 203],
  [𝒝 10, 𝒜 0, 𝒜 12, 𝒜 22, 𝒜 4, 𝒝 2, 𝒝 8, 𝒜 4, 𝒝 14, 𝒝 22, 𝒜 44, 𝒜 3, 𝒝 8, 𝒜 21, 𝒝 12, 𝒜 17, 𝒜 123, 𝒜 93, 𝒝 48, 𝒜 32, 𝒝 284, 𝒜 60, 𝒝 46, 𝒜 19, 𝒜 9, 𝒝 2, 𝒜 41, 𝒝 14, 𝒝 102, 𝒜 146, 𝒜 69, 𝒜 247, 𝒝 442, 𝒝 244],
  [𝒜 10, 𝒝 52, 𝒜 24, 𝒜 8, 𝒝 18, 𝒜 7, 𝒜 4, 𝒜 36, 𝒝 12, 𝒜 6, 𝒜 22, 𝒝 3, 𝒜 4, 𝒝 0, 𝒜 5, 𝒜 15, 𝒜 19, 𝒜 19, 𝒝 22, 𝒜 45, 𝒝 130, 𝒜 28, 𝒜 27, 𝒝 44, 𝒜 0, 𝒝 2, 𝒝 10, 𝒜 29, 𝒝 203, 𝒜 170, 𝒜 101, 𝒜 307, 𝒝 508, 𝒝 271],
  [𝒜 22, 𝒝 10, 𝒜 0, 𝒜 3, 𝒝 14, 𝒝 23, 𝒝 29, 𝒜 35, 𝒜 17, 𝒜 18, 𝒝 29, 𝒝 4, 𝒝 1, 𝒝 58, 𝒜 14, 𝒜 28, 𝒝 8, 𝒜 5, 𝒜 3, 𝒝 6, 𝒝 10, 𝒝 12, 𝒜 2, 𝒝 52, 𝒜 1, 𝒝 5, 𝒝 55, 𝒜 76, 𝒝 267, 𝒜 175, 𝒜 148, 𝒜 353, 𝒝 557, 𝒝 276],
  [𝒜 19, 𝒜 5, 𝒝 16, 𝒝 21, 𝒜 17, 𝒝 1, 𝒝 9, 𝒜 14, 𝒜 39, 𝒜 2, 𝒝 32, 𝒝 26, 𝒜 6, 𝒝 37, 𝒜 10, 𝒜 12, 𝒝 38, 𝒝 26, 𝒜 1, 𝒝 32, 𝒜 60, 𝒝 41, 𝒜 7, 𝒝 66, 𝒝 3, 𝒝 1, 𝒝 18, 𝒜 94, 𝒝 304, 𝒜 167, 𝒜 187, 𝒜 389, 𝒝 594, 𝒝 279],
  [𝒝 8, 𝒜 16, 𝒝 5, 𝒜 4, 𝒜 6, 𝒜 10, 𝒜 17, 𝒝 12, 𝒝 5, 𝒝 0, 𝒝 19, 𝒜 5, 𝒜 8, 𝒜 6, 𝒜 1, 𝒝 4, 𝒝 54, 𝒝 46, 𝒜 11, 𝒝 43, 𝒜 101, 𝒝 73, 𝒝 4, 𝒝 73, 𝒝 5, 𝒝 3, 𝒝 17, 𝒜 53, 𝒝 327, 𝒜 158, 𝒜 212, 𝒜 403, 𝒝 615, 𝒝 280],
  [𝒝 31, 𝒜 9, 𝒝 2, 𝒜 12, 𝒝 9, 𝒜 17, 𝒜 18, 𝒝 44, 𝒝 31, 𝒝 5, 𝒝 26, 𝒜 10, 𝒝 15, 𝒜 24, 𝒝 5, 𝒝 1, 𝒝 51, 𝒝 49, 𝒜 8, 𝒝 48, 𝒜 108, 𝒝 70, 𝒜 0, 𝒝 83, 𝒝 5, 𝒜 32, 𝒝 24, 𝒜 51, 𝒝 351, 𝒜 157, 𝒜 223, 𝒜 418, 𝒝 624, 𝒝 286]
]
private def V4bot_g4 : List (List Int) := [
  [𝒝 12, 𝒜 12, 𝒜 7, 𝒜 21, 𝒜 15, 𝒜 10, 𝒝 12, 𝒝 2, 𝒝 8, 𝒜 47, 𝒜 68, 𝒜 12, 𝒜 10, 𝒜 57, 𝒝 20, 𝒜 14, 𝒜 136, 𝒜 77, 𝒝 19, 𝒜 205, 𝒜 407, 𝒜 207, 𝒝 86, 𝒜 32, 𝒝 22, 𝒝 3, 𝒜 52, 𝒝 33, 𝒝 1, 𝒜 47, 𝒝 144, 𝒝 41, 𝒝 377, 𝒝 239],
  [𝒜 15, 𝒝 16, 𝒝 35, 𝒝 26, 𝒝 27, 𝒝 11, 𝒜 8, 𝒝 0, 𝒜 2, 𝒝 0, 𝒜 36, 𝒝 7, 𝒝 8, 𝒜 12, 𝒝 9, 𝒝 8, 𝒜 82, 𝒜 87, 𝒜 8, 𝒜 73, 𝒜 262, 𝒜 151, 𝒝 22, 𝒜 8, 𝒝 39, 𝒝 1, 𝒜 27, 𝒝 29, 𝒜 32, 𝒜 5, 𝒝 245, 𝒝 75, 𝒝 453, 𝒝 268],
  [𝒜 19, 𝒝 25, 𝒜 0, 𝒜 7, 𝒜 16, 𝒝 7, 𝒝 7, 𝒝 14, 𝒜 6, 𝒝 34, 𝒝 7, 𝒝 3, 𝒜 3, 𝒝 12, 𝒝 10, 𝒝 15, 𝒜 38, 𝒝 0, 𝒜 27, 𝒜 67, 𝒜 89, 𝒜 51, 𝒜 16, 𝒜 2, 𝒜 12, 𝒝 6, 𝒜 3, 𝒝 27, 𝒜 97, 𝒝 47, 𝒝 374, 𝒝 94, 𝒝 507, 𝒝 278],
  [𝒝 30, 𝒜 20, 𝒜 40, 𝒝 9, 𝒝 7, 𝒝 11, 𝒜 8, 𝒜 4, 𝒝 9, 𝒝 30, 𝒝 24, 𝒝 9, 𝒝 1, 𝒝 35, 𝒜 7, 𝒝 24, 𝒝 2, 𝒜 3, 𝒜 27, 𝒝 2, 𝒜 4, 𝒜 9, 𝒝 0, 𝒜 9, 𝒝 0, 𝒝 9, 𝒝 3, 𝒝 17, 𝒜 130, 𝒝 91, 𝒝 473, 𝒝 109, 𝒝 562, 𝒝 292],
  [𝒝 10, 𝒜 21, 𝒜 30, 𝒝 3, 𝒝 2, 𝒜 9, 𝒜 8, 𝒜 1, 𝒜 14, 𝒝 7, 𝒝 23, 𝒝 18, 𝒜 10, 𝒝 11, 𝒝 1, 𝒝 7, 𝒝 36, 𝒝 24, 𝒝 1, 𝒝 34, 𝒝 63, 𝒝 28, 𝒜 18, 𝒝 7, 𝒝 4, 𝒝 9, 𝒜 6, 𝒝 20, 𝒜 148, 𝒝 122, 𝒝 527, 𝒝 118, 𝒝 602, 𝒝 303],
  [𝒝 2, 𝒝 1, 𝒝 11, 𝒜 11, 𝒜 9, 𝒜 8, 𝒝 0, 𝒜 6, 𝒝 5, 𝒜 14, 𝒝 14, 𝒝 2, 𝒝 2, 𝒜 13, 𝒜 8, 𝒜 2, 𝒝 55, 𝒝 38, 𝒝 4, 𝒝 66, 𝒝 98, 𝒝 64, 𝒝 1, 𝒝 5, 𝒝 4, 𝒝 4, 𝒝 4, 𝒝 28, 𝒜 154, 𝒝 139, 𝒝 557, 𝒝 125, 𝒝 626, 𝒝 311],
  [𝒜 15, 𝒝 15, 𝒝 40, 𝒜 1, 𝒝 4, 𝒝 0, 𝒝 12, 𝒝 4, 𝒝 0, 𝒜 20, 𝒝 25, 𝒜 17, 𝒝 8, 𝒝 4, 𝒜 9, 𝒜 13, 𝒝 69, 𝒝 55, 𝒝 16, 𝒝 91, 𝒝 96, 𝒝 59, 𝒜 4, 𝒝 7, 𝒝 4, 𝒜 11, 𝒜 1, 𝒝 27, 𝒜 158, 𝒝 154, 𝒝 588, 𝒝 128, 𝒝 634, 𝒝 314]
]
private def V4bot_g5 : List (List Int) := [
  [𝒝 13, 𝒜 10, 𝒜 27, 𝒜 21, 𝒜 10, 𝒝 24, 𝒝 11, 𝒜 13, 𝒜 21, 𝒜 23, 𝒜 57, 𝒜 8, 𝒜 1, 𝒜 12, 𝒝 16, 𝒜 13, 𝒜 72, 𝒜 34, 𝒝 49, 𝒜 141, 𝒜 43, 𝒝 517, 𝒜 3, 𝒜 42, 𝒝 33, 𝒜 0, 𝒜 27, 𝒝 21, 𝒜 3, 𝒜 49, 𝒜 82, 𝒝 348, 𝒝 167, 𝒝 124],
  [𝒜 16, 𝒝 17, 𝒝 31, 𝒝 14, 𝒝 4, 𝒜 12, 𝒝 9, 𝒝 7, 𝒝 14, 𝒜 19, 𝒜 27, 𝒝 1, 𝒝 2, 𝒜 4, 𝒜 0, 𝒝 10, 𝒜 23, 𝒜 86, 𝒝 37, 𝒜 72, 𝒜 20, 𝒝 376, 𝒜 24, 𝒜 26, 𝒝 14, 𝒜 0, 𝒜 12, 𝒝 11, 𝒝 24, 𝒜 55, 𝒜 104, 𝒝 444, 𝒝 198, 𝒝 131],
  [𝒜 1, 𝒝 5, 𝒜 25, 𝒜 3, 𝒜 16, 𝒜 0, 𝒜 15, 𝒝 7, 𝒝 0, 𝒝 34, 𝒝 31, 𝒜 2, 𝒝 5, 𝒝 23, 𝒜 3, 𝒝 4, 𝒜 7, 𝒜 42, 𝒝 23, 𝒜 65, 𝒜 3, 𝒝 140, 𝒜 15, 𝒝 0, 𝒜 58, 𝒝 0, 𝒝 0, 𝒜 2, 𝒝 56, 𝒜 75, 𝒜 181, 𝒝 560, 𝒝 212, 𝒝 131],
  [𝒝 5, 𝒜 11, 𝒝 43, 𝒜 4, 𝒝 6, 𝒜 16, 𝒜 13, 𝒝 12, 𝒝 24, 𝒝 39, 𝒝 14, 𝒝 16, 𝒜 10, 𝒝 7, 𝒝 5, 𝒝 2, 𝒝 8, 𝒜 34, 𝒝 12, 𝒜 13, 𝒝 19, 𝒜 2, 𝒝 9, 𝒝 17, 𝒜 104, 𝒝 0, 𝒝 1, 𝒜 16, 𝒝 88, 𝒜 85, 𝒜 219, 𝒝 647, 𝒝 235, 𝒝 137],
  [𝒜 9, 𝒝 6, 𝒝 37, 𝒜 5, 𝒝 7, 𝒜 9, 𝒝 12, 𝒝 2, 𝒝 3, 𝒝 23, 𝒝 14, 𝒝 6, 𝒜 2, 𝒝 2, 𝒜 4, 𝒜 10, 𝒝 18, 𝒝 14, 𝒜 1, 𝒝 28, 𝒝 21, 𝒜 103, 𝒝 9, 𝒝 28, 𝒜 131, 𝒝 1, 𝒝 0, 𝒜 20, 𝒝 104, 𝒜 89, 𝒜 238, 𝒝 710, 𝒝 256, 𝒝 146],
  [𝒝 6, 𝒜 2, 𝒜 5, 𝒝 7, 𝒜 0, 𝒝 10, 𝒝 6, 𝒜 9, 𝒜 6, 𝒜 17, 𝒝 8, 𝒝 5, 𝒝 7, 𝒜 3, 𝒜 1, 𝒜 1, 𝒝 22, 𝒝 32, 𝒜 5, 𝒝 48, 𝒝 26, 𝒜 161, 𝒝 12, 𝒝 26, 𝒜 150, 𝒝 4, 𝒝 5, 𝒜 17, 𝒝 121, 𝒜 92, 𝒜 257, 𝒝 757, 𝒝 270, 𝒝 151],
  [𝒝 4, 𝒜 4, 𝒜 51, 𝒝 6, 𝒝 0, 𝒝 13, 𝒜 2, 𝒜 2, 𝒜 17, 𝒜 31, 𝒝 11, 𝒜 13, 𝒝 1, 𝒝 3, 𝒜 2, 𝒜 1, 𝒝 26, 𝒝 37, 𝒜 7, 𝒝 61, 𝒝 37, 𝒜 194, 𝒝 15, 𝒝 27, 𝒜 164, 𝒝 0, 𝒝 4, 𝒜 22, 𝒝 130, 𝒜 93, 𝒜 268, 𝒝 776, 𝒝 274, 𝒝 153]
]
private def V4bot_g6 : List (List Int) := [
  [𝒝 4, 𝒜 5, 𝒝 27, 𝒝 70, 𝒝 62, 𝒜 35, 𝒜 5, 𝒜 7, 𝒝 1, 𝒜 27, 𝒜 34, 𝒜 2, 𝒝 1, 𝒝 1, 𝒝 0, 𝒜 48, 𝒜 238, 𝒝 277, 𝒜 89, 𝒝 37, 𝒝 3, 𝒝 76, 𝒜 6, 𝒜 18, 𝒝 98, 𝒜 3, 𝒜 2, 𝒝 1, 𝒝 10, 𝒜 13, 𝒜 23, 𝒝 91, 𝒝 42, 𝒝 31],
  [𝒜 3, 𝒝 0, 𝒜 3, 𝒜 8, 𝒜 7, 𝒝 8, 𝒝 7, 𝒝 1, 𝒝 2, 𝒜 5, 𝒜 4, 𝒜 2, 𝒝 3, 𝒝 13, 𝒜 12, 𝒜 33, 𝒜 221, 𝒝 280, 𝒜 105, 𝒝 60, 𝒝 9, 𝒝 3, 𝒜 10, 𝒜 26, 𝒝 173, 𝒜 5, 𝒜 0, 𝒝 0, 𝒝 16, 𝒜 18, 𝒜 38, 𝒝 113, 𝒝 48, 𝒝 30],
  [𝒝 4, 𝒜 1, 𝒜 22, 𝒜 25, 𝒜 25, 𝒝 13, 𝒜 7, 𝒝 2, 𝒝 1, 𝒝 17, 𝒝 3, 𝒝 3, 𝒜 4, 𝒝 13, 𝒝 1, 𝒜 12, 𝒜 115, 𝒝 157, 𝒜 62, 𝒝 27, 𝒝 15, 𝒜 27, 𝒜 11, 𝒜 23, 𝒝 245, 𝒜 6, 𝒝 4, 𝒜 3, 𝒝 25, 𝒜 24, 𝒜 66, 𝒝 146, 𝒝 51, 𝒝 32],
  [𝒜 3, 𝒝 5, 𝒝 2, 𝒜 64, 𝒜 52, 𝒝 29, 𝒝 1, 𝒝 5, 𝒝 4, 𝒝 28, 𝒝 16, 𝒝 1, 𝒜 4, 𝒝 7, 𝒜 0, 𝒝 4, 𝒜 36, 𝒝 79, 𝒜 46, 𝒝 28, 𝒝 31, 𝒜 59, 𝒝 1, 𝒜 25, 𝒝 372, 𝒜 9, 𝒝 4, 𝒜 6, 𝒝 29, 𝒜 24, 𝒜 66, 𝒝 154, 𝒝 53, 𝒝 31],
  [𝒜 6, 𝒝 13, 𝒝 10, 𝒜 16, 𝒜 12, 𝒝 6, 𝒝 13, 𝒝 11, 𝒜 11, 𝒝 16, 𝒝 10, 𝒜 1, 𝒝 0, 𝒜 0, 𝒝 3, 𝒝 13, 𝒝 44, 𝒜 16, 𝒜 13, 𝒝 13, 𝒝 27, 𝒜 46, 𝒝 1, 𝒜 27, 𝒝 440, 𝒜 9, 𝒝 0, 𝒜 4, 𝒝 35, 𝒜 26, 𝒜 69, 𝒝 177, 𝒝 59, 𝒝 33],
  [𝒝 0, 𝒜 1, 𝒝 2, 𝒝 27, 𝒝 20, 𝒜 8, 𝒝 0, 𝒜 2, 𝒝 3, 𝒜 6, 𝒝 4, 𝒝 4, 𝒜 1, 𝒜 1, 𝒜 2, 𝒝 21, 𝒝 98, 𝒜 105, 𝒝 40, 𝒜 10, 𝒝 12, 𝒜 28, 𝒝 4, 𝒜 31, 𝒝 493, 𝒜 14, 𝒝 3, 𝒜 7, 𝒝 42, 𝒜 29, 𝒜 73, 𝒝 196, 𝒝 64, 𝒝 35],
  [𝒝 9, 𝒜 14, 𝒜 8, 𝒝 43, 𝒝 37, 𝒜 17, 𝒜 12, 𝒜 9, 𝒝 0, 𝒜 15, 𝒝 3, 𝒝 2, 𝒝 3, 𝒜 1, 𝒜 2, 𝒝 18, 𝒝 113, 𝒜 128, 𝒝 57, 𝒜 17, 𝒝 8, 𝒜 34, 𝒝 7, 𝒜 32, 𝒝 527, 𝒜 15, 𝒝 4, 𝒜 8, 𝒝 46, 𝒜 29, 𝒜 74, 𝒝 201, 𝒝 65, 𝒝 35]
]
private def V4bot : List (List Int) := V4bot_g0 ++ V4bot_g1 ++ V4bot_g2 ++ V4bot_g3 ++ V4bot_g4 ++ V4bot_g5 ++ V4bot_g6

private def Lam_g0 : List (List Int) := [
  [𝒜 2962784, 𝒜 568427, 𝒜 66566, 𝒝 235725, 𝒝 306061, 𝒝 290289, 𝒝 228272, 𝒝 191541, 𝒝 134704, 𝒝 34314, 𝒜 32724, 𝒝 48353, 𝒝 207292, 𝒝 440722, 𝒝 64844, 𝒝 149396, 𝒝 183651, 𝒝 205249, 𝒝 198233, 𝒝 189884, 𝒝 190092, 𝒝 190092, 𝒝 189884, 𝒝 198233, 𝒝 205249, 𝒝 183651, 𝒝 149396, 𝒝 64844],
  [𝒜 568427, 𝒜 835087, 𝒜 280294, 𝒝 9009, 𝒝 115652, 𝒝 120922, 𝒝 102895, 𝒝 105495, 𝒝 118843, 𝒝 62827, 𝒝 8418, 𝒜 17404, 𝒝 17733, 𝒝 207292, 𝒝 149396, 𝒝 47537, 𝒝 45009, 𝒝 65681, 𝒝 66414, 𝒝 80470, 𝒝 57997, 𝒝 57997, 𝒝 80470, 𝒝 66414, 𝒝 65681, 𝒝 45009, 𝒝 47537, 𝒝 149396],
  [𝒜 66566, 𝒜 280294, 𝒜 1055580, 𝒜 255420, 𝒝 70415, 𝒝 124673, 𝒝 106215, 𝒝 118235, 𝒝 183181, 𝒝 185121, 𝒝 102784, 𝒝 13604, 𝒜 17404, 𝒝 48353, 𝒝 183651, 𝒝 45009, 𝒝 22678, 𝒝 36779, 𝒝 54219, 𝒝 48033, 𝒝 29648, 𝒝 29648, 𝒝 48033, 𝒝 54219, 𝒝 36779, 𝒝 22678, 𝒝 45009, 𝒝 183651],
  [𝒝 235725, 𝒝 9009, 𝒜 255420, 𝒜 1548527, 𝒜 142442, 𝒝 144452, 𝒝 107001, 𝒝 106956, 𝒝 148193, 𝒝 305865, 𝒝 244085, 𝒝 102784, 𝒝 8418, 𝒜 32724, 𝒝 205249, 𝒝 65681, 𝒝 36779, 𝒝 26193, 𝒝 46326, 𝒝 7541, 𝒜 7630, 𝒜 7630, 𝒝 7541, 𝒝 46326, 𝒝 26193, 𝒝 36779, 𝒝 65681, 𝒝 205249],
  [𝒝 306061, 𝒝 115652, 𝒝 70415, 𝒜 142442, 𝒜 1700582, 𝒜 104337, 𝒝 38626, 𝒝 85982, 𝒝 149126, 𝒝 201687, 𝒝 305865, 𝒝 185121, 𝒝 62827, 𝒝 34314, 𝒝 198233, 𝒝 66414, 𝒝 54219, 𝒝 46326, 𝒝 12906, 𝒜 11549, 𝒜 5378, 𝒜 5378, 𝒜 11549, 𝒝 12906, 𝒝 46326, 𝒝 54219, 𝒝 66414, 𝒝 198233],
  [𝒝 290289, 𝒝 120922, 𝒝 124673, 𝒝 144452, 𝒜 104337, 𝒜 1615415, 𝒜 271068, 𝒜 20348, 𝒝 146136, 𝒝 149126, 𝒝 148193, 𝒝 183181, 𝒝 118843, 𝒝 134704, 𝒝 189884, 𝒝 80470, 𝒝 48033, 𝒝 7541, 𝒜 11549, 𝒝 21494, 𝒝 25777, 𝒝 25777, 𝒝 21494, 𝒜 11549, 𝒝 7541, 𝒝 48033, 𝒝 80470, 𝒝 189884],
  [𝒝 228272, 𝒝 102895, 𝒝 106215, 𝒝 107001, 𝒝 38626, 𝒜 271068, 𝒜 1035355, 𝒜 277625, 𝒜 20348, 𝒝 85982, 𝒝 106956, 𝒝 118235, 𝒝 105495, 𝒝 191541, 𝒝 190092, 𝒝 57997, 𝒝 29648, 𝒜 7630, 𝒜 5378, 𝒝 25777, 𝒝 7838, 𝒝 7838, 𝒝 25777, 𝒜 5378, 𝒜 7630, 𝒝 29648, 𝒝 57997, 𝒝 190092]
]
private def Lam_g1 : List (List Int) := [
  [𝒝 191541, 𝒝 105495, 𝒝 118235, 𝒝 106956, 𝒝 85982, 𝒜 20348, 𝒜 277625, 𝒜 1035355, 𝒜 271068, 𝒝 38626, 𝒝 107001, 𝒝 106215, 𝒝 102895, 𝒝 228272, 𝒝 190092, 𝒝 57997, 𝒝 29648, 𝒜 7630, 𝒜 5378, 𝒝 25777, 𝒝 7838, 𝒝 7838, 𝒝 25777, 𝒜 5378, 𝒜 7630, 𝒝 29648, 𝒝 57997, 𝒝 190092],
  [𝒝 134704, 𝒝 118843, 𝒝 183181, 𝒝 148193, 𝒝 149126, 𝒝 146136, 𝒜 20348, 𝒜 271068, 𝒜 1615415, 𝒜 104337, 𝒝 144452, 𝒝 124673, 𝒝 120922, 𝒝 290289, 𝒝 189884, 𝒝 80470, 𝒝 48033, 𝒝 7541, 𝒜 11549, 𝒝 21494, 𝒝 25777, 𝒝 25777, 𝒝 21494, 𝒜 11549, 𝒝 7541, 𝒝 48033, 𝒝 80470, 𝒝 189884],
  [𝒝 34314, 𝒝 62827, 𝒝 185121, 𝒝 305865, 𝒝 201687, 𝒝 149126, 𝒝 85982, 𝒝 38626, 𝒜 104337, 𝒜 1700582, 𝒜 142442, 𝒝 70415, 𝒝 115652, 𝒝 306061, 𝒝 198233, 𝒝 66414, 𝒝 54219, 𝒝 46326, 𝒝 12906, 𝒜 11549, 𝒜 5378, 𝒜 5378, 𝒜 11549, 𝒝 12906, 𝒝 46326, 𝒝 54219, 𝒝 66414, 𝒝 198233],
  [𝒜 32724, 𝒝 8418, 𝒝 102784, 𝒝 244085, 𝒝 305865, 𝒝 148193, 𝒝 106956, 𝒝 107001, 𝒝 144452, 𝒜 142442, 𝒜 1548527, 𝒜 255420, 𝒝 9009, 𝒝 235725, 𝒝 205249, 𝒝 65681, 𝒝 36779, 𝒝 26193, 𝒝 46326, 𝒝 7541, 𝒜 7630, 𝒜 7630, 𝒝 7541, 𝒝 46326, 𝒝 26193, 𝒝 36779, 𝒝 65681, 𝒝 205249],
  [𝒝 48353, 𝒜 17404, 𝒝 13604, 𝒝 102784, 𝒝 185121, 𝒝 183181, 𝒝 118235, 𝒝 106215, 𝒝 124673, 𝒝 70415, 𝒜 255420, 𝒜 1055580, 𝒜 280294, 𝒜 66566, 𝒝 183651, 𝒝 45009, 𝒝 22678, 𝒝 36779, 𝒝 54219, 𝒝 48033, 𝒝 29648, 𝒝 29648, 𝒝 48033, 𝒝 54219, 𝒝 36779, 𝒝 22678, 𝒝 45009, 𝒝 183651],
  [𝒝 207292, 𝒝 17733, 𝒜 17404, 𝒝 8418, 𝒝 62827, 𝒝 118843, 𝒝 105495, 𝒝 102895, 𝒝 120922, 𝒝 115652, 𝒝 9009, 𝒜 280294, 𝒜 835087, 𝒜 568427, 𝒝 149396, 𝒝 47537, 𝒝 45009, 𝒝 65681, 𝒝 66414, 𝒝 80470, 𝒝 57997, 𝒝 57997, 𝒝 80470, 𝒝 66414, 𝒝 65681, 𝒝 45009, 𝒝 47537, 𝒝 149396],
  [𝒝 440722, 𝒝 207292, 𝒝 48353, 𝒜 32724, 𝒝 34314, 𝒝 134704, 𝒝 191541, 𝒝 228272, 𝒝 290289, 𝒝 306061, 𝒝 235725, 𝒜 66566, 𝒜 568427, 𝒜 2962784, 𝒝 64844, 𝒝 149396, 𝒝 183651, 𝒝 205249, 𝒝 198233, 𝒝 189884, 𝒝 190092, 𝒝 190092, 𝒝 189884, 𝒝 198233, 𝒝 205249, 𝒝 183651, 𝒝 149396, 𝒝 64844]
]
private def Lam_g2 : List (List Int) := [
  [𝒝 64844, 𝒝 149396, 𝒝 183651, 𝒝 205249, 𝒝 198233, 𝒝 189884, 𝒝 190092, 𝒝 190092, 𝒝 189884, 𝒝 198233, 𝒝 205249, 𝒝 183651, 𝒝 149396, 𝒝 64844, 𝒜 2962784, 𝒜 568427, 𝒜 66566, 𝒝 235725, 𝒝 306061, 𝒝 290289, 𝒝 228272, 𝒝 191541, 𝒝 134704, 𝒝 34314, 𝒜 32724, 𝒝 48353, 𝒝 207292, 𝒝 440722],
  [𝒝 149396, 𝒝 47537, 𝒝 45009, 𝒝 65681, 𝒝 66414, 𝒝 80470, 𝒝 57997, 𝒝 57997, 𝒝 80470, 𝒝 66414, 𝒝 65681, 𝒝 45009, 𝒝 47537, 𝒝 149396, 𝒜 568427, 𝒜 835087, 𝒜 280294, 𝒝 9009, 𝒝 115652, 𝒝 120922, 𝒝 102895, 𝒝 105495, 𝒝 118843, 𝒝 62827, 𝒝 8418, 𝒜 17404, 𝒝 17733, 𝒝 207292],
  [𝒝 183651, 𝒝 45009, 𝒝 22678, 𝒝 36779, 𝒝 54219, 𝒝 48033, 𝒝 29648, 𝒝 29648, 𝒝 48033, 𝒝 54219, 𝒝 36779, 𝒝 22678, 𝒝 45009, 𝒝 183651, 𝒜 66566, 𝒜 280294, 𝒜 1055580, 𝒜 255420, 𝒝 70415, 𝒝 124673, 𝒝 106215, 𝒝 118235, 𝒝 183181, 𝒝 185121, 𝒝 102784, 𝒝 13604, 𝒜 17404, 𝒝 48353],
  [𝒝 205249, 𝒝 65681, 𝒝 36779, 𝒝 26193, 𝒝 46326, 𝒝 7541, 𝒜 7630, 𝒜 7630, 𝒝 7541, 𝒝 46326, 𝒝 26193, 𝒝 36779, 𝒝 65681, 𝒝 205249, 𝒝 235725, 𝒝 9009, 𝒜 255420, 𝒜 1548527, 𝒜 142442, 𝒝 144452, 𝒝 107001, 𝒝 106956, 𝒝 148193, 𝒝 305865, 𝒝 244085, 𝒝 102784, 𝒝 8418, 𝒜 32724],
  [𝒝 198233, 𝒝 66414, 𝒝 54219, 𝒝 46326, 𝒝 12906, 𝒜 11549, 𝒜 5378, 𝒜 5378, 𝒜 11549, 𝒝 12906, 𝒝 46326, 𝒝 54219, 𝒝 66414, 𝒝 198233, 𝒝 306061, 𝒝 115652, 𝒝 70415, 𝒜 142442, 𝒜 1700582, 𝒜 104337, 𝒝 38626, 𝒝 85982, 𝒝 149126, 𝒝 201687, 𝒝 305865, 𝒝 185121, 𝒝 62827, 𝒝 34314],
  [𝒝 189884, 𝒝 80470, 𝒝 48033, 𝒝 7541, 𝒜 11549, 𝒝 21494, 𝒝 25777, 𝒝 25777, 𝒝 21494, 𝒜 11549, 𝒝 7541, 𝒝 48033, 𝒝 80470, 𝒝 189884, 𝒝 290289, 𝒝 120922, 𝒝 124673, 𝒝 144452, 𝒜 104337, 𝒜 1615415, 𝒜 271068, 𝒜 20348, 𝒝 146136, 𝒝 149126, 𝒝 148193, 𝒝 183181, 𝒝 118843, 𝒝 134704],
  [𝒝 190092, 𝒝 57997, 𝒝 29648, 𝒜 7630, 𝒜 5378, 𝒝 25777, 𝒝 7838, 𝒝 7838, 𝒝 25777, 𝒜 5378, 𝒜 7630, 𝒝 29648, 𝒝 57997, 𝒝 190092, 𝒝 228272, 𝒝 102895, 𝒝 106215, 𝒝 107001, 𝒝 38626, 𝒜 271068, 𝒜 1035355, 𝒜 277625, 𝒜 20348, 𝒝 85982, 𝒝 106956, 𝒝 118235, 𝒝 105495, 𝒝 191541]
]
private def Lam_g3 : List (List Int) := [
  [𝒝 190092, 𝒝 57997, 𝒝 29648, 𝒜 7630, 𝒜 5378, 𝒝 25777, 𝒝 7838, 𝒝 7838, 𝒝 25777, 𝒜 5378, 𝒜 7630, 𝒝 29648, 𝒝 57997, 𝒝 190092, 𝒝 191541, 𝒝 105495, 𝒝 118235, 𝒝 106956, 𝒝 85982, 𝒜 20348, 𝒜 277625, 𝒜 1035355, 𝒜 271068, 𝒝 38626, 𝒝 107001, 𝒝 106215, 𝒝 102895, 𝒝 228272],
  [𝒝 189884, 𝒝 80470, 𝒝 48033, 𝒝 7541, 𝒜 11549, 𝒝 21494, 𝒝 25777, 𝒝 25777, 𝒝 21494, 𝒜 11549, 𝒝 7541, 𝒝 48033, 𝒝 80470, 𝒝 189884, 𝒝 134704, 𝒝 118843, 𝒝 183181, 𝒝 148193, 𝒝 149126, 𝒝 146136, 𝒜 20348, 𝒜 271068, 𝒜 1615415, 𝒜 104337, 𝒝 144452, 𝒝 124673, 𝒝 120922, 𝒝 290289],
  [𝒝 198233, 𝒝 66414, 𝒝 54219, 𝒝 46326, 𝒝 12906, 𝒜 11549, 𝒜 5378, 𝒜 5378, 𝒜 11549, 𝒝 12906, 𝒝 46326, 𝒝 54219, 𝒝 66414, 𝒝 198233, 𝒝 34314, 𝒝 62827, 𝒝 185121, 𝒝 305865, 𝒝 201687, 𝒝 149126, 𝒝 85982, 𝒝 38626, 𝒜 104337, 𝒜 1700582, 𝒜 142442, 𝒝 70415, 𝒝 115652, 𝒝 306061],
  [𝒝 205249, 𝒝 65681, 𝒝 36779, 𝒝 26193, 𝒝 46326, 𝒝 7541, 𝒜 7630, 𝒜 7630, 𝒝 7541, 𝒝 46326, 𝒝 26193, 𝒝 36779, 𝒝 65681, 𝒝 205249, 𝒜 32724, 𝒝 8418, 𝒝 102784, 𝒝 244085, 𝒝 305865, 𝒝 148193, 𝒝 106956, 𝒝 107001, 𝒝 144452, 𝒜 142442, 𝒜 1548527, 𝒜 255420, 𝒝 9009, 𝒝 235725],
  [𝒝 183651, 𝒝 45009, 𝒝 22678, 𝒝 36779, 𝒝 54219, 𝒝 48033, 𝒝 29648, 𝒝 29648, 𝒝 48033, 𝒝 54219, 𝒝 36779, 𝒝 22678, 𝒝 45009, 𝒝 183651, 𝒝 48353, 𝒜 17404, 𝒝 13604, 𝒝 102784, 𝒝 185121, 𝒝 183181, 𝒝 118235, 𝒝 106215, 𝒝 124673, 𝒝 70415, 𝒜 255420, 𝒜 1055580, 𝒜 280294, 𝒜 66566],
  [𝒝 149396, 𝒝 47537, 𝒝 45009, 𝒝 65681, 𝒝 66414, 𝒝 80470, 𝒝 57997, 𝒝 57997, 𝒝 80470, 𝒝 66414, 𝒝 65681, 𝒝 45009, 𝒝 47537, 𝒝 149396, 𝒝 207292, 𝒝 17733, 𝒜 17404, 𝒝 8418, 𝒝 62827, 𝒝 118843, 𝒝 105495, 𝒝 102895, 𝒝 120922, 𝒝 115652, 𝒝 9009, 𝒜 280294, 𝒜 835087, 𝒜 568427],
  [𝒝 64844, 𝒝 149396, 𝒝 183651, 𝒝 205249, 𝒝 198233, 𝒝 189884, 𝒝 190092, 𝒝 190092, 𝒝 189884, 𝒝 198233, 𝒝 205249, 𝒝 183651, 𝒝 149396, 𝒝 64844, 𝒝 440722, 𝒝 207292, 𝒝 48353, 𝒜 32724, 𝒝 34314, 𝒝 134704, 𝒝 191541, 𝒝 228272, 𝒝 290289, 𝒝 306061, 𝒝 235725, 𝒜 66566, 𝒜 568427, 𝒜 2962784]
]
private def Lambda28 : List (List Int) := Lam_g0 ++ Lam_g1 ++ Lam_g2 ++ Lam_g3
private def dotL (xs ys : List Int) (acc : Int := 0) : Int :=
  match xs, ys with
  | x :: xs, y :: ys => dotL xs ys (acc + x * y)
  | _, _ => acc

private structure RowData where
  idx : Nat
  r0 : List Int
  r1 : List Int
  r2 : List Int
  r3 : List Int
  r4t : List Int
  r4b : List Int


private def buildRowsGo (idx : Nat) (l0 l1 l2 l3 l4t l4b : List (List Int)) : List RowData :=
  match l0, l1, l2, l3, l4t, l4b with
  | a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3, a4t :: t4t, a4b :: t4b =>
    { idx := idx, r0 := a0, r1 := a1, r2 := a2, r3 := a3, r4t := a4t, r4b := a4b } ::
    buildRowsGo (idx + 1) t0 t1 t2 t3 t4t t4b
  | _, _, _, _, _, _ => []

private def buildRows : List RowData :=
  buildRowsGo 0 V0 V1 V2 V3 V4top V4bot

private def allRows : List RowData := buildRows

private def checkPair (a b : RowData) : Bool :=
  let ri := a.idx / 7
  let rj := a.idx % 7
  let ci := b.idx / 7
  let cj := b.idx % 7
  let g0 := dotL a.r0 b.r0
  let g1 := dotL a.r1 b.r1
  let g2 := dotL a.r2 b.r2
  let g3 := dotL a.r3 b.r3
  let g400 := dotL a.r4t b.r4t
  let g401 := dotL a.r4t b.r4b
  let g410 := dotL a.r4b b.r4t
  let g411 := dotL a.r4b b.r4b
  let ciNeg := 13 - ci
  let cjNeg := 13 - cj
  let lamRow := match Lambda28.drop ri with | r :: _ => r | [] => []
  let lP_pos := getAt lamRow ci
  let lP_neg := getAt lamRow ciNeg
  let lQ_pos := getAt lamRow (14 + ci)
  let lQ_neg := getAt lamRow (14 + ciNeg)
  let sPpp := (g0 + g1) + (g2 + g3) + g400 + g411
  let sPpm := (g0 + g1) - (g2 + g3) - g400 + g411
  let sPmp := (g0 + g1) - (g2 + g3) + g400 - g411
  let sPmm := (g0 + g1) + (g2 + g3) - g400 - g411
  let sQpp := (g0 - g1) + (g2 - g3) + g401 + g410
  let sQpm := (g0 - g1) - (g2 - g3) + g401 - g410
  let sQmp := (g0 - g1) - (g2 - g3) - g401 + g410
  let sQmm := (g0 - g1) + (g2 - g3) - g401 - g410
  (M1Int ri rj ci cj - sPpp ≥ lP_pos) &&
  (M1Int ri rj ci cjNeg - sPpm ≥ lP_pos) &&
  (M1Int ri rj ciNeg cj - sPmp ≥ lP_neg) &&
  (M1Int ri rj ciNeg cjNeg - sPmm ≥ lP_neg) &&
  (M12Int ri rj ci cj - sQpp ≥ lQ_pos) &&
  (M12Int ri rj ci cjNeg - sQpm ≥ lQ_pos) &&
  (M12Int ri rj ciNeg cj - sQmp ≥ lQ_neg) &&
  (M12Int ri rj ciNeg cjNeg - sQmm ≥ lQ_neg)

private def checkSlice (start len : Nat) : Bool :=
  (allRows.drop start |>.take len).all fun a => allRows.all fun b => checkPair a b

private def sumRows (rs : List (List Int)) : Int :=
  match rs with
  | [] => 0
  | r :: rest => (r.foldl (· + ·) 0) + sumRows rest

-- ============================================================================
-- Section 6B: D4 SOS dual certificate, invariance, and final theorem
-- ============================================================================

private lemma sum_ok : sumRows Lam_g0 + sumRows Lam_g1 + sumRows Lam_g2 + sumRows Lam_g3 = 8560536 := by decide
private lemma chunk0 : checkSlice 0 7 = true := by decide
private lemma chunk1 : checkSlice 7 7 = true := by decide
private lemma chunk2 : checkSlice 14 7 = true := by decide
private lemma chunk3 : checkSlice 21 7 = true := by decide
private lemma chunk4 : checkSlice 28 7 = true := by decide
private lemma chunk5 : checkSlice 35 7 = true := by decide
private lemma chunk6 : checkSlice 42 7 = true := by decide

private def rowAt (M : List (List ℤ)) (r : ℕ) : List ℤ :=
  match M.drop r with
  | row :: _ => row
  | [] => []

private def matAt (M : List (List ℤ)) (r c : ℕ) : ℤ :=
  getAt (rowAt M r) c

private def rev14 (i : Fin 14) : Fin 14 := ⟨13 - i.1, by omega⟩
private def idx7 (i : Fin 14) : ℕ := if i.1 < 7 then i.1 else 13 - i.1
private def sgn7 (i : Fin 14) : ℤ := if i.1 < 7 then 1 else -1
private def idx49 (i j : Fin 14) : ℕ := idx7 i * 7 + idx7 j
private def sgnP (p : Bool) : ℤ := if p = false then 1 else -1

private def lamAt28 (p : Bool) (i : Fin 14) (q : Bool) (l : Fin 14) : ℤ :=
  matAt Lambda28 ((if p then 14 else 0) + i.1) ((if q then 14 else 0) + l.1)

private lemma V0_len : V0.length = 49 := by decide
private lemma V1_len : V1.length = 49 := by decide
private lemma V2_len : V2.length = 49 := by decide
private lemma V3_len : V3.length = 49 := by decide
private lemma V4top_len : V4top.length = 49 := by decide
private lemma V4bot_len : V4bot.length = 49 := by decide
private lemma V0_cols : V0.all (fun r => r.length == 17) = true := by decide
private lemma V1_cols : V1.all (fun r => r.length == 18) = true := by decide
private lemma V2_cols : V2.all (fun r => r.length == 16) = true := by decide
private lemma V3_cols : V3.all (fun r => r.length == 17) = true := by decide
private lemma V4top_cols : V4top.all (fun r => r.length == 34) = true := by decide
private lemma V4bot_cols : V4bot.all (fun r => r.length == 34) = true := by decide
private lemma Lam28_len : Lambda28.length = 28 := by decide
private lemma Lam28_cols : Lambda28.all (fun r => r.length == 28) = true := by decide

private lemma wxList_rev (i : Fin 14) : getAt wxList (13 - i.1) = getAt wxList i.1 := by
  fin_cases i <;> decide

private lemma exLoList_rev (i : Fin 15) : getAt exLoList (14 - i.1) = 10000 - getAt exHiList i.1 := by
  fin_cases i <;> decide

private lemma exHiList_rev (i : Fin 15) : getAt exHiList (14 - i.1) = 10000 - getAt exLoList i.1 := by
  fin_cases i <;> decide

private lemma eyList_rev (i : Fin 15) : getAt eyList (14 - i.1) = 10000 - getAt eyList i.1 := by
  fin_cases i <;> decide

private lemma ex_ordered (i : Fin 14) : getAt exLoList i.1 ≤ getAt exHiList (i.1 + 1) := by
  fin_cases i <;> decide

private lemma lamAt28_swap (p q : Bool) (i l : Fin 14) :
    lamAt28 (!p) i (!q) l = lamAt28 p i q l := by
  revert p q i l; decide

private lemma lamAt28_flipX (p q : Bool) (i l : Fin 14) :
    lamAt28 p (if p = false then rev14 i else i) q (if q = false then rev14 l else l) = lamAt28 p i q l := by
  revert p q i l; decide

private lemma lamAt28_flipY (p q : Bool) (i l : Fin 14) :
    lamAt28 p (if p = true then rev14 i else i) q (if q = true then rev14 l else l) = lamAt28 p i q l := by
  revert p q i l; decide

private lemma idx7_lt (i : Fin 14) : idx7 i < 7 := by
  unfold idx7; split_ifs <;> omega

private lemma idx49_lt (i j : Fin 14) : idx49 i j < 49 := by
  unfold idx49; have := idx7_lt i; have := idx7_lt j; omega

private lemma idx7_rev (i : Fin 14) : idx7 (rev14 i) = idx7 i := by
  unfold idx7 rev14; dsimp only; split_ifs <;> omega

private lemma sgn7_rev (i : Fin 14) : sgn7 (rev14 i) = -sgn7 i := by
  unfold sgn7 rev14; dsimp only; split_ifs <;> omega

private lemma sgnP_not (p : Bool) : sgnP (!p) = -sgnP p := by
  cases p <;> rfl

private lemma rowAt_succ (r : ℕ) (x : List ℤ) (xs : List (List ℤ)) :
    rowAt (x :: xs) (r + 1) = rowAt xs r := by
  simp [rowAt, 𝓭]

private lemma rowAt_length {M : List (List ℤ)} {d r : ℕ}
    (hall : M.all (fun row => row.length == d) = true) (hr : r < M.length) :
    (rowAt M r).length = d := by
  induction M generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    simp only [𝔂, 𝓒, beq_iff_eq] at hall
    cases r with
    | zero => simpa [rowAt] using hall.1
    | succ k =>
      rw [rowAt_succ]
      exact ih hall.2 (𝓥 hr)

private lemma dotL_eq_sum_acc : ∀ (n : ℕ) (xs ys : List ℤ),
    xs.length = n → ys.length = n → ∀ (acc : ℤ),
    dotL xs ys acc = acc + ∑ k : Fin n, getAt xs k.1 * getAt ys k.1 := by
  intro n
  induction n with
  | zero =>
    intro xs ys hxs hys acc
    cases xs <;> cases ys <;> simp [dotL] at hxs hys ⊢
  | succ m ih =>
    intro xs ys hxs hys acc
    rcases xs with _ | ⟨x, xt⟩ <;> rcases ys with _ | ⟨y, yt⟩
    · simp at hxs
    · simp at hxs
    · simp at hys
    · simp only [𝒵, 𝓑] at hxs hys
      rw [dotL, ih xt yt hxs hys (acc + x * y), Fin.sum_univ_succ]
      simp [getAt, Fin.val_succ]
      ring

private lemma dotL_eq_sum {n : ℕ} {xs ys : List ℤ} (hxs : xs.length = n) (hys : ys.length = n) :
    dotL xs ys 0 = ∑ k : Fin n, getAt xs k.1 * getAt ys k.1 := by
  rw [dotL_eq_sum_acc n xs ys hxs hys 0, zero_add]

private lemma list_take_add {α : Type*} : ∀ (L : List α) (a b : ℕ),
    L.take (a + b) = L.take a ++ (L.drop a).take b := by
  intro L a
  induction a generalizing L with
  | zero => intro b; simp
  | succ k ih =>
    intro b
    cases L with
    | nil => simp
    | cons x t =>
      rw [Nat.succ_add, 𝓬, 𝓬, 𝓭, ih t b, 𝕅]

private lemma list_all_iff_take7 {α : Type*} {L : List α} {P : α → Bool} (hlen : L.length = 49)
    (h0 : ((L.drop 0).take 7).all P = true)
    (h1 : ((L.drop 7).take 7).all P = true)
    (h2 : ((L.drop 14).take 7).all P = true)
    (h3 : ((L.drop 21).take 7).all P = true)
    (h4 : ((L.drop 28).take 7).all P = true)
    (h5 : ((L.drop 35).take 7).all P = true)
    (h6 : ((L.drop 42).take 7).all P = true) :
    L.all P = true := by
  have ht7 : (L.take 7).all P = true := by simpa using h0
  have ht14 : (L.take 14).all P = true := by
    rw [show (14 : ℕ) = 7 + 7 by rfl, list_take_add, 𝒺, ht7, h1]; rfl
  have ht21 : (L.take 21).all P = true := by
    rw [show (21 : ℕ) = 14 + 7 by rfl, list_take_add, 𝒺, ht14, h2]; rfl
  have ht28 : (L.take 28).all P = true := by
    rw [show (28 : ℕ) = 21 + 7 by rfl, list_take_add, 𝒺, ht21, h3]; rfl
  have ht35 : (L.take 35).all P = true := by
    rw [show (35 : ℕ) = 28 + 7 by rfl, list_take_add, 𝒺, ht28, h4]; rfl
  have ht42 : (L.take 42).all P = true := by
    rw [show (42 : ℕ) = 35 + 7 by rfl, list_take_add, 𝒺, ht35, h5]; rfl
  have ht49 : (L.take 49).all P = true := by
    rw [show (49 : ℕ) = 42 + 7 by rfl, list_take_add, 𝒺, ht42, h6]; rfl
  rwa [← hlen, 𝕂] at ht49

private lemma buildRowsGo_length : ∀ (m idx : ℕ) (l0 l1 l2 l3 l4t l4b : List (List ℤ)),
    l0.length = m → l1.length = m → l2.length = m →
    l3.length = m → l4t.length = m → l4b.length = m →
    (buildRowsGo idx l0 l1 l2 l3 l4t l4b).length = m := by
  intro m
  induction m with
  | zero =>
    intro idx l0 l1 l2 l3 l4t l4b h0 _ _ _ _ _
    cases l0 <;> simp at h0 ⊢
    simp [buildRowsGo]
  | succ m' ih =>
    intro idx l0 l1 l2 l3 l4t l4b h0 h1 h2 h3 h4t h4b
    rcases l0 with _ | ⟨a0, t0⟩; · simp at h0
    rcases l1 with _ | ⟨a1, t1⟩; · simp at h1
    rcases l2 with _ | ⟨a2, t2⟩; · simp at h2
    rcases l3 with _ | ⟨a3, t3⟩; · simp at h3
    rcases l4t with _ | ⟨a4t, t4t⟩; · simp at h4t
    rcases l4b with _ | ⟨a4b, t4b⟩; · simp at h4b
    simp only [𝒵, 𝓑] at h0 h1 h2 h3 h4t h4b
    simp only [buildRowsGo, 𝒵]
    rw [ih (idx + 1) t0 t1 t2 t3 t4t t4b h0 h1 h2 h3 h4t h4b]

private lemma buildRowsGo_get : ∀ (m idx : ℕ) (l0 l1 l2 l3 l4t l4b : List (List ℤ)) (k : ℕ)
    (h0 : l0.length = m) (h1 : l1.length = m) (h2 : l2.length = m)
    (h3 : l3.length = m) (h4t : l4t.length = m) (h4b : l4b.length = m)
    (hk : k < m),
    (buildRowsGo idx l0 l1 l2 l3 l4t l4b)[k]'(by
      rw [buildRowsGo_length m idx l0 l1 l2 l3 l4t l4b h0 h1 h2 h3 h4t h4b]; exact hk) =
      { idx := idx + k, r0 := rowAt l0 k, r1 := rowAt l1 k, r2 := rowAt l2 k,
        r3 := rowAt l3 k, r4t := rowAt l4t k, r4b := rowAt l4b k } := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ k _ _ _ _ _ _ hk; omega
  | succ m' ih =>
    intro idx l0 l1 l2 l3 l4t l4b k h0 h1 h2 h3 h4t h4b hk
    rcases l0 with _ | ⟨a0, t0⟩; · simp at h0
    rcases l1 with _ | ⟨a1, t1⟩; · simp at h1
    rcases l2 with _ | ⟨a2, t2⟩; · simp at h2
    rcases l3 with _ | ⟨a3, t3⟩; · simp at h3
    rcases l4t with _ | ⟨a4t, t4t⟩; · simp at h4t
    rcases l4b with _ | ⟨a4b, t4b⟩; · simp at h4b
    simp only [𝒵, 𝓑] at h0 h1 h2 h3 h4t h4b
    cases k with
    | zero => simp [buildRowsGo, rowAt]
    | succ k' =>
      have heq := ih (idx + 1) t0 t1 t2 t3 t4t t4b k' h0 h1 h2 h3 h4t h4b (𝓥 hk)
      simp only [buildRowsGo, 𝕃, heq]
      congr 1
      omega

private lemma allRows_length : allRows.length = 49 := by
  exact buildRowsGo_length 49 0 V0 V1 V2 V3 V4top V4bot V0_len V1_len V2_len V3_len V4top_len V4bot_len

private lemma allRows_get (r : Fin 49) :
    allRows[r.1]'(by rw [allRows_length]; exact r.2) =
      { idx := r.1, r0 := rowAt V0 r.1, r1 := rowAt V1 r.1, r2 := rowAt V2 r.1,
        r3 := rowAt V3 r.1, r4t := rowAt V4top r.1, r4b := rowAt V4bot r.1 } := by
  have heq := buildRowsGo_get 49 0 V0 V1 V2 V3 V4top V4bot r.1 V0_len V1_len V2_len V3_len V4top_len V4bot_len r.2
  simpa [allRows, buildRows] using heq

private lemma checkPair_all (r c : Fin 49) :
    checkPair
      { idx := r.1, r0 := rowAt V0 r.1, r1 := rowAt V1 r.1, r2 := rowAt V2 r.1,
        r3 := rowAt V3 r.1, r4t := rowAt V4top r.1, r4b := rowAt V4bot r.1 }
      { idx := c.1, r0 := rowAt V0 c.1, r1 := rowAt V1 c.1, r2 := rowAt V2 c.1,
        r3 := rowAt V3 c.1, r4t := rowAt V4top c.1, r4b := rowAt V4bot c.1 } = true := by
  have hall : allRows.all (fun a => allRows.all fun b => checkPair a b) = true :=
    list_all_iff_take7 allRows_length chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6
  have ha := 𝓶.mp hall (allRows[r.1]'(by rw [allRows_length]; exact r.2))
    (𝓵 _)
  have hb := 𝓶.mp ha (allRows[c.1]'(by rw [allRows_length]; exact c.2))
    (𝓵 _)
  rw [allRows_get r, allRows_get c] at hb
  exact hb

private lemma sumRows_append (xs ys : List (List ℤ)) :
    sumRows (xs ++ ys) = sumRows xs + sumRows ys := by
  induction xs with
  | nil => simp [sumRows]
  | cons a t ih => simp [sumRows, ih]; ring

private lemma foldl_add_eq_sum : ∀ (row : List ℤ) (acc : ℤ),
    row.foldl (· + ·) acc = acc + ∑ c : Fin row.length, getAt row c.1 := by
  intro row
  induction row with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    dsimp only [𝒵]
    rw [𝕄, ih (acc + x), Fin.sum_univ_succ]
    simp [getAt, Fin.val_succ]
    ring

private lemma sum_fin_congr {m n : ℕ} (h : m = n) (f : ℕ → ℤ) :
    (∑ i : Fin m, f i.1) = ∑ i : Fin n, f i.1 := by
  subst h; rfl

private lemma sumRows_eq_sum (rs : List (List ℤ)) (d : ℕ)
    (hd : rs.all (fun row => row.length == d) = true) :
    sumRows rs = ∑ r : Fin rs.length, ∑ c : Fin d, matAt rs r.1 c.1 := by
  induction rs with
  | nil => simp [sumRows]
  | cons row rest ih =>
    simp only [𝔂, 𝓒, beq_iff_eq] at hd
    dsimp only [𝒵]
    rw [sumRows, foldl_add_eq_sum, zero_add, ih hd.2, Fin.sum_univ_succ]
    congr 1
    exact sum_fin_congr hd.1 (fun c => getAt row c)

private lemma sum_lamAt28 :
    ∑ p : Bool, ∑ i : Fin 14, ∑ q : Bool, ∑ l : Fin 14, lamAt28 p i q l = 8560536 := by
  have hL : sumRows Lambda28 = 8560536 := by
    have h1 : Lambda28 = Lam_g0 ++ Lam_g1 ++ Lam_g2 ++ Lam_g3 := rfl
    rw [h1, sumRows_append, sumRows_append, sumRows_append]
    linarith [sum_ok]
  have hsum : sumRows Lambda28 = ∑ r : Fin 28, ∑ c : Fin 28, matAt Lambda28 r.1 c.1 := by
    rw [sumRows_eq_sum Lambda28 28 Lam28_cols]
    exact sum_fin_congr Lam28_len (fun r => ∑ c : Fin 28, matAt Lambda28 r c.1)
  have hsplit_28 : ∀ f : ℕ → ℤ,
      (∑ r : Fin 28, f r.1) = ∑ p : Bool, ∑ i : Fin 14, f ((if p then 14 else 0) + i.1) := fun f => by
    have h28 : (∑ r : Fin (14 + 14), f r.1) = (∑ i : Fin 14, f i.1) + ∑ i : Fin 14, f (14 + i.1) := by
      rw [Fin.sum_univ_add]
      simp [Fin.val_castAdd]
      refine 𝒠 rfl fun i _ => ?_
      rw [𝔆]
    rw [show (28 : ℕ) = 14 + 14 by rfl, h28, 𝓍]
    simp only [𝕆, ↓reduceIte, zero_add]
    ring
  rw [← hL, hsum, hsplit_28 (fun r => ∑ c : Fin 28, matAt Lambda28 r c.1)]
  refine 𝒠 rfl fun p _ => 𝒠 rfl fun i _ => ?_
  exact (hsplit_28 (fun c => matAt Lambda28 ((if p then 14 else 0) + i.1) c)).symm

private def vec0 (k : Fin 17) : Idx → ℤ | (_, i, j) => matAt V0 (idx49 i j) k.1
private def vec1 (k : Fin 18) : Idx → ℤ | (p, i, j) => sgnP p * matAt V1 (idx49 i j) k.1
private def vec2 (k : Fin 16) : Idx → ℤ | (_, i, j) => sgn7 i * sgn7 j * matAt V2 (idx49 i j) k.1
private def vec3 (k : Fin 17) : Idx → ℤ | (p, i, j) => sgnP p * sgn7 i * sgn7 j * matAt V3 (idx49 i j) k.1
private def vec4a (k : Fin 34) : Idx → ℤ
  | (p, i, j) => if p = false then sgn7 j * matAt V4top (idx49 i j) k.1 else sgn7 i * matAt V4bot (idx49 i j) k.1
private def vec4b (k : Fin 34) : Idx → ℤ
  | (p, i, j) => if p = false then sgn7 i * matAt V4bot (idx49 i j) k.1 else sgn7 j * matAt V4top (idx49 i j) k.1

private def S_int (a b : Idx) : ℤ :=
  (∑ k : Fin 17, vec0 k a * vec0 k b) +
  (∑ k : Fin 18, vec1 k a * vec1 k b) +
  (∑ k : Fin 16, vec2 k a * vec2 k b) +
  (∑ k : Fin 17, vec3 k a * vec3 k b) +
  (∑ k : Fin 34, vec4a k a * vec4a k b) +
  (∑ k : Fin 34, vec4b k a * vec4b k b)

private lemma quad_outer_nonneg {m : ℕ} (v : Fin m → Idx → ℤ) (z : Idx → ℝ) :
    0 ≤ ∑ a : Idx, ∑ b : Idx, z a * z b * ((∑ k : Fin m, v k a * v k b : ℤ) : ℝ) := by
  have h1 : (∑ a : Idx, ∑ b : Idx, z a * z b * ((∑ k : Fin m, v k a * v k b : ℤ) : ℝ)) =
      ∑ k : Fin m, (∑ a : Idx, z a * (v k a : ℝ)) ^ 2 := by
    push_cast
    simp_rw [𝒦]
    have h2 : ∑ a : Idx, ∑ b : Idx, ∑ k : Fin m, z a * z b * ((v k a : ℝ) * v k b) =
        ∑ k : Fin m, ∑ a : Idx, ∑ b : Idx, (z a * (v k a : ℝ)) * (z b * (v k b : ℝ)) := by
      calc ∑ a : Idx, ∑ b : Idx, ∑ k : Fin m, z a * z b * ((v k a : ℝ) * v k b)
          = ∑ a : Idx, ∑ k : Fin m, ∑ b : Idx, z a * z b * ((v k a : ℝ) * v k b) := 𝒠 rfl fun _ _ => 𝓃
        _ = ∑ k : Fin m, ∑ a : Idx, ∑ b : Idx, z a * z b * ((v k a : ℝ) * v k b) := 𝓃
        _ = ∑ k : Fin m, ∑ a : Idx, ∑ b : Idx, (z a * (v k a : ℝ)) * (z b * (v k b : ℝ)) := by
            refine 𝒠 rfl fun k _ => 𝒠 rfl fun a _ => 𝒠 rfl fun b _ => by ring
    rw [h2]
    refine 𝒠 rfl fun k _ => ?_
    rw [sq, 𝔊]
  rw [h1]
  exact 𝔡 fun k _ => sq_nonneg _

private lemma S_int_psd (z : Idx → ℝ) :
    0 ≤ ∑ a : Idx, ∑ b : Idx, z a * z b * (S_int a b : ℝ) := by
  have hsplit : (∑ a : Idx, ∑ b : Idx, z a * z b * (S_int a b : ℝ)) =
      (∑ a : Idx, ∑ b : Idx, z a * z b * ((∑ k : Fin 17, vec0 k a * vec0 k b : ℤ) : ℝ)) +
      (∑ a : Idx, ∑ b : Idx, z a * z b * ((∑ k : Fin 18, vec1 k a * vec1 k b : ℤ) : ℝ)) +
      (∑ a : Idx, ∑ b : Idx, z a * z b * ((∑ k : Fin 16, vec2 k a * vec2 k b : ℤ) : ℝ)) +
      (∑ a : Idx, ∑ b : Idx, z a * z b * ((∑ k : Fin 17, vec3 k a * vec3 k b : ℤ) : ℝ)) +
      (∑ a : Idx, ∑ b : Idx, z a * z b * ((∑ k : Fin 34, vec4a k a * vec4a k b : ℤ) : ℝ)) +
      (∑ a : Idx, ∑ b : Idx, z a * z b * ((∑ k : Fin 34, vec4b k a * vec4b k b : ℤ) : ℝ)) := by
    simp only [S_int, Int.cast_add, mul_add, 𝒩]
  rw [hsplit]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (quad_outer_nonneg vec0 z) (quad_outer_nonneg vec1 z))
    (quad_outer_nonneg vec2 z)) (quad_outer_nonneg vec3 z))
    (quad_outer_nonneg vec4a z)) (quad_outer_nonneg vec4b z)

private def gSwap : Idx → Idx
  | (p, i, j) => (!p, i, j)

private def gFlipX : Idx → Idx
  | (false, i, j) => (false, rev14 i, j)
  | (true, i, j) => (true, i, rev14 j)

private def gFlipY : Idx → Idx
  | (false, i, j) => (false, i, rev14 j)
  | (true, i, j) => (true, rev14 i, j)

private lemma gFlipY_eq (a : Idx) : gFlipY a = gSwap (gFlipX (gSwap a)) := by
  rcases a with ⟨p, i, j⟩; cases p <;> rfl

private lemma S_int_gSwap (a b : Idx) : S_int (gSwap a) (gSwap b) = S_int a b := by
  rcases a with ⟨p, i, j⟩; rcases b with ⟨q, l, k⟩
  simp only [S_int, gSwap, vec0, vec1, vec2, vec3, vec4a, vec4b, sgnP_not]
  have h1 : ∀ (x y : ℤ), (-x) * (-y) = x * y := fun _ _ => by ring
  have h1s : ∑ x : Fin 18, (-sgnP p * matAt V1 (idx49 i j) x.1) * (-sgnP q * matAt V1 (idx49 l k) x.1) =
      ∑ x : Fin 18, (sgnP p * matAt V1 (idx49 i j) x.1) * (sgnP q * matAt V1 (idx49 l k) x.1) := by
    refine 𝒠 rfl fun _ _ => by ring
  have h3s : ∑ x : Fin 17, (-sgnP p * sgn7 i * sgn7 j * matAt V3 (idx49 i j) x.1) *
      (-sgnP q * sgn7 l * sgn7 k * matAt V3 (idx49 l k) x.1) =
      ∑ x : Fin 17, (sgnP p * sgn7 i * sgn7 j * matAt V3 (idx49 i j) x.1) *
      (sgnP q * sgn7 l * sgn7 k * matAt V3 (idx49 l k) x.1) := by
    refine 𝒠 rfl fun _ _ => by ring
  rw [h1s, h3s]
  cases p <;> cases q <;> simp <;> ring

private lemma S_int_gFlipX (a b : Idx) : S_int (gFlipX a) (gFlipX b) = S_int a b := by
  rcases a with ⟨p, i, j⟩; rcases b with ⟨q, l, k⟩
  have hfx_0 : ∀ (x : Fin 17) (a' : Idx), vec0 x (gFlipX a') = vec0 x a' := fun x ⟨p', i', j'⟩ => by
    cases p' <;> simp [gFlipX, vec0, idx49, idx7_rev]
  have hfx_1 : ∀ (x : Fin 18) (a' : Idx), vec1 x (gFlipX a') = vec1 x a' := fun x ⟨p', i', j'⟩ => by
    cases p' <;> simp [gFlipX, vec1, idx49, idx7_rev]
  have hfx_2 : ∀ (x : Fin 16) (a' : Idx), vec2 x (gFlipX a') = -vec2 x a' := fun x ⟨p', i', j'⟩ => by
    cases p' <;> simp [gFlipX, vec2, idx49, idx7_rev, sgn7_rev]
  have hfx_3 : ∀ (x : Fin 17) (a' : Idx), vec3 x (gFlipX a') = -vec3 x a' := fun x ⟨p', i', j'⟩ => by
    cases p' <;> simp [gFlipX, vec3, idx49, idx7_rev, sgn7_rev]
  have hfx_4a : ∀ (x : Fin 34) (a' : Idx), vec4a x (gFlipX a') = vec4a x a' := fun x ⟨p', i', j'⟩ => by
    cases p' <;> simp [gFlipX, vec4a, idx49, idx7_rev]
  have hfx_4b : ∀ (x : Fin 34) (a' : Idx), vec4b x (gFlipX a') = -vec4b x a' := fun x ⟨p', i', j'⟩ => by
    cases p' <;> simp [gFlipX, vec4b, idx49, idx7_rev, sgn7_rev]
  simp only [S_int, hfx_0, hfx_1, hfx_2, hfx_3, hfx_4a, hfx_4b, neg_mul_neg]

private lemma S_int_gFlipY (a b : Idx) : S_int (gFlipY a) (gFlipY b) = S_int a b := by
  rw [gFlipY_eq a, gFlipY_eq b, S_int_gSwap, S_int_gFlipX, S_int_gSwap]

private lemma distIv_comm {alo ahi blo bhi : ℤ} (ha : alo ≤ ahi) (hb : blo ≤ bhi) :
    distIv alo ahi blo bhi = distIv blo bhi alo ahi := by
  unfold distIv; split_ifs <;> omega

private lemma maxdistIv_comm (alo ahi blo bhi : ℤ) :
    maxdistIv blo bhi alo ahi = maxdistIv alo ahi blo bhi := by
  unfold maxdistIv
  dsimp only
  have h1 : 𝒬 (blo - ahi) = 𝒬 (ahi - blo) := by omega
  have h2 : 𝒬 (bhi - alo) = 𝒬 (alo - bhi) := by omega
  rw [h1, h2, apply_ite 𝒝, apply_ite 𝒝]
  simp only [𝓉]
  split_ifs <;> omega

private lemma distIv_reflect (C : ℤ) {alo ahi blo bhi : ℤ} (ha : alo ≤ ahi) (hb : blo ≤ bhi) :
    distIv (C - ahi) (C - alo) (C - bhi) (C - blo) = distIv alo ahi blo bhi := by
  unfold distIv; split_ifs <;> omega

private lemma maxdistIv_reflect (C alo ahi blo bhi : ℤ) :
    maxdistIv (C - ahi) (C - alo) (C - bhi) (C - blo) = maxdistIv alo ahi blo bhi := by
  unfold maxdistIv
  dsimp only
  have h1 : 𝒬 ((C - ahi) - (C - blo)) = 𝒬 (ahi - blo) := by omega
  have h2 : 𝒬 ((C - alo) - (C - bhi)) = 𝒬 (alo - bhi) := by omega
  rw [h1, h2, apply_ite 𝒝, apply_ite 𝒝]
  simp only [𝓉]
  split_ifs <;> omega

private lemma distIv_le_maxdistIv {alo ahi blo bhi : ℤ} (ha : alo ≤ ahi) (hb : blo ≤ bhi) :
    distIv alo ahi blo bhi ≤ maxdistIv alo ahi blo bhi := by
  unfold distIv maxdistIv
  dsimp only
  rw [apply_ite 𝒝]
  simp only [𝓉]
  split_ifs <;> omega

private lemma M12Int_swap (i j l k : Fin 14) :
    M12Int l.1 k.1 i.1 j.1 = M12Int i.1 j.1 l.1 k.1 := by
  unfold M12Int
  dsimp only
  have h1 : distIv (getAt exLoList l.1) (getAt exHiList (l.1 + 1)) (getAt eyList j.1) (getAt eyList (j.1 + 1)) =
      distIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt exLoList l.1) (getAt exHiList (l.1 + 1)) :=
    distIv_comm (ex_ordered l) (eyList_mono j)
  have h2 : maxdistIv (getAt exLoList l.1) (getAt exHiList (l.1 + 1)) (getAt eyList j.1) (getAt eyList (j.1 + 1)) =
      maxdistIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt exLoList l.1) (getAt exHiList (l.1 + 1)) :=
    maxdistIv_comm _ _ _ _
  have h3 : distIv (getAt eyList k.1) (getAt eyList (k.1 + 1)) (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) =
      distIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt eyList k.1) (getAt eyList (k.1 + 1)) :=
    distIv_comm (eyList_mono k) (ex_ordered i)
  have h4 : maxdistIv (getAt eyList k.1) (getAt eyList (k.1 + 1)) (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) =
      maxdistIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt eyList k.1) (getAt eyList (k.1 + 1)) :=
    maxdistIv_comm _ _ _ _
  rw [h1, h2, h3, h4]
  set dxMin := distIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt eyList k.1) (getAt eyList (k.1 + 1))
  set dxMax := maxdistIv (getAt exLoList i.1) (getAt exHiList (i.1 + 1)) (getAt eyList k.1) (getAt eyList (k.1 + 1))
  set dyMin := distIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt exLoList l.1) (getAt exHiList (l.1 + 1))
  set dyMax := maxdistIv (getAt eyList j.1) (getAt eyList (j.1 + 1)) (getAt exLoList l.1) (getAt exHiList (l.1 + 1))
  have hdx_ord : dxMin ≤ dxMax := distIv_le_maxdistIv (ex_ordered i) (eyList_mono k)
  have hdy_ord : dyMin ≤ dyMax := distIv_le_maxdistIv (eyList_mono j) (ex_ordered l)
  by_cases hc : dxMax ≥ dyMin ∧ dyMax ≥ dxMin
  · have hc' : dyMax ≥ dxMin ∧ dxMax ≥ dyMin := ⟨hc.2, hc.1⟩
    rw [if_pos hc', if_pos hc]
  · have hc' : ¬(dyMax ≥ dxMin ∧ dxMax ≥ dyMin) := fun h => hc ⟨h.2, h.1⟩
    rw [if_neg hc', if_neg hc]
    by_cases hlt : dxMax < dyMin
    · have hnot : ¬(dyMax < dxMin) := by omega
      simp only [hlt, hnot, ↓reduceIte]
      congr 1
      ring
    · have hlt' : dyMax < dxMin := by omega
      simp only [hlt, hlt', ↓reduceIte]
      congr 1
      ring

private lemma M_int_gSwap (a b : Idx) : M_int (gSwap a) (gSwap b) = M_int a b := by
  rcases a with ⟨p, i, j⟩; rcases b with ⟨q, l, k⟩
  cases p <;> cases q
  · rfl
  · exact M12Int_swap i j l k
  · exact M12Int_swap l k i j
  · rfl

private lemma M_int_gFlipX (a b : Idx) : M_int (gFlipX a) (gFlipX b) = M_int a b := by
  have hexlo : ∀ m : Fin 14, getAt exLoList (rev14 m).1 = 10000 - getAt exHiList (m.1 + 1) := fun m => by
    have := exLoList_rev ⟨m.1 + 1, by omega⟩
    simpa [rev14, show 14 - (m.1 + 1) = 13 - m.1 by omega] using this
  have hexhi : ∀ m : Fin 14, getAt exHiList ((rev14 m).1 + 1) = 10000 - getAt exLoList m.1 := fun m => by
    have := exHiList_rev ⟨m.1, by omega⟩
    simpa [rev14, show (13 - m.1) + 1 = 14 - m.1 by omega] using this
  have heylo : ∀ m : Fin 14, getAt eyList (rev14 m).1 = 10000 - getAt eyList (m.1 + 1) := fun m => by
    have := eyList_rev ⟨m.1 + 1, by omega⟩
    simpa [rev14, show 14 - (m.1 + 1) = 13 - m.1 by omega] using this
  have heyhi : ∀ m : Fin 14, getAt eyList ((rev14 m).1 + 1) = 10000 - getAt eyList m.1 := fun m => by
    have := eyList_rev ⟨m.1, by omega⟩
    simpa [rev14, show (13 - m.1) + 1 = 14 - m.1 by omega] using this
  have hwx : ∀ m : Fin 14, getAt wxList (rev14 m).1 = getAt wxList m.1 := fun m => by
    simpa [rev14] using wxList_rev m
  rcases a with ⟨p, i, j⟩; rcases b with ⟨q, l, k⟩
  cases p <;> cases q
  · simp only [gFlipX, M_int, M1Int, hexlo, hexhi, hwx, maxdistIv_reflect]
  · simp only [gFlipX, M_int, M12Int, hexlo, hexhi, heylo, heyhi, hwx,
      maxdistIv_reflect]
    rw [distIv_reflect 10000 (ex_ordered i) (eyList_mono k)]
  · simp only [gFlipX, M_int, M12Int, hexlo, hexhi, heylo, heyhi, hwx,
      maxdistIv_reflect]
    rw [distIv_reflect 10000 (ex_ordered l) (eyList_mono j)]
  · simp only [gFlipX, M_int, M1Int, heylo, heyhi]
    rw [distIv_reflect 10000 (eyList_mono j) (eyList_mono k)]

private lemma M_int_gFlipY (a b : Idx) : M_int (gFlipY a) (gFlipY b) = M_int a b := by
  rw [gFlipY_eq a, gFlipY_eq b, M_int_gSwap, M_int_gFlipX, M_int_gSwap]

private lemma S_int_formula_base (i j : Fin 14) (hi : i.1 < 7) (hj : j.1 < 7) (q : Bool) (ci cj : Fin 14) :
    let r : ℕ := i.1 * 7 + j.1
    let c : ℕ := idx49 ci cj
    let aR : RowData := { idx := r, r0 := rowAt V0 r, r1 := rowAt V1 r, r2 := rowAt V2 r,
                          r3 := rowAt V3 r, r4t := rowAt V4top r, r4b := rowAt V4bot r }
    let bR : RowData := { idx := c, r0 := rowAt V0 c, r1 := rowAt V1 c, r2 := rowAt V2 c,
                          r3 := rowAt V3 c, r4t := rowAt V4top c, r4b := rowAt V4bot c }
    let g0 := dotL aR.r0 bR.r0
    let g1 := dotL aR.r1 bR.r1
    let g2 := dotL aR.r2 bR.r2
    let g3 := dotL aR.r3 bR.r3
    let g400 := dotL aR.r4t bR.r4t
    let g401 := dotL aR.r4t bR.r4b
    let g410 := dotL aR.r4b bR.r4t
    let g411 := dotL aR.r4b bR.r4b
    let fi := sgn7 ci
    let fj := sgn7 cj
    S_int (false, i, j) (q, ci, cj) =
      if q = false then (g0 + g1) + fi * fj * (g2 + g3) + fj * g400 + fi * g411
      else (g0 - g1) + fi * fj * (g2 - g3) + fi * g401 + fj * g410 := by
  intro r c aR bR g0 g1 g2 g3 g400 g401 g410 g411 fi fj
  have hr_lt : r < 49 := by dsimp [r]; omega
  have hc_lt : c < 49 := idx49_lt ci cj
  have hr_eq : idx49 i j = r := by simp [idx49, idx7, hi, hj, r]
  have hsi : sgn7 i = 1 := by simp [sgn7, hi]
  have hsj : sgn7 j = 1 := by simp [sgn7, hj]
  have hsp : sgnP false = 1 := rfl
  have hg0 : g0 = ∑ k : Fin 17, matAt V0 r k.1 * matAt V0 c k.1 :=
    dotL_eq_sum (rowAt_length V0_cols (V0_len ▸ hr_lt)) (rowAt_length V0_cols (V0_len ▸ hc_lt))
  have hg1 : g1 = ∑ k : Fin 18, matAt V1 r k.1 * matAt V1 c k.1 :=
    dotL_eq_sum (rowAt_length V1_cols (V1_len ▸ hr_lt)) (rowAt_length V1_cols (V1_len ▸ hc_lt))
  have hg2 : g2 = ∑ k : Fin 16, matAt V2 r k.1 * matAt V2 c k.1 :=
    dotL_eq_sum (rowAt_length V2_cols (V2_len ▸ hr_lt)) (rowAt_length V2_cols (V2_len ▸ hc_lt))
  have hg3 : g3 = ∑ k : Fin 17, matAt V3 r k.1 * matAt V3 c k.1 :=
    dotL_eq_sum (rowAt_length V3_cols (V3_len ▸ hr_lt)) (rowAt_length V3_cols (V3_len ▸ hc_lt))
  have hg400 : g400 = ∑ k : Fin 34, matAt V4top r k.1 * matAt V4top c k.1 :=
    dotL_eq_sum (rowAt_length V4top_cols (V4top_len ▸ hr_lt)) (rowAt_length V4top_cols (V4top_len ▸ hc_lt))
  have hg401 : g401 = ∑ k : Fin 34, matAt V4top r k.1 * matAt V4bot c k.1 :=
    dotL_eq_sum (rowAt_length V4top_cols (V4top_len ▸ hr_lt)) (rowAt_length V4bot_cols (V4bot_len ▸ hc_lt))
  have hg410 : g410 = ∑ k : Fin 34, matAt V4bot r k.1 * matAt V4top c k.1 :=
    dotL_eq_sum (rowAt_length V4bot_cols (V4bot_len ▸ hr_lt)) (rowAt_length V4top_cols (V4top_len ▸ hc_lt))
  have hg411 : g411 = ∑ k : Fin 34, matAt V4bot r k.1 * matAt V4bot c k.1 :=
    dotL_eq_sum (rowAt_length V4bot_cols (V4bot_len ▸ hr_lt)) (rowAt_length V4bot_cols (V4bot_len ▸ hc_lt))
  dsimp only [S_int, vec0, vec1, vec2, vec3, vec4a, vec4b]
  rw [hr_eq, hsi, hsj, hsp]
  cases q
  · simp only [sgnP, ↓reduceIte]
    rw [← hg0, show (∑ k : Fin 18, (1 * matAt V1 r k.1) * (1 * matAt V1 c k.1)) = g1 by
      rw [hg1]; refine 𝒠 rfl fun _ _ => by ring]
    rw [show (∑ k : Fin 16, (1 * 1 * matAt V2 r k.1) * (fi * fj * matAt V2 c k.1)) = fi * fj * g2 by
      rw [hg2, 𝒦]; refine 𝒠 rfl fun _ _ => by ring]
    rw [show (∑ k : Fin 17, (1 * 1 * 1 * matAt V3 r k.1) * (1 * fi * fj * matAt V3 c k.1)) = fi * fj * g3 by
      rw [hg3, 𝒦]; refine 𝒠 rfl fun _ _ => by ring]
    rw [show (∑ k : Fin 34, (1 * matAt V4top r k.1) * (fj * matAt V4top c k.1)) = fj * g400 by
      rw [hg400, 𝒦]; refine 𝒠 rfl fun _ _ => by ring]
    rw [show (∑ k : Fin 34, (1 * matAt V4bot r k.1) * (fi * matAt V4bot c k.1)) = fi * g411 by
      rw [hg411, 𝒦]; refine 𝒠 rfl fun _ _ => by ring]
    ring
  · simp only [sgnP, 𝓌, ↓reduceIte]
    rw [← hg0, show (∑ k : Fin 18, (1 * matAt V1 r k.1) * (-1 * matAt V1 c k.1)) = -g1 by
      rw [hg1, ← 𝓚]; refine 𝒠 rfl fun _ _ => by ring]
    rw [show (∑ k : Fin 16, (1 * 1 * matAt V2 r k.1) * (fi * fj * matAt V2 c k.1)) = fi * fj * g2 by
      rw [hg2, 𝒦]; refine 𝒠 rfl fun _ _ => by ring]
    rw [show (∑ k : Fin 17, (1 * 1 * 1 * matAt V3 r k.1) * (-1 * fi * fj * matAt V3 c k.1)) = -(fi * fj * g3) by
      rw [hg3, 𝒦, ← 𝓚]; refine 𝒠 rfl fun _ _ => by ring]
    rw [show (∑ k : Fin 34, (1 * matAt V4top r k.1) * (fi * matAt V4bot c k.1)) = fi * g401 by
      rw [hg401, 𝒦]; refine 𝒠 rfl fun _ _ => by ring]
    rw [show (∑ k : Fin 34, (1 * matAt V4bot r k.1) * (fj * matAt V4top c k.1)) = fj * g410 by
      rw [hg410, 𝒦]; refine 𝒠 rfl fun _ _ => by ring]
    ring

private lemma M_int_sub_S_int_ge_lam_base (i j : Fin 14) (hi : i.1 < 7) (hj : j.1 < 7)
    (b : Idx) :
    lamAt28 false i b.1 b.2.1 ≤ M_int (false, i, j) b - S_int (false, i, j) b := by
  rcases b with ⟨q, ci, cj⟩
  let r : ℕ := i.1 * 7 + j.1
  let c : ℕ := idx49 ci cj
  have hr_lt : r < 49 := by dsimp [r]; omega
  have hc_lt : c < 49 := idx49_lt ci cj
  have hchk := checkPair_all ⟨r, hr_lt⟩ ⟨c, hc_lt⟩
  dsimp only [checkPair] at hchk
  simp only [𝓒, decide_eq_true_eq] at hchk
  have hri : r / 7 = i.1 := by dsimp [r]; omega
  have hrj : r % 7 = j.1 := by dsimp [r]; omega
  have hci : c / 7 = idx7 ci := by dsimp [c, idx49]; have := idx7_lt cj; omega
  have hcj : c % 7 = idx7 cj := by dsimp [c, idx49]; have := idx7_lt cj; omega
  rw [hri, hrj, hci, hcj] at hchk
  have hsf := S_int_formula_base i j hi hj q ci cj
  dsimp only [r, c] at hsf
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  cases q
  · simp only [↓reduceIte] at hsf
    by_cases hci7 : ci.1 < 7 <;> by_cases hcj7 : cj.1 < 7
    · have hci_eq : idx7 ci = ci.1 := if_pos hci7
      have hcj_eq : idx7 cj = cj.1 := if_pos hcj7
      have hfi : sgn7 ci = 1 := if_pos hci7
      have hfj : sgn7 cj = 1 := if_pos hcj7
      simp only [hci_eq, hcj_eq] at h1
      rw [hfi, hfj] at hsf
      have heq : (dotL (rowAt V0 r) (rowAt V0 c) + dotL (rowAt V1 r) (rowAt V1 c) +
          (dotL (rowAt V2 r) (rowAt V2 c) + dotL (rowAt V3 r) (rowAt V3 c)) +
          dotL (rowAt V4top r) (rowAt V4top c) + dotL (rowAt V4bot r) (rowAt V4bot c)) =
          S_int (false, i, j) (false, ci, cj) := by rw [hsf]; ring
      rw [heq] at h1
      simpa [M_int, lamAt28, matAt, rowAt] using h1
    · have hci_eq : idx7 ci = ci.1 := if_pos hci7
      have hcj_eq : idx7 cj = 13 - cj.1 := if_neg hcj7
      have hcjn : 13 - (13 - cj.1) = cj.1 := by omega
      have hfi : sgn7 ci = 1 := if_pos hci7
      have hfj : sgn7 cj = -1 := if_neg hcj7
      simp only [hci_eq, hcj_eq, hcjn] at h2
      rw [hfi, hfj] at hsf
      have heq : (dotL (rowAt V0 r) (rowAt V0 c) + dotL (rowAt V1 r) (rowAt V1 c) -
          (dotL (rowAt V2 r) (rowAt V2 c) + dotL (rowAt V3 r) (rowAt V3 c)) -
          dotL (rowAt V4top r) (rowAt V4top c) + dotL (rowAt V4bot r) (rowAt V4bot c)) =
          S_int (false, i, j) (false, ci, cj) := by rw [hsf]; ring
      rw [heq] at h2
      simpa [M_int, lamAt28, matAt, rowAt] using h2
    · have hci_eq : idx7 ci = 13 - ci.1 := if_neg hci7
      have hcj_eq : idx7 cj = cj.1 := if_pos hcj7
      have hcin : 13 - (13 - ci.1) = ci.1 := by omega
      have hfi : sgn7 ci = -1 := if_neg hci7
      have hfj : sgn7 cj = 1 := if_pos hcj7
      simp only [hci_eq, hcj_eq, hcin] at h3
      rw [hfi, hfj] at hsf
      have heq : (dotL (rowAt V0 r) (rowAt V0 c) + dotL (rowAt V1 r) (rowAt V1 c) -
          (dotL (rowAt V2 r) (rowAt V2 c) + dotL (rowAt V3 r) (rowAt V3 c)) +
          dotL (rowAt V4top r) (rowAt V4top c) - dotL (rowAt V4bot r) (rowAt V4bot c)) =
          S_int (false, i, j) (false, ci, cj) := by rw [hsf]; ring
      rw [heq] at h3
      simpa [M_int, lamAt28, matAt, rowAt] using h3
    · have hci_eq : idx7 ci = 13 - ci.1 := if_neg hci7
      have hcj_eq : idx7 cj = 13 - cj.1 := if_neg hcj7
      have hcin : 13 - (13 - ci.1) = ci.1 := by omega
      have hcjn : 13 - (13 - cj.1) = cj.1 := by omega
      have hfi : sgn7 ci = -1 := if_neg hci7
      have hfj : sgn7 cj = -1 := if_neg hcj7
      simp only [hci_eq, hcj_eq, hcin, hcjn] at h4
      rw [hfi, hfj] at hsf
      have heq : (dotL (rowAt V0 r) (rowAt V0 c) + dotL (rowAt V1 r) (rowAt V1 c) +
          (dotL (rowAt V2 r) (rowAt V2 c) + dotL (rowAt V3 r) (rowAt V3 c)) -
          dotL (rowAt V4top r) (rowAt V4top c) - dotL (rowAt V4bot r) (rowAt V4bot c)) =
          S_int (false, i, j) (false, ci, cj) := by rw [hsf]; ring
      rw [heq] at h4
      simpa [M_int, lamAt28, matAt, rowAt] using h4
  · simp only [𝓌, ↓reduceIte] at hsf
    by_cases hci7 : ci.1 < 7 <;> by_cases hcj7 : cj.1 < 7
    · have hci_eq : idx7 ci = ci.1 := if_pos hci7
      have hcj_eq : idx7 cj = cj.1 := if_pos hcj7
      have hfi : sgn7 ci = 1 := if_pos hci7
      have hfj : sgn7 cj = 1 := if_pos hcj7
      simp only [hci_eq, hcj_eq] at h5
      rw [hfi, hfj] at hsf
      have heq : (dotL (rowAt V0 r) (rowAt V0 c) - dotL (rowAt V1 r) (rowAt V1 c) +
          (dotL (rowAt V2 r) (rowAt V2 c) - dotL (rowAt V3 r) (rowAt V3 c)) +
          dotL (rowAt V4top r) (rowAt V4bot c) + dotL (rowAt V4bot r) (rowAt V4top c)) =
          S_int (false, i, j) (true, ci, cj) := by rw [hsf]; ring
      rw [heq] at h5
      simpa [M_int, lamAt28, matAt, rowAt] using h5
    · have hci_eq : idx7 ci = ci.1 := if_pos hci7
      have hcj_eq : idx7 cj = 13 - cj.1 := if_neg hcj7
      have hcjn : 13 - (13 - cj.1) = cj.1 := by omega
      have hfi : sgn7 ci = 1 := if_pos hci7
      have hfj : sgn7 cj = -1 := if_neg hcj7
      simp only [hci_eq, hcj_eq, hcjn] at h6
      rw [hfi, hfj] at hsf
      have heq : (dotL (rowAt V0 r) (rowAt V0 c) - dotL (rowAt V1 r) (rowAt V1 c) -
          (dotL (rowAt V2 r) (rowAt V2 c) - dotL (rowAt V3 r) (rowAt V3 c)) +
          dotL (rowAt V4top r) (rowAt V4bot c) - dotL (rowAt V4bot r) (rowAt V4top c)) =
          S_int (false, i, j) (true, ci, cj) := by rw [hsf]; ring
      rw [heq] at h6
      simpa [M_int, lamAt28, matAt, rowAt] using h6
    · have hci_eq : idx7 ci = 13 - ci.1 := if_neg hci7
      have hcj_eq : idx7 cj = cj.1 := if_pos hcj7
      have hcin : 13 - (13 - ci.1) = ci.1 := by omega
      have hfi : sgn7 ci = -1 := if_neg hci7
      have hfj : sgn7 cj = 1 := if_pos hcj7
      simp only [hci_eq, hcj_eq, hcin] at h7
      rw [hfi, hfj] at hsf
      have heq : (dotL (rowAt V0 r) (rowAt V0 c) - dotL (rowAt V1 r) (rowAt V1 c) -
          (dotL (rowAt V2 r) (rowAt V2 c) - dotL (rowAt V3 r) (rowAt V3 c)) -
          dotL (rowAt V4top r) (rowAt V4bot c) + dotL (rowAt V4bot r) (rowAt V4top c)) =
          S_int (false, i, j) (true, ci, cj) := by rw [hsf]; ring
      rw [heq] at h7
      simpa [M_int, lamAt28, matAt, rowAt] using h7
    · have hci_eq : idx7 ci = 13 - ci.1 := if_neg hci7
      have hcj_eq : idx7 cj = 13 - cj.1 := if_neg hcj7
      have hcin : 13 - (13 - ci.1) = ci.1 := by omega
      have hcjn : 13 - (13 - cj.1) = cj.1 := by omega
      have hfi : sgn7 ci = -1 := if_neg hci7
      have hfj : sgn7 cj = -1 := if_neg hcj7
      simp only [hci_eq, hcj_eq, hcin, hcjn] at h8
      rw [hfi, hfj] at hsf
      have heq : (dotL (rowAt V0 r) (rowAt V0 c) - dotL (rowAt V1 r) (rowAt V1 c) +
          (dotL (rowAt V2 r) (rowAt V2 c) - dotL (rowAt V3 r) (rowAt V3 c)) -
          dotL (rowAt V4top r) (rowAt V4bot c) - dotL (rowAt V4bot r) (rowAt V4top c)) =
          S_int (false, i, j) (true, ci, cj) := by rw [hsf]; ring
      rw [heq] at h8
      simpa [M_int, lamAt28, matAt, rowAt] using h8

private lemma M_int_sub_S_int_ge_lam (a b : Idx) :
    lamAt28 a.1 a.2.1 b.1 b.2.1 ≤ M_int a b - S_int a b := by
  have hstep1 : ∀ a' b' : Idx, a'.1 = false →
      lamAt28 a'.1 a'.2.1 b'.1 b'.2.1 ≤ M_int a' b' - S_int a' b' := by
    rintro ⟨p', i', j'⟩ b' hp'
    subst hp'
    by_cases hi : i'.1 < 7 <;> by_cases hj : j'.1 < 7
    · exact M_int_sub_S_int_ge_lam_base i' j' hi hj b'
    · have hjrev : (rev14 j').1 < 7 := by dsimp [rev14]; omega
      have hbase := M_int_sub_S_int_ge_lam_base i' (rev14 j') hi hjrev (gFlipY b')
      have hlam : lamAt28 false i' (gFlipY b').1 (gFlipY b').2.1 = lamAt28 false i' b'.1 b'.2.1 := by
        rcases b' with ⟨q, ci, cj⟩
        cases q
        · rfl
        · simpa [gFlipY] using lamAt28_flipY false true i' ci
      have hms : M_int (false, i', rev14 j') (gFlipY b') - S_int (false, i', rev14 j') (gFlipY b') =
          M_int (false, i', j') b' - S_int (false, i', j') b' := by
        change M_int (gFlipY (false, i', j')) (gFlipY b') - S_int (gFlipY (false, i', j')) (gFlipY b') = _
        rw [M_int_gFlipY, S_int_gFlipY]
      linarith
    · have hirev : (rev14 i').1 < 7 := by dsimp [rev14]; omega
      have hbase := M_int_sub_S_int_ge_lam_base (rev14 i') j' hirev hj (gFlipX b')
      have hlam : lamAt28 false (rev14 i') (gFlipX b').1 (gFlipX b').2.1 = lamAt28 false i' b'.1 b'.2.1 := by
        rcases b' with ⟨q, ci, cj⟩
        cases q
        · simpa [gFlipX] using lamAt28_flipX false false i' ci
        · simpa [gFlipX] using lamAt28_flipX false true i' ci
      have hms : M_int (false, rev14 i', j') (gFlipX b') - S_int (false, rev14 i', j') (gFlipX b') =
          M_int (false, i', j') b' - S_int (false, i', j') b' := by
        change M_int (gFlipX (false, i', j')) (gFlipX b') - S_int (gFlipX (false, i', j')) (gFlipX b') = _
        rw [M_int_gFlipX, S_int_gFlipX]
      linarith
    · have hirev : (rev14 i').1 < 7 := by dsimp [rev14]; omega
      have hjrev : (rev14 j').1 < 7 := by dsimp [rev14]; omega
      have hbase := M_int_sub_S_int_ge_lam_base (rev14 i') (rev14 j') hirev hjrev (gFlipY (gFlipX b'))
      have hlam : lamAt28 false (rev14 i') (gFlipY (gFlipX b')).1 (gFlipY (gFlipX b')).2.1 =
          lamAt28 false i' b'.1 b'.2.1 := by
        rcases b' with ⟨q, ci, cj⟩
        cases q
        · simpa [gFlipX, gFlipY] using lamAt28_flipX false false i' ci
        · have hfx := lamAt28_flipX false true i' ci
          have hfy := lamAt28_flipY false true (rev14 i') ci
          simp only [𝓌, ↓reduceIte] at hfx
          simp only [↓reduceIte] at hfy
          simpa [gFlipX, gFlipY] using hfy.trans hfx
      have hms : M_int (false, rev14 i', rev14 j') (gFlipY (gFlipX b')) -
          S_int (false, rev14 i', rev14 j') (gFlipY (gFlipX b')) =
          M_int (false, i', j') b' - S_int (false, i', j') b' := by
        change M_int (gFlipY (gFlipX (false, i', j'))) (gFlipY (gFlipX b')) -
          S_int (gFlipY (gFlipX (false, i', j'))) (gFlipY (gFlipX b')) = _
        rw [M_int_gFlipY, M_int_gFlipX, S_int_gFlipY, S_int_gFlipX]
      linarith
  rcases a with ⟨p, i, j⟩
  cases p
  · exact hstep1 (false, i, j) b rfl
  · have hb := hstep1 (false, i, j) (gSwap b) rfl
    have hlam : lamAt28 false i (gSwap b).1 (gSwap b).2.1 = lamAt28 true i b.1 b.2.1 := by
      rcases b with ⟨q, ci, cj⟩
      have hsw := lamAt28_swap true q i ci
      simpa [gSwap] using hsw
    have hms : M_int (false, i, j) (gSwap b) - S_int (false, i, j) (gSwap b) =
        M_int (true, i, j) b - S_int (true, i, j) b := by
      change M_int (gSwap (true, i, j)) (gSwap b) - S_int (gSwap (true, i, j)) (gSwap b) = _
      rw [M_int_gSwap, S_int_gSwap]
    linarith

private lemma energyRat_lower_bound {z : Idx → ℝ} (hz0 : ∀ a, 0 ≤ z a)
    (hzsum : ∀ p : Bool, ∀ i : Fin 14, ∑ j : Fin 14, z (p, i, j) = 1) :
    8560536 ≤ ∑ a : Idx, ∑ b : Idx, z a * z b * (M_int a b : ℝ) := by
  have hge_pt : ∀ a b : Idx,
      z a * z b * ((S_int a b : ℝ) + (lamAt28 a.1 a.2.1 b.1 b.2.1 : ℝ)) ≤
      z a * z b * (M_int a b : ℝ) := fun a b => by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hz0 a) (hz0 b))
    have h1 : (S_int a b + lamAt28 a.1 a.2.1 b.1 b.2.1 : ℝ) ≤ (M_int a b : ℝ) := by
      exact_mod_cast show S_int a b + lamAt28 a.1 a.2.1 b.1 b.2.1 ≤ M_int a b by
        linarith [M_int_sub_S_int_ge_lam a b]
    exact h1
  have hsplit : (∑ a : Idx, ∑ b : Idx, z a * z b * ((S_int a b : ℝ) + (lamAt28 a.1 a.2.1 b.1 b.2.1 : ℝ))) =
      (∑ a : Idx, ∑ b : Idx, z a * z b * (S_int a b : ℝ)) +
      (∑ a : Idx, ∑ b : Idx, z a * z b * (lamAt28 a.1 a.2.1 b.1 b.2.1 : ℝ)) := by
    simp only [mul_add, 𝒩]
  have hsum_le := 𝓋 fun a (_ : a ∈ 𝒳) => 𝓋 fun b (_ : b ∈ 𝒳) => hge_pt a b
  have hlam_sum : (∑ a : Idx, ∑ b : Idx, z a * z b * (lamAt28 a.1 a.2.1 b.1 b.2.1 : ℝ)) = 8560536 := by
    have h1 : (∑ a : Idx, ∑ b : Idx, z a * z b * (lamAt28 a.1 a.2.1 b.1 b.2.1 : ℝ)) =
        ∑ p : Bool, ∑ i : Fin 14, ∑ q : Bool, ∑ l : Fin 14, (lamAt28 p i q l : ℝ) := by
      simp only [𝓙]
      refine 𝒠 rfl fun p _ => 𝒠 rfl fun i _ => ?_
      have hinner : ∀ j : Fin 14,
          (∑ q : Bool, ∑ l : Fin 14, ∑ k : Fin 14,
            z (p, i, j) * z (q, l, k) * (lamAt28 p i q l : ℝ)) =
          z (p, i, j) * ∑ q : Bool, ∑ l : Fin 14, (lamAt28 p i q l : ℝ) := fun j => by
        rw [𝒦]
        refine 𝒠 rfl fun q _ => ?_
        rw [𝒦]
        refine 𝒠 rfl fun l _ => ?_
        calc (∑ k : Fin 14, z (p, i, j) * z (q, l, k) * (lamAt28 p i q l : ℝ))
            = ∑ k : Fin 14, (z (p, i, j) * (lamAt28 p i q l : ℝ)) * z (q, l, k) := by
              refine 𝒠 rfl fun k _ => by ring
          _ = (z (p, i, j) * (lamAt28 p i q l : ℝ)) * ∑ k : Fin 14, z (q, l, k) := by
              rw [← 𝒦]
          _ = z (p, i, j) * (lamAt28 p i q l : ℝ) := by rw [hzsum q l, mul_one]
      simp_rw [hinner, ← 𝓸, hzsum p i, one_mul]
    rw [h1]
    exact_mod_cast sum_lamAt28
  linarith [hsum_le, hsplit, hlam_sum, S_int_psd z]

end Erdos1043WeakProof

theorem OMA.solution : type_of% @Erdos1043.erdos_1043.variants.weak := by
  intro f hf hd
  by_cases h1 : 𝒯 ((ℝ ∙ (1 : ℂ)).orthogonalProjectionOnto '' Erdos1043.levelSet f) ≤ 3.3
  · exact ⟨1, norm_one, h1⟩
  · by_cases hI : 𝒯 ((ℝ ∙ 𝒹).orthogonalProjectionOnto '' Erdos1043.levelSet f) ≤ 3.3
    · exact ⟨𝒹, 𝓱, hI⟩
    · exfalso
      push Not at h1 hI
      rw [volume_projection_one] at h1
      rw [volume_projection_I] at hI
      have hK := isCompact_levelSet hf hd
      have hReFin : 𝒯 (𝒡 '' Erdos1043.levelSet f) ≠ ⊤ :=
        (hK.image 𝒤).measure_lt_top.ne
      have hImFin : 𝒯 (𝒢 '' Erdos1043.levelSet f) ≠ ⊤ :=
        (hK.image 𝒥).measure_lt_top.ne
      have h33_nn : (3.3 : NNReal) = 33 / 10 := by norm_num
      have h33_eq : (3.3 : ENNReal) = ((33 / 10 : NNReal) : ENNReal) := by
        rw [← h33_nn]
        rfl
      have h33_fin : (3.3 : ENNReal) ≠ ⊤ := by
        rw [h33_eq]
        exact 𝔕
      have h33_real : (3.3 : ENNReal).toReal = (3.3 : ℝ) := by
        rw [h33_eq, 𝔔]
        norm_num
      have hReGt : (3.3 : ℝ) < (𝒯 (𝒡 '' Erdos1043.levelSet f)).toReal := by
        rw [← h33_real]
        exact 𝓗 h33_fin hReFin |>.mpr h1
      have hImGt : (3.3 : ℝ) < (𝒯 (𝒢 '' Erdos1043.levelSet f)).toReal := by
        rw [← h33_real]
        exact 𝓗 h33_fin hImFin |>.mpr hI
      obtain ⟨z₀, -, hy_mem, hu_mem, hm_y, hm_u, hE_ub⟩ := energyRat_upper_bound hf hd hReGt hImGt
      have hge := energyRat_ge_M_int hm_y hm_u hy_mem hu_mem
      have hlb := energyRat_lower_bound
        (zVec_nonneg (yFn (Erdos1043.levelSet f) z₀) (uFn (Erdos1043.levelSet f) z₀))
        (zVec_row_sum hy_mem hu_mem hm_y hm_u)
      linarith
