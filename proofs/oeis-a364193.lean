import OMAStatements.S_oeis_a364193
import Mathlib
open Complex renaming exp → 𝒦,norm_real → 𝒬,norm_exp → 𝓁,norm_exp_I_mul_ofReal → 𝓂,exp_nat_mul → 𝓆,ofReal_re → 𝓌,exp_add → 𝓔,ofReal_neg → 𝓚,I_sq → 𝓣,norm_I → 𝓬,continuous_ofReal → 𝓯,re_ofReal_mul → 𝓸,ofReal_prod → 𝓽,conj_ofReal → 𝓾,ofReal_exp → 𝔀,sub_re → 𝔍,one_re → 𝔎,real_smul → 𝔩,re → 𝔪,ofReal_sum → 𝔫,ofReal_sin → 𝔬,ofReal_inv → 𝔭,ofReal_im → 𝔮,ofReal_cos → 𝔯,norm_conj → 𝔰,normSq_eq_norm_sq → 𝔱,normSq_add_mul_I → 𝔲,mul_im → 𝔳,log_re → 𝔴,log_I → 𝔵,exp_sum → 𝔶,exp_ofReal_mul_I_re → 𝔷,exp_mul_I → 𝔸,exp_eq_exp_iff_exists_int → 𝔹,exp_conj → 𝔾,exp_bound → 𝕀,continuous_re → 𝕁,conj_I → 𝕂,abs_re_le_norm → 𝕃,I_re → 𝕄,I_im → 𝕆
open Fintype renaming card → 𝓇,card_pos → 𝔈,card_le_of_injective → 𝔨
open Function renaming comp → 𝒸,Injective → 𝓼,comp_def → 𝓿,onFun → 𝔧
open Multiset renaming replicate → 𝒥,count_replicate → 𝒶,count_add → 𝒾,mem_add → 𝓀,eq_of_mem_replicate → 𝓃,mem_of_mem_erase → 𝓊,mem_cons → 𝓋,count_singleton → 𝓍,sum_add → 𝓎,insert_eq_cons → 𝓏,count_eq_zero → 𝓑,cons_erase → 𝓙,sum_cons → 𝓠,one_le_count_iff_mem → 𝓧,le_iff_exists_add → 𝓪,cons_inj_right → 𝓰,sum_replicate → 𝓲,le_sum_of_mem → 𝓳,mem_toFinset → 𝓴,le_iff_count → 𝓵,toFinset_nonempty → 𝔛,sum_zero → 𝔜,subset_of_le → 𝔞,mem_singleton → 𝔟,mem_cons_self → 𝔡,le_count_iff_replicate_le → 𝔢,le_add_right → 𝔣,count_cons_self → 𝔤,count_cons_of_ne → 𝔥,count_cons → 𝔦
open Nat renaming ceil_pos → 𝓘,mul_le_mul_left → 𝓥,ceil_lt_add_one → 𝓦,cast_sub → 𝓨,factorial → 𝓹,le_ceil → 𝔂,sub_le → 𝔉,add_sub_cancel → 𝔊,succ_ne_zero → 𝔑,succ_pos → 𝔘
open Nat.Partition renaming ext → 𝓅,parts → 𝓒,restricted → 𝔙,hasProd_powerSeriesMk_card_restricted → 𝔚
open Real renaming exp → 𝒜,sqrt → 𝒞,exp_pos → 𝒩,norm_eq_abs → 𝒪,norm_of_nonneg → 𝒯,cos → 𝒰,sqrt_pos → 𝒱,add_one_le_exp → 𝒲,exp_add → 𝒳,pi_pos → 𝒴,mul_self_sqrt → 𝒵,continuous_sqrt → 𝒷,exp_le_exp → 𝒹,sqrt_mul → 𝒻,exp_zero → 𝒽,sq_sqrt → 𝒿,hasDerivAt_exp → 𝓈,exp_neg → 𝓉,sqrt_one → 𝓐,pi_gt_three → 𝓓,tendsto_pow_mul_exp_neg_atTop_nhds_zero → 𝓖,sin_sq_add_cos_sq → 𝓗,norm_exp_I_mul_ofReal_sub_one_le → 𝓛,exp_lt_one_iff → 𝓜,exp_nat_mul → 𝓩,pow_div_factorial_le_exp → 𝓭,cos_le_one → 𝓮,sin → 𝓱,sqrt_div → 𝓶,pi_lt_d2 → 𝓷,tendsto_sqrt_atTop → 𝓺,differentiable_exp → 𝓻,one_lt_exp_iff → 𝔄,exp_le_one_iff → 𝔅,continuous_exp → 𝔇,sqrt_nonneg → 𝔏,exp_lt_exp → 𝔐,log → 𝔓,sqrt_zero → 𝔔,exp_sum → 𝔗,tendsto_exp_neg_atTop_nhds_zero → 𝕎,sqrt_sq → 𝕏,sqrt_lt' → 𝕐,sqrt_eq_rpow → 𝕒,rpow_def_of_pos → 𝕓,pi_gt_d2 → 𝕔,one_sub_inv_le_log_of_pos → 𝕕,one_le_exp → 𝕖,neg_one_le_cos → 𝕗,log_nonneg → 𝕘,log_le_sub_one_of_pos → 𝕙,hasSum_pow_div_log_of_abs_lt_one → 𝕚,exp_sub → 𝕛,exp_one_lt_d9 → 𝕜,exp_one_gt_d9 → 𝕝,exp_log → 𝕞,deriv_exp → 𝕟,cos_sub → 𝕠,cos_one_le → 𝕡,cos_nonpos_of_pi_div_two_le_of_le → 𝕢,cos_le_one_sub_mul_cos_sq → 𝕣,cos_le_cos_of_nonneg_of_le_pi → 𝕤,abs_le_sqrt → 𝕥,abs_exp_sub_one_sub_id_le → 𝕦
open Set renaming self_mem_Ici → 𝓫,indicator_of_mem → 𝔃,uIoc_of_le → 𝔖


namespace QDist

open Finset Filter MeasureTheory
open scoped Topology Real

noncomputable def g (x : ℝ) : ℝ := 𝔓        (1 + 𝒜        (-x))
noncomputable def κ : ℝ := π ^ 2 / 12

lemma κ_pos : 0 < κ := by unfold κ; positivity

lemma g_cont : Continuous g := by
  unfold g
  exact Continuous.log (by fun_prop) (fun x => by positivity)
lemma g_nonneg (x : ℝ) : 0 ≤ g x := 𝕘               (by have := 𝒩            (-x); linarith)
lemma g_le (x : ℝ) : g x ≤ 𝒜        (-x) := by
  have := 𝕙                          (show 0 < 1 + 𝒜        (-x) by positivity)
  unfold g; linarith
lemma alt_sum : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) κ := by
  have h2 := hasSum_zeta_two
  have h1 : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 h2
    simpa using this
  have hs : Summable (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := by
    refine Summable.of_norm ?_
    refine h1.summable.congr fun m => ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, 𝒯                   (by positivity)]
  -- difference = 2 * even-index part
  have hd : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (π ^ 2 / 6 - ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := h1.sub hs.hasSum
  have he : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (0 + 1/2 * (π ^ 2 / 6)) := by
    refine HasSum.even_add_odd ?_ ?_
    · have : (fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2 - (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 2) =
          fun _ => 0 := by
        ext k; rw [pow_mul]; norm_num
      rw [this]; exact hasSum_zero
    · have e : (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 -
          (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) = fun k : ℕ => 1/2 * (1 / ((k:ℝ) + 1) ^ 2) := by
        ext k
        have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hp]
        have : (k:ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [show (2 * (k:ℝ) + 1 + 1) = 2 * ((k:ℝ) + 1) by ring]
        field_simp; norm_num
      rw [e]; exact h1.mul_left (1/2)
  have := hd.unique he
  have hv : ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 = κ := by unfold κ; linarith
  rw [← hv]; exact hs.hasSum

lemma g_integral : ∫ x in Set.Ioi (0:ℝ), g x = κ := by
  have hF : ∀ m : ℕ, IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ m * 𝒜        (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) (Set.Ioi 0) := by
    intro m
    exact ((integrableOn_exp_mul_Ioi (show -((m:ℝ)+1) < 0 by
      have : (0:ℝ) ≤ m := by positivity
      linarith) 0).const_mul _).div_const _
  have hval : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), 𝒜        (-((m:ℝ)+1) * x) = 1 / ((m:ℝ) + 1) := by
    intro m
    rw [integral_exp_mul_Ioi (by have : (0:ℝ) ≤ m := by positivity
                                 linarith)]
    rw [mul_zero, 𝒽            , neg_div_neg_eq]
  have h := hasSum_integral_of_summable_integral_norm hF (by
    have hsum : Summable (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) := by
      have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
      simpa using this.summable
    refine hsum.congr fun m => ?_
    have e : ∀ x : ℝ, ‖(-1 : ℝ) ^ m * 𝒜        (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)‖ =
        𝒜        (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) := by
      intro x
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        𝒯                   (𝒩            _).le, 𝒯                   (by positivity)]
    simp only [e]
    rw [integral_div, hval]
    field_simp)
  have e1 : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), (-1 : ℝ) ^ m * 𝒜        (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 := by
    intro m
    rw [integral_div, integral_const_mul, hval]
    field_simp
  simp only [e1] at h
  have e2 : ∫ x in Set.Ioi (0:ℝ), ∑' m : ℕ, (-1 : ℝ) ^ m * 𝒜        (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      ∫ x in Set.Ioi (0:ℝ), g x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hlt : 𝒜        (-x) < 1 := by
      rw [← 𝒽            ]; exact 𝔐.2               (by linarith)
    have := 𝕚                                     (x := -𝒜        (-x)) (by
      rw [abs_neg, abs_of_pos (𝒩            _)]; exact hlt)
    have h3 := this.neg
    rw [neg_neg, sub_neg_eq_add] at h3
    refine HasSum.tsum_eq ?_
    have e3 : (fun m : ℕ => (-1 : ℝ) ^ m * 𝒜        (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) =
        fun m : ℕ => -((-𝒜        (-x)) ^ (m+1) / ((m:ℝ) + 1)) := by
      ext m
      rw [neg_pow (𝒜        (-x)) (m+1), ← 𝓩               , pow_succ (-1 : ℝ)]
      push_cast
      rw [show ((m:ℝ)+1) * -x = -((m:ℝ)+1) * x by ring]; ring
    rw [e3]; exact h3
  rw [← e2]
  exact h.unique alt_sum

lemma prod_diff (N : ℕ) (a b : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ range N, a i - ∏ i ∈ range N, b i‖ ≤ ∑ i ∈ range N, ‖a i - b i‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hpb : ‖∏ i ∈ range N, b i‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb i)
    calc _ = ‖(∏ i ∈ range N, a i - ∏ i ∈ range N, b i) * a N + (∏ i ∈ range N, b i) * (a N - b N)‖ := by
          congr 1; ring
      _ ≤ ‖∏ i ∈ range N, a i - ∏ i ∈ range N, b i‖ * ‖a N‖ + ‖∏ i ∈ range N, b i‖ * ‖a N - b N‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · exact (mul_le_of_le_one_right (norm_nonneg _) (ha N)).trans ih
          · exact mul_le_of_le_one_left (norm_nonneg _) hpb


lemma int_exp (m : ℤ) : ∫ θ in (-π)..π, 𝒦           (Complex.I * m * θ) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (Complex.I * m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : 𝒦           (Complex.I * m * (π : ℝ)) = 𝒦           (Complex.I * m * ((-π : ℝ) : ℂ)) := by
      rw [𝔹                                ]
      exact ⟨m, by push_cast; ring⟩
    rw [this, sub_self, zero_div]


/-!  Fermi function -/

noncomputable def P (y : ℝ) : ℝ := 1 / (1 + 𝒜        y)
noncomputable def r (y : ℝ) : ℝ := P y * (1 - P y)

lemma P_cont : Continuous P := by
  unfold P; exact continuous_const.div (by fun_prop) (fun y => by positivity)
lemma g_deriv (y : ℝ) : HasDerivAt g (-P y) y := by
  have h0 : HasDerivAt (fun y : ℝ => 1 + 𝒜        (-y)) (𝒜        (-y) * (-1)) y :=
    ((hasDerivAt_neg y).exp).const_add 1
  have h := h0.log (by positivity)
  refine (show HasDerivAt g _ y from h).congr_deriv ?_
  unfold P
  rw [𝓉           ]
  have := 𝒩            y
  field_simp
  ring

/-!  Riemann sums -/

lemma riemann (h β : ℝ → ℝ) (hc : Continuous h) (hβ : ∀ x y, 0 ≤ x → x ≤ y → |h y - h x| ≤ β y - β x)
    (s : ℝ) (hs : 0 < s) (n : ℕ) :
    |∑ i ∈ range n, s * h (s * (i + 1)) - ∫ u in (0:ℝ)..(s * n), h u| ≤ s * (β (s * n) - β 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : ∀ a b, IntervalIntegrable h volume a b := fun a b => hc.intervalIntegrable a b
    rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (s * n)) (hi (s * n) (s * ((n + 1 : ℕ) : ℝ)))]
    have hle : s * n ≤ s * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hlen : s * ((n + 1 : ℕ) : ℝ) - s * n = s := by push_cast; ring
    have hb : |s * h (s * (n + 1)) - ∫ u in (s * n)..(s * ((n + 1 : ℕ) : ℝ)), h u| ≤ s * (β (s * ((n + 1 : ℕ) : ℝ)) - β (s * n)) := by
      have e : s * h (s * (n + 1)) = ∫ u in (s * n)..(s * ((n + 1 : ℕ) : ℝ)), h (s * (n + 1)) := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
      rw [e, ← intervalIntegral.integral_sub (by simp) (hi _ _), ← 𝒪               ]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := β (s * ((n + 1 : ℕ) : ℝ)) - β (s * n)) fun u hu => ?_).trans ?_
      · rw [𝔖              hle] at hu
        have h0 : 0 ≤ s * n := by positivity
        have h1 := hβ u (s * ((n + 1 : ℕ) : ℝ)) (by linarith [hu.1]) hu.2
        have h2 := hβ (s * n) u h0 hu.1.le
        have h3 := abs_nonneg (h u - h (s * n))
        rw [𝒪               ]
        rw [show s * ((n:ℝ) + 1) = s * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        linarith
      · rw [hlen, abs_of_pos hs, mul_comm]
    have := abs_le.1 ih
    have := abs_le.1 hb
    rw [abs_le]
    constructor <;> push_cast at * <;> linarith

/-!  the integrals -/

noncomputable def Dd (ℓ x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, g (u - ℓ)

lemma Dd_deriv (ℓ x : ℝ) : HasDerivAt (Dd ℓ) (g (x - ℓ)) x := by
  have hc : Continuous fun u => g (u - ℓ) := g_cont.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma g_tail (x : ℝ) : κ - 𝒜        (-x) ≤ ∫ v in (0:ℝ)..x, g v ∧ (0 ≤ x → ∫ v in (0:ℝ)..x, g v ≤ κ) := by
  have hi : ∀ a, IntegrableOn g (Set.Ioi a) := fun a => by
    refine Integrable.mono' (integrableOn_exp_neg_Ioi a) g_cont.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [𝒯                   (g_nonneg x)]; exact g_le x
  have e : (∫ v in (0:ℝ)..x, g v) + ∫ v in Set.Ioi x, g v = κ := by
    rw [← g_integral]
    exact intervalIntegral.integral_interval_add_Ioi (hi 0) (hi x)
  have h1 : ∫ v in Set.Ioi x, g v ≤ 𝒜        (-x) := by
    rw [← integral_exp_neg_Ioi x]
    exact setIntegral_mono (hi x) (integrableOn_exp_neg_Ioi x) fun v => g_le v
  have h2 : 0 ≤ ∫ v in Set.Ioi x, g v := setIntegral_nonneg measurableSet_Ioi fun v _ => g_nonneg v
  constructor
  · linarith
  · intro _; linarith

lemma int_uP (ℓ x : ℝ) : ∫ u in (0:ℝ)..x, u * P (u - ℓ) = Dd ℓ x - x * g (x - ℓ) := by
  have hc : Continuous fun u => u * P (u - ℓ) := by have := P_cont; fun_prop
  have hd : ∀ u ∈ Set.uIcc 0 x, HasDerivAt (fun u => Dd ℓ u - u * g (u - ℓ)) (u * P (u - ℓ)) u := by
    intro u _
    have h1 : HasDerivAt (fun u => g (u - ℓ)) (-P (u - ℓ)) u := (g_deriv (u - ℓ)).comp_sub_const u ℓ
    refine ((Dd_deriv ℓ u).sub ((hasDerivAt_id u).mul h1)).congr_deriv ?_
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [Dd]

section sums
variable (ℓ s : ℝ) (hs : 0 < s) (n : ℕ)
include hs

lemma sum_exp : s * ∑ i ∈ range n, 𝒜        (-(s * (i + 1)) / 4) ≤ 4 := by
  have h : ∀ i ∈ range n, s * 𝒜        (-(s * (i + 1)) / 4) ≤ 4 * 𝒜        (-(s * i) / 4) - 4 * 𝒜        (-(s * ((i + 1 : ℕ) : ℝ)) / 4) := by
    intro i _
    have e : 𝒜        (-(s * i) / 4) = 𝒜        (-(s * (i + 1)) / 4) * 𝒜        (s / 4) := by
      rw [← 𝒳           ]; congr 1; ring
    have := 𝒲                   (s / 4)
    have hp := 𝒩            (-(s * (i + 1)) / 4)
    rw [e]
    push_cast
    nlinarith
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_range_sub' (fun i : ℕ => 4 * 𝒜        (-(s * (i:ℝ)) / 4))]
  simp
  positivity

end sums

/-!  Bose functions -/

/-- `u/(e^u-1)`, value `1` at `0` -/
noncomputable def h1 (u : ℝ) : ℝ := (dslope 𝒜        0 u)⁻¹

lemma ds_pos (u : ℝ) : 0 < dslope 𝒜        0 u := by
  by_cases h : u = 0
  · subst h; simp
  · rw [dslope_of_ne _ h, slope_def_field, 𝒽            , sub_zero]
    rcases lt_or_gt_of_ne h with h | h
    · exact div_pos_of_neg_of_neg (by have : 𝒜        u < 𝒜        0 := 𝔐.2               h; rw [𝒽            ] at this; linarith) h
    · exact div_pos (by have := 𝔄.2                   h; linarith) h

lemma h1_eq (u : ℝ) (h : u ≠ 0) : h1 u = u / (𝒜        u - 1) := by
  unfold h1; rw [dslope_of_ne _ h, slope_def_field, 𝒽            , sub_zero, inv_div]
lemma h1_zero : h1 0 = 1 := by unfold h1; simp
lemma h1_pos (u : ℝ) : 0 < h1 u := inv_pos.2 (ds_pos u)
lemma h1_cont : Continuous h1 := by
  unfold h1
  have : Continuous (dslope 𝒜        0) := by
    rw [← continuousOn_univ]
    exact (continuousOn_dslope (by simp)).2 ⟨𝔇.continuousOn                  , 𝓻.differentiableAt                      ⟩
  exact this.inv₀ fun u => (ds_pos u).ne'

noncomputable def bm (u : ℝ) : ℝ := 1 / (𝒜        u - 1)
noncomputable def br (u : ℝ) : ℝ := bm u * (1 + bm u)
noncomputable def h2 (u : ℝ) : ℝ := h1 u ^ 2 * 𝒜        u

lemma em_pos (u : ℝ) (h : 0 < u) : 0 < 𝒜        u - 1 := by have := 𝔄.2                   h; linarith
lemma bm_pos (u : ℝ) (h : 0 < u) : 0 < bm u := one_div_pos.2 (em_pos u h)
lemma h1_bm (u : ℝ) (h : 0 < u) : h1 u = u * bm u := by rw [h1_eq u h.ne']; unfold bm; ring
lemma h2_br (u : ℝ) (h : 0 < u) : h2 u = u ^ 2 * br u := by
  have := (em_pos u h).ne'
  unfold h2 br; rw [h1_bm u h]; unfold bm; field_simp; ring
lemma h2_cont : Continuous h2 := by unfold h2; have := h1_cont; fun_prop
lemma h2_pos (u : ℝ) : 0 < h2 u := by have := h1_pos u; unfold h2; positivity

lemma bm_deriv (u : ℝ) (h : 0 < u) : HasDerivAt bm (-br u) u := by
  have h0 := (em_pos u h).ne'
  have hd := ((𝓈                   u).sub_const 1).inv h0
  refine (show HasDerivAt bm _ u from hd.congr_of_eventuallyEq (Eventually.of_forall fun z => by unfold bm; rw [one_div]; rfl)).congr_deriv ?_
  unfold br bm; field_simp; ring

lemma h1_deriv (u : ℝ) (h : 0 < u) : HasDerivAt h1 (bm u - u * br u) u := by
  have hd := (hasDerivAt_id u).mul (bm_deriv u h)
  have : h1 =ᶠ[𝓝 u] fun u => u * bm u := by
    filter_upwards [lt_mem_nhds h] with v hv using h1_bm v hv
  refine (HasDerivAt.congr_of_eventuallyEq (f := fun u => u * bm u) ?_ this)
  refine hd.congr_deriv ?_
  simp; ring

lemma h1_dneg (u : ℝ) (h : 0 < u) : bm u - u * br u ≤ 0 := by
  have h0 := em_pos u h
  have e : bm u - u * br u = (𝒜        u - 1 - u * 𝒜        u) / (𝒜        u - 1) ^ 2 := by
    unfold br bm; field_simp; ring
  rw [e]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have := 𝒲                   (-u)
  have h3 : 𝒜        (-u) * 𝒜        u = 1 := by rw [← 𝒳           ]; simp
  nlinarith [𝒩            u]

lemma h1_anti : AntitoneOn h1 (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h1_cont.continuousOn ?_ ?_
  · intro u hu; rw [interior_Ici] at hu; exact (h1_deriv u hu).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Ici] at hu; rw [(h1_deriv u hu).deriv]; exact h1_dneg u hu

lemma h2_anti : AntitoneOn h2 (Set.Ici 0) := by
  have hd : ∀ u, 0 < u → HasDerivAt h2 (2 * h1 u * (bm u - u * br u) * 𝒜        u + h1 u ^ 2 * 𝒜        u) u := by
    intro u hu
    refine (((h1_deriv u hu).pow 2).mul (𝓈                   u)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h2_cont.continuousOn ?_ ?_
  · intro u hu; rw [interior_Ici] at hu; exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu' : 0 < u := hu
    rw [(hd u hu).deriv]
    have h0 := em_pos u hu'
    have e : 2 * h1 u * (bm u - u * br u) * 𝒜        u + h1 u ^ 2 * 𝒜        u =
        h1 u * 𝒜        u * ((2 * (𝒜        u - 1) - u * 𝒜        u - u) / (𝒜        u - 1) ^ 2) := by
      rw [h1_bm u hu']; unfold br bm; field_simp; ring
    rw [e]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h1_pos u).le (𝒩            u).le) (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    -- 2(e^u - 1) ≤ u(e^u + 1)
    have key : ∀ v, 0 ≤ v → 0 ≤ v * 𝒜        v + v - 2 * 𝒜        v + 2 := by
      intro v hv
      have hm : MonotoneOn (fun v => v * 𝒜        v + v - 2 * 𝒜        v + 2) (Set.Ici 0) := by
        have hdv : ∀ v : ℝ, HasDerivAt (fun v => v * 𝒜        v + v - 2 * 𝒜        v + 2) (v * 𝒜        v - 𝒜        v + 1) v := by
          intro v
          refine (((((hasDerivAt_id v).mul (𝓈                   v)).add (hasDerivAt_id v)).sub ((𝓈                   v).const_mul 2)).add_const 2).congr_deriv ?_
          simp; ring
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun v _ => (hdv v).continuousAt.continuousWithinAt) (fun v _ => (hdv v).differentiableAt.differentiableWithinAt) ?_
        intro v _
        rw [(hdv v).deriv]
        have := 𝒲                   (-v)
        have h3 : 𝒜        (-v) * 𝒜        v = 1 := by rw [← 𝒳           ]; simp
        nlinarith [𝒩            v]
      have := hm (𝓫               ) (show v ∈ Set.Ici 0 from hv) hv
      simpa using this
    have := key u hu'.le
    linarith

lemma h1_le (u : ℝ) (h : 0 ≤ u) : h1 u ≤ 1 := by rw [← h1_zero]; exact h1_anti 𝓫                h h
lemma h2_le (u : ℝ) (h : 0 ≤ u) : h2 u ≤ 1 := by
  have : h2 0 = 1 := by unfold h2; rw [h1_zero]; simp
  rw [← this]; exact h2_anti 𝓫                h h

/-- decay for `u ≥ 1` -/
lemma h1_decay (u : ℝ) (h : 1 ≤ u) : h1 u ≤ 2 * (u * 𝒜        (-u)) := by
  rw [h1_eq u (by linarith), div_le_iff₀ (em_pos u (by linarith))]
  have h2 : 2 ≤ 𝒜        u := by have := 𝒲                   u; linarith
  have h3 : 𝒜        (-u) * 𝒜        u = 1 := by rw [← 𝒳           ]; simp
  have hE := 𝒩            (-u)
  have : u * 𝒜        (-u) * 𝒜        u = u := by rw [mul_assoc, h3, mul_one]
  nlinarith

/-!  integrals of Bose functions -/

lemma h1_rel (u : ℝ) (h : 0 ≤ u) : h1 u = u * P u + h1 (2 * u) := by
  rcases h.eq_or_lt with h | h
  · subst h; simp [h1_zero]
  · rw [h1_bm u h, h1_bm (2*u) (by linarith)]
    have h0 := (em_pos u h).ne'
    have h3 := (em_pos (2*u) (by linarith)).ne'
    have e : 𝒜        (2 * u) = 𝒜        u * 𝒜        u := by rw [← 𝒳           ]; ring_nf
    unfold bm P
    rw [e] at h3 ⊢
    have hp : 1 + 𝒜        u ≠ 0 := by positivity
    have hf : 𝒜        u * 𝒜        u - 1 = (𝒜        u - 1) * (1 + 𝒜        u) := by ring
    rw [hf]
    field_simp
    ring

noncomputable def Ih (U : ℝ) : ℝ := ∫ u in (0:ℝ)..U, h1 u

lemma Ih_eq (U : ℝ) (hU : 0 ≤ U) : Ih U = 2 * (Dd 0 U - U * g U) + ∫ u in U..(2*U), h1 u := by
  have hi : ∀ a b, IntervalIntegrable h1 volume a b := fun a b => h1_cont.intervalIntegrable a b
  have e1 : Ih U = (∫ u in (0:ℝ)..U, u * P u) + ∫ u in (0:ℝ)..U, h1 (2 * u) := by
    unfold Ih
    have c1 : Continuous fun u => u * P u := by have := P_cont; fun_prop
    have c2 : Continuous fun u => h1 (2 * u) := h1_cont.comp (by fun_prop)
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hU] at hu
    exact h1_rel u hu.1
  have e2 : ∫ u in (0:ℝ)..U, h1 (2 * u) = 1/2 * ∫ u in (0:ℝ)..(2*U), h1 u := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := U) h1 (two_ne_zero)
    rw [this]; simp
  have e3 := int_uP 0 U
  simp only [sub_zero] at e3
  have e4 : (∫ u in (0:ℝ)..(2*U), h1 u) = Ih U + ∫ u in U..(2*U), h1 u :=
    (intervalIntegral.integral_add_adjacent_intervals (hi 0 U) (hi U (2*U))).symm
  rw [e2, e4, e3] at e1
  linarith

lemma Ih2 (U : ℝ) (hU : 0 ≤ U) : ∫ u in (0:ℝ)..U, h2 u = 2 * Ih U - U * h1 U := by
  have hd : ∀ u ∈ Set.Ioo 0 U, HasDerivAt (fun u => 2 * Ih u - u * h1 u) (h2 u) u := by
    intro u hu
    have h : 0 < u := hu.1
    have hI : HasDerivAt Ih (h1 u) u :=
      intervalIntegral.integral_hasDerivAt_right (h1_cont.intervalIntegrable _ _) (h1_cont.stronglyMeasurableAtFilter _ _) h1_cont.continuousAt
    refine ((hI.const_mul 2).sub ((hasDerivAt_id u).mul (h1_deriv u h))).congr_deriv ?_
    rw [h2_br u h, h1_bm u h]; simp; ring
  have hcI : Continuous Ih := by
    unfold Ih
    exact intervalIntegral.continuous_primitive (fun a b => h1_cont.intervalIntegrable a b) 0
  have hc : ContinuousOn (fun u => 2 * Ih u - u * h1 u) (Set.Icc 0 U) := by
    have := h1_cont
    exact Continuous.continuousOn (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hU hc hd (h2_cont.intervalIntegrable _ _)]
  simp [Ih]

/-!  one geometric factor -/

/-- normalized characteristic function -/
noncomputable def Ge (m x : ℝ) : ℂ := (1 - (m:ℂ) * (𝒦           (Complex.I * x) - 1))⁻¹

lemma De_ge (m x : ℝ) (hm : 0 ≤ m) : 1 ≤ ‖1 - (m:ℂ) * (𝒦           (Complex.I * x) - 1)‖ := by
  have h := 𝕃                      (1 - (m:ℂ) * (𝒦           (Complex.I * x) - 1))
  have e : (1 - (m:ℂ) * (𝒦           (Complex.I * x) - 1)).re = 1 + m * (1 - 𝒰        x) := by
    rw [𝔍             , 𝔎             , 𝓸                    , 𝔍             , 𝔎             , mul_comm Complex.I, 𝔷                          ]; ring
  rw [e] at h
  have := mul_nonneg hm (sub_nonneg.2 (𝓮               x))
  exact (by linarith : (1:ℝ) ≤ 1 + m * (1 - 𝒰        x)).trans ((le_abs_self _).trans h)

lemma Ge_le (m x : ℝ) (hm : 0 ≤ m) : ‖Ge m x‖ ≤ 1 := by
  unfold Ge; rw [norm_inv]; exact inv_le_one_of_one_le₀ (De_ge m x hm)

lemma De_sq (m x : ℝ) : ‖1 - (m:ℂ) * (𝒦           (Complex.I * x) - 1)‖ ^ 2 = 1 + 2 * (m * (1 + m)) * (1 - 𝒰        x) := by
  have e : 1 - (m:ℂ) * (𝒦           (Complex.I * x) - 1) = ((1 - m * (𝒰        x - 1) : ℝ) : ℂ) + ((-(m * 𝓱        x) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, 𝔸                , ← 𝔯                 , ← 𝔬                 ]; push_cast; ring
  rw [e, ← 𝔱                        , 𝔲                       ]
  linear_combination m ^ 2 * 𝓗                      x

/-- decay of one factor when the variance `m(1+m)` is in `[v, 1]` -/
lemma Ge_decay (m x v : ℝ) (hm : 0 ≤ m) (hv : v ≤ m * (1 + m)) (h1 : m * (1 + m) ≤ 1) :
    ‖Ge m x‖ ≤ 𝒜        (-(v / 5 * (1 - 𝒰        x))) := by
  set t := 1 - 𝒰        x with ht
  have t0 : 0 ≤ t := sub_nonneg.2 (𝓮               x)
  have t2 : t ≤ 2 := by have := 𝕗                   x; linarith
  set r := m * (1 + m) with hr
  have r0 : 0 ≤ r := by positivity
  have hsq := De_sq m x
  rw [← ht, ← hr] at hsq
  set D := ‖1 - (m:ℂ) * (𝒦           (Complex.I * x) - 1)‖ with hD
  have hD1 : 1 ≤ D := De_ge m x hm
  -- exp(2 r t/5) ≤ 1 + 2 r t = D^2
  have hy : 2 * r * t ≤ 4 := by nlinarith
  have hy0 : 0 ≤ 2 * r * t := by positivity
  have hexp : 𝒜        (2 * (r * t / 5)) ≤ 1 + 2 * r * t := by
    have hl : 2 * (r * t / 5) ≤ 𝔓        (1 + 2 * r * t) := by
      have := 𝕕                              (show 0 < 1 + 2 * r * t by linarith)
      refine le_trans ?_ this
      rw [le_sub_iff_add_le, inv_eq_one_div, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      nlinarith
    calc 𝒜        (2 * (r * t / 5)) ≤ 𝒜        (𝔓        (1 + 2 * r * t)) := 𝒹.2               hl
      _ = _ := 𝕞            (by linarith)
  have hE : 𝒜        (r * t / 5) ≤ D := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hsq, ← 𝓩               ]; push_cast; linarith
  unfold Ge
  rw [norm_inv, ← hD, 𝓉           ]
  refine inv_anti₀ (𝒩            _) (le_trans (𝒹.2               ?_) hE)
  have := mul_le_mul_of_nonneg_right hv t0
  linarith

lemma taylor2 (z : ℝ) (hz : |z| ≤ 1) : ‖𝒦           (Complex.I * z) - (1 + Complex.I * z + (Complex.I * z) ^ 2 / 2)‖ ≤ |z| ^ 3 := by
  have hn : ‖Complex.I * (z:ℂ)‖ = |z| := by rw [norm_mul, 𝓬             , one_mul, 𝒬                , 𝒪               ]
  have := 𝕀                 (x := Complex.I * z) (by rw [hn]; exact hz) (n := 3) (by norm_num)
  rw [hn] at this
  norm_num [Finset.sum_range_succ, 𝓹            ] at this
  have h3 : 0 ≤ |z| ^ 3 := by positivity
  refine this.trans ?_
  nlinarith

lemma Ge_factor (m : ℝ) (hm : 0 ≤ m) (x : ℝ) :
    ‖Ge m x * 𝒦           (-(Complex.I * (m * x : ℝ))) - ((𝒜        (-(m * (1 + m) * x ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 40 * (m * (1 + m) ^ 2 * |x| ^ 3) := by
  set y := m * (1 + m) * x ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  set D := 1 - (m:ℂ) * (𝒦           (Complex.I * x) - 1) with hD
  have hD1 : 1 ≤ ‖D‖ := De_ge m x hm
  have hD0 : D ≠ 0 := fun h => by rw [h, norm_zero] at hD1; linarith
  set e := 𝒦           (-(Complex.I * (m * x : ℝ))) with he
  have he' : e = 𝒦           (Complex.I * ((-(m * x) : ℝ) : ℂ)) := by rw [he]; congr 1; push_cast; ring
  set w := (1 + m) * |x| with hw
  have hx0 := abs_nonneg x
  have hmx : m * |x| ≤ w := by rw [hw]; nlinarith
  have hxw : |x| ≤ w := by rw [hw]; nlinarith
  set B := m * (1 + m) ^ 2 * |x| ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hGe : Ge m x = D⁻¹ := rfl
  rw [hGe]
  by_cases hs : w ≤ 1/4
  · have hx1 : |x| ≤ 1 := by linarith
    have ht1 := taylor2 x hx1
    have ht2 := taylor2 (-(m * x)) (by rw [abs_neg, abs_mul, abs_of_nonneg hm]; linarith)
    rw [← he', abs_neg, abs_mul, abs_of_nonneg hm] at ht2
    have hR1 : |1 - y - 𝒜        (-y)| ≤ B := by
      have hy1 : y ≤ 1 := by
        rw [hy, ← sq_abs x]
        have : m * |x| * ((1 + m) * |x|) ≤ (1/4) * (1/4) := mul_le_mul (by linarith) hs (by positivity) (by norm_num)
        nlinarith
      have := 𝕦                              (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
      rw [abs_sub_comm, show 𝒜        (-y) - (1 - y) = 𝒜        (-y) - 1 - -y by ring]
      refine this.trans ?_
      rw [neg_sq, hy, ← sq_abs x, hB]
      have : (m * (1 + m) * |x| ^ 2 / 2) ^ 2 = m * (1 + m) ^ 2 * |x| ^ 3 * (m * |x| / 4) := by ring
      rw [this]
      exact mul_le_of_le_one_right hB0 (by linarith)
    -- e - (1-y) D
    have hnum : ‖e - ((1 - y : ℝ) : ℂ) * D‖ ≤ 4 * B := by
      set R1 := e - (1 + Complex.I * ((-(m * x) : ℝ) : ℂ) + (Complex.I * ((-(m * x) : ℝ) : ℂ)) ^ 2 / 2) with hR1d
      set R2 := 𝒦           (Complex.I * x) - (1 + Complex.I * x + (Complex.I * x) ^ 2 / 2) with hR2d
      have hid : e - ((1 - y : ℝ) : ℂ) * D = R1 + ((1 - y : ℝ) : ℂ) * ((m:ℂ) * R2) + ((y * m * x : ℝ) : ℂ) * (-Complex.I) + ((y * m * x ^ 2 / 2 : ℝ) : ℂ) := by
        rw [hR1d, hR2d, hD, hy]
        push_cast
        linear_combination (norm := ring_nf) 0
        rw [𝓣           ]; ring
      rw [hid]
      have n1 : ‖R1‖ ≤ (m * |x|) ^ 3 := ht2
      have n2 : ‖((1 - y : ℝ) : ℂ) * ((m:ℂ) * R2)‖ ≤ m * |x| ^ 3 := by
        rw [norm_mul, norm_mul, 𝒬                , 𝒬                , 𝒯                   hm, 𝒪               ]
        have hy2 : |1 - y| ≤ 1 := by
          have hy1 : y ≤ 1 := by
            rw [hy, ← sq_abs x]
            have : m * |x| * ((1 + m) * |x|) ≤ (1/4) * (1/4) := mul_le_mul (by linarith) hs (by positivity) (by norm_num)
            nlinarith
          rw [abs_le]; constructor <;> linarith
        calc |1 - y| * (m * ‖R2‖) ≤ 1 * (m * |x| ^ 3) := mul_le_mul hy2 (mul_le_mul_of_nonneg_left ht1 hm) (by positivity) zero_le_one
          _ = _ := one_mul _
      have n3 : ‖((y * m * x : ℝ) : ℂ) * (-Complex.I)‖ ≤ B := by
        rw [norm_mul, norm_neg, 𝓬             , mul_one, 𝒬                , 𝒪               , abs_mul, abs_mul, abs_of_nonneg hy0, abs_of_nonneg hm, hy, hB, ← sq_abs x]
        have : m * (1 + m) * |x| ^ 2 / 2 * m * |x| = (m * (1 + m) * |x| ^ 3) * (m / 2) := by ring
        have h2 : m * (1 + m) ^ 2 * |x| ^ 3 = (m * (1 + m) * |x| ^ 3) * (1 + m) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have n4 : ‖((y * m * x ^ 2 / 2 : ℝ) : ℂ)‖ ≤ B := by
        rw [𝒬                , 𝒯                   (by positivity), hy, hB, ← sq_abs x]
        have : m * (1 + m) * |x| ^ 2 / 2 * m * |x| ^ 2 / 2 = (m * (1 + m) * |x| ^ 3) * (m * |x| / 4) := by ring
        have h2 : m * (1 + m) ^ 2 * |x| ^ 3 = (m * (1 + m) * |x| ^ 3) * (1 + m) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k1 : (m * |x|) ^ 3 + m * |x| ^ 3 ≤ 2 * B := by
        have e1 : (m * |x|) ^ 3 = m * |x| ^ 3 * m ^ 2 := by ring
        have e2 : B = m * |x| ^ 3 * (1 + m) ^ 2 := by rw [hB]; ring
        rw [e1, e2]
        have : 0 ≤ m * |x| ^ 3 := by positivity
        nlinarith
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ((norm_add₃_le)) le_rfl).trans ?_
      linarith
    have hfin : D⁻¹ * e - ((𝒜        (-y) : ℝ) : ℂ) = D⁻¹ * (e - ((1 - y : ℝ) : ℂ) * D) + ((1 - y - 𝒜        (-y) : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [hfin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_inv, 𝒬                , 𝒪               ]
    have : ‖D‖⁻¹ * ‖e - ((1 - y : ℝ) : ℂ) * D‖ ≤ 1 * (4 * B) := mul_le_mul (inv_le_one_of_one_le₀ hD1) hnum (norm_nonneg _) zero_le_one
    linarith
  · have hs' := not_le.1 hs
    have t1 := 𝓛                                     (x := x)
    have t2 := 𝓛                                     (x := -(m * x))
    rw [← he', 𝒪               , abs_neg, abs_mul, abs_of_nonneg hm] at t2
    rw [𝒪               ] at t1
    have hfin : D⁻¹ * e - ((𝒜        (-y) : ℝ) : ℂ) = D⁻¹ * ((e - 1) + (m:ℂ) * (𝒦           (Complex.I * x) - 1)) + ((1 - 𝒜        (-y) : ℝ) : ℂ) := by
      have : (e - 1) + (m:ℂ) * (𝒦           (Complex.I * x) - 1) = e - D := by rw [hD]; ring
      rw [this]; push_cast; field_simp; ring
    rw [hfin]
    refine (norm_add_le _ _).trans ?_
    have hn : ‖(e - 1) + (m:ℂ) * (𝒦           (Complex.I * x) - 1)‖ ≤ 2 * (m * |x|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, 𝒬                , 𝒯                   hm]
      have := mul_le_mul_of_nonneg_left t1 hm
      linarith
    rw [norm_mul, norm_inv, 𝒬                , 𝒪               ]
    have a1 := 𝒲                   (-y)
    have a2 : 𝒜        (-y) ≤ 1 := 𝔅.2                   (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 𝒜        (-y))]
    have b1 : ‖D‖⁻¹ * ‖(e - 1) + (m:ℂ) * (𝒦           (Complex.I * x) - 1)‖ ≤ 1 * (2 * (m * |x|)) :=
      mul_le_mul (inv_le_one_of_one_le₀ hD1) hn (norm_nonneg _) zero_le_one
    have w1 : 1 ≤ 4 * w := by linarith
    have w2 : 1 ≤ (4 * w) ^ 2 := one_le_pow₀ w1
    have c1 : m * |x| ≤ 16 * B := by
      have : 16 * B = m * |x| * (4 * w) ^ 2 := by rw [hB, hw]; ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) w2
    have c2 : y ≤ 2 * B := by
      have e1 : 2 * B = y * (4 * w) := by rw [hB, hy, hw, ← sq_abs x]; ring
      rw [e1]; exact le_mul_of_one_le_right hy0 w1
    linarith

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-!  parameters -/

/-- `s = π/√(6n)` -/
noncomputable def ss (n : ℕ) : ℝ := 𝒞         (2 * κ / n)
noncomputable def mk (n i : ℕ) : ℝ := bm (ss n * (i + 1))
noncomputable def rk (n i : ℕ) : ℝ := br (ss n * (i + 1))
noncomputable def τ (n : ℕ) : ℝ := 𝒞         (ss n ^ 3 / (4 * κ))
noncomputable def mu (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) * mk n i
noncomputable def V (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * rk n i
noncomputable def T3 (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) ^ 3 * (mk n i * (1 + mk n i) ^ 2)
noncomputable def Uu (n : ℕ) : ℝ := ss n * n

lemma κ_bd : 82/100 ≤ κ ∧ κ ≤ 83/100 := by
  have h1 := 𝕔            
  have h2 := 𝓷            
  unfold κ
  constructor <;> nlinarith

section good
variable {n : ℕ} (hn : 1000 ≤ n)
include hn

lemma n_pos : (1000:ℝ) ≤ n := by exact_mod_cast hn
lemma s_sq : ss n ^ 2 = 2 * κ / n := 𝒿            (by have := κ_pos; have := n_pos hn; positivity)
lemma s_pos : 0 < ss n := 𝒱.2             (by have := κ_pos; have := n_pos hn; positivity)
lemma s_sq_n : ss n ^ 2 * n = 2 * κ := by rw [s_sq hn]; have := n_pos hn; field_simp
lemma s_le : ss n ≤ 1 / 20 := by
  have h := s_sq_n hn
  have h0 := n_pos hn
  have hk := κ_bd
  refine le_of_sq_le_sq ?_ (by norm_num)
  by_contra hc
  have := not_le.1 hc
  nlinarith
lemma inv_n_le : 1 / (n:ℝ) ≤ ss n ^ 2 := by
  have h0 := n_pos hn
  rw [div_le_iff₀ (by linarith)]
  have := s_sq_n hn
  have := κ_bd
  linarith

lemma U_sq : Uu n ^ 2 = 2 * κ * n := by
  unfold Uu
  rw [mul_pow, ← s_sq_n hn]; ring
lemma U_pos : 8 ≤ Uu n := by
  have h := U_sq hn
  have h0 := n_pos hn
  have hk := κ_bd
  have hs := s_pos hn
  have : 0 ≤ Uu n := by unfold Uu; positivity
  nlinarith

lemma U_exp : Uu n ^ 2 * 𝒜        (-Uu n) ≤ 15 / n := by
  have h0 := n_pos hn
  have hU := U_pos hn
  have hk := κ_bd
  have h1 := 𝓭                             (Uu n) (by linarith) 4
  have h2 : 𝒜        (-Uu n) * 𝒜        (Uu n) = 1 := by rw [← 𝒳           ]; simp
  norm_num [𝓹            ] at h1
  have hE := 𝒩            (-Uu n)
  rw [le_div_iff₀ (by linarith)]
  have h3 : Uu n ^ 4 * 𝒜        (-Uu n) ≤ 24 := by nlinarith
  have h4 := U_sq hn
  have h5 : Uu n ^ 4 * 𝒜        (-Uu n) = Uu n ^ 2 * 𝒜        (-Uu n) * (2 * κ * n) := by rw [← h4]; ring
  rw [h5] at h3
  have h6 : 0 ≤ Uu n ^ 2 * 𝒜        (-Uu n) * n := by positivity
  nlinarith

/-- `∫ h1` up to `U` -/
lemma Ih_bd : |Ih (Uu n) - 2 * κ| ≤ 200 * ss n ^ 2 := by
  have h0 := n_pos hn
  have hU := U_pos hn
  have hE := 𝒩            (-Uu n)
  have hq1 := U_exp hn
  have h2 := inv_n_le hn
  have h3 : (15:ℝ) / n = 15 * (1 / n) := by ring
  have h4 : Uu n ^ 2 * 𝒜        (-Uu n) ≤ 15 * ss n ^ 2 := by linarith
  have h5 : 𝒜        (-Uu n) ≤ Uu n ^ 2 * 𝒜        (-Uu n) := le_mul_of_one_le_left hE.le (one_le_pow₀ (by linarith))
  have h6 : Uu n * 𝒜        (-Uu n) ≤ Uu n ^ 2 * 𝒜        (-Uu n) := mul_le_mul_of_nonneg_right (by nlinarith) hE.le
  have hD : Dd 0 (Uu n) = ∫ v in (0:ℝ)..(Uu n), g v := by unfold Dd; simp
  have ht := g_tail (Uu n)
  have ht2 := ht.2 (by linarith)
  have hg1 : Uu n * g (Uu n) ≤ 15 * ss n ^ 2 := (mul_le_mul_of_nonneg_left (g_le _) (by linarith)).trans (h6.trans h4)
  have hg0 : 0 ≤ Uu n * g (Uu n) := mul_nonneg (by linarith) (g_nonneg _)
  rw [Ih_eq _ (by linarith), hD]
  have hi : |∫ u in (Uu n)..(2 * Uu n), h1 u| ≤ 30 * ss n ^ 2 := by
    rw [← 𝒪               ]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (Uu n * 𝒜        (-Uu n))) fun u hu => ?_).trans ?_
    · rw [𝔖              (by linarith)] at hu
      rw [𝒯                   (h1_pos u).le]
      refine le_trans (h1_anti (show (0:ℝ) ≤ Uu n by linarith) (show (0:ℝ) ≤ u by linarith [hu.1]) hu.1.le) ?_
      exact h1_decay _ (by linarith)
    · rw [abs_of_pos (by linarith)]
      have : 2 * (Uu n * 𝒜        (-Uu n)) * (2 * Uu n - Uu n) = 2 * (Uu n ^ 2 * 𝒜        (-Uu n)) := by ring
      rw [this]; linarith
  have hi' := abs_le.1 hi
  rw [abs_le]
  constructor <;> linarith [ht.1]

lemma Uh1 : 0 ≤ Uu n * h1 (Uu n) ∧ Uu n * h1 (Uu n) ≤ 30 * ss n ^ 2 := by
  have hU := U_pos hn
  refine ⟨mul_nonneg (by linarith) (h1_pos _).le, ?_⟩
  have h1' := h1_decay (Uu n) (by linarith)
  have h2 := U_exp hn
  have h3 := inv_n_le hn
  have : (15:ℝ) / n = 15 * (1 / n) := by ring
  calc Uu n * h1 (Uu n) ≤ Uu n * (2 * (Uu n * 𝒜        (-Uu n))) := mul_le_mul_of_nonneg_left h1' (by linarith)
    _ = 2 * (Uu n ^ 2 * 𝒜        (-Uu n)) := by ring
    _ ≤ _ := by linarith

omit hn in
lemma anti_beta (h : ℝ → ℝ) (ha : AntitoneOn h (Set.Ici 0)) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |h y - h x| ≤ -h y - -h x := by
  have := ha (show x ∈ Set.Ici 0 from hx) (show y ∈ Set.Ici 0 from hx.trans hxy) hxy
  rw [abs_of_nonpos (by linarith)]; linarith

lemma mu_bd : |mu n - n| ≤ 12 / ss n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have h := riemann h1 (fun u => -h1 u) h1_cont (anti_beta h1 h1_anti) (ss n) hs n
  have hU : ss n * n = Uu n := rfl
  beta_reduce at h
  rw [hU] at h
  have hI := Ih_bd hn
  have e1 : ∑ i ∈ range n, ss n * h1 (ss n * (i + 1)) = ss n ^ 2 * mu n := by
    unfold mu mk
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h1_bm _ (by positivity)]; ring
  have e2 : (∫ u in (0:ℝ)..(Uu n), h1 u) = Ih (Uu n) := rfl
  rw [e1, e2, h1_zero] at h
  have hb : ss n * (-h1 (Uu n) - -1) ≤ ss n * 1 := mul_le_mul_of_nonneg_left (by linarith [h1_pos (Uu n)]) hs.le
  have h5 := s_sq_n hn
  have hss : 200 * ss n ^ 2 ≤ 10 * ss n := by nlinarith only [hs, hsl]
  have key : |ss n * (ss n * (mu n - n))| ≤ ss n * 12 := by
    have e : ss n * (ss n * (mu n - n)) = ss n ^ 2 * mu n - 2 * κ := by rw [← h5]; ring
    rw [e]
    have a1 := abs_le.1 h
    have a2 := abs_le.1 hI
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hb, hss, hs]
  rw [abs_mul, abs_of_pos hs] at key
  have key2 := le_of_mul_le_mul_left key hs
  rw [abs_mul, abs_of_pos hs] at key2
  rw [le_div_iff₀ hs]; linarith

lemma V_bd : |ss n ^ 3 * V n / (4 * κ) - 1| ≤ 10 * ss n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have hk := κ_bd
  have hκ := κ_pos
  have h := riemann h2 (fun u => -h2 u) h2_cont (anti_beta h2 h2_anti) (ss n) hs n
  have hU : ss n * n = Uu n := rfl
  beta_reduce at h
  rw [hU] at h
  have hI := Ih_bd hn
  have hUh := Uh1 hn
  have hU8 := U_pos hn
  have e1 : ∑ i ∈ range n, ss n * h2 (ss n * (i + 1)) = ss n ^ 3 * V n := by
    unfold V rk
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h2_br _ (by positivity)]; ring
  have h20 : h2 0 = 1 := by unfold h2; rw [h1_zero]; simp
  rw [e1, Ih2 _ (by linarith), h20] at h
  have hb : ss n * (-h2 (Uu n) - -1) ≤ ss n * 1 := mul_le_mul_of_nonneg_left (by linarith [h2_pos (Uu n)]) hs.le
  have hss : 430 * ss n ^ 2 ≤ 22 * ss n := by nlinarith only [hs, hsl]
  have key : |ss n ^ 3 * V n - 4 * κ| ≤ 23 * ss n := by
    have a1 := abs_le.1 h
    have a2 := abs_le.1 hI
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hb, hss, hs, hUh.1, hUh.2]
  rw [show ss n ^ 3 * V n / (4 * κ) - 1 = (ss n ^ 3 * V n - 4 * κ) / (4 * κ) by rw [sub_div, div_self (by positivity)], abs_div,
    abs_of_pos (by positivity : 0 < 4 * κ), div_le_iff₀ (by positivity)]
  refine key.trans ?_
  have : ss n * (82/100) ≤ ss n * κ := mul_le_mul_of_nonneg_left hk.1 hs.le
  linarith only [this, hs]

omit hn in
lemma t3_le (u : ℝ) (hu : 0 < u) : u ^ 3 * (bm u * (1 + bm u) ^ 2) ≤ 400 * 𝒜        (-u / 4) := by
  have hb := bm_pos u hu
  have h0 := em_pos u hu
  have e : u ^ 3 * (bm u * (1 + bm u) ^ 2) = h2 u * (u + h1 u) := by
    rw [h2_br u hu, h1_bm u hu]; unfold br bm; field_simp
  rw [e]
  have hE := 𝒩            (-u/4)
  have a1 := h1_le u hu.le
  have a2 := h2_le u hu.le
  have a3 := h2_pos u
  by_cases hc : u ≤ 1
  · have : 𝒜        (-u/4) ≥ 1 - 1/4 := by have := 𝒲                   (-u/4); linarith
    have : h2 u * (u + h1 u) ≤ 1 * 2 := mul_le_mul a2 (by linarith) (by linarith [h1_pos u]) zero_le_one
    linarith
  · have hc' := not_le.1 hc
    have d1 := h1_decay u hc'.le
    have hh2 : h2 u ≤ 4 * u ^ 2 * 𝒜        (-u) := by
      unfold h2
      have h3 : 𝒜        (-u) * 𝒜        u = 1 := by rw [← 𝒳           ]; simp
      have hp := h1_pos u
      calc h1 u ^ 2 * 𝒜        u ≤ (2 * (u * 𝒜        (-u))) ^ 2 * 𝒜        u :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le d1 2) (𝒩            u).le
        _ = 4 * u ^ 2 * 𝒜        (-u) * (𝒜        (-u) * 𝒜        u) := by ring
        _ = _ := by rw [h3, mul_one]
    have hp3 := 𝓭                             (u/2) (by positivity) 3
    norm_num [𝓹            ] at hp3
    have hE2 : 𝒜        (-u) * 𝒜        (u/2) ≤ 𝒜        (-u/4) := by
      rw [← 𝒳           ]; exact 𝒹.2               (by linarith)
    have hu3 : u ^ 3 ≤ 48 * 𝒜        (u/2) := by rw [div_pow] at hp3; linarith
    calc h2 u * (u + h1 u) ≤ (4 * u ^ 2 * 𝒜        (-u)) * (2 * u) := mul_le_mul hh2 (by linarith) (by linarith [h1_pos u]) (by positivity)
      _ = 8 * u ^ 3 * 𝒜        (-u) := by ring
      _ ≤ 8 * (48 * 𝒜        (u/2)) * 𝒜        (-u) := by
          have := 𝒩            (-u)
          gcongr
      _ = 384 * (𝒜        (-u) * 𝒜        (u/2)) := by ring
      _ ≤ _ := by nlinarith

lemma T3_bd : ss n ^ 4 * T3 n ≤ 1600 := by
  have hs := s_pos hn
  have h := sum_exp (ss n) hs n
  have e : ss n ^ 4 * T3 n ≤ 400 * (ss n * ∑ i ∈ range n, 𝒜        (-(ss n * (i + 1)) / 4)) := by
    unfold T3 mk
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := t3_le (ss n * (i + 1)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left this hs.le
    calc ss n ^ 4 * (((i:ℝ) + 1) ^ 3 * (bm (ss n * (i + 1)) * (1 + bm (ss n * (i + 1))) ^ 2)) =
        ss n * ((ss n * (i + 1)) ^ 3 * (bm (ss n * (i + 1)) * (1 + bm (ss n * (i + 1))) ^ 2)) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  linarith

lemma mk_pos (i : ℕ) : 0 < mk n i := bm_pos _ (by have := s_pos hn; positivity)
lemma T3_nonneg : 0 ≤ T3 n := sum_nonneg fun i _ => by have := mk_pos hn i; positivity

lemma tau_sq : τ n ^ 2 = ss n ^ 3 / (4 * κ) := 𝒿            (div_nonneg (pow_nonneg (s_pos hn).le 3) (by linarith [κ_pos]))
lemma tau_pos : 0 < τ n := 𝒱.2             (div_pos (pow_pos (s_pos hn) 3) (by linarith [κ_pos]))

lemma mu_tau : ((mu n - n) * τ n) ^ 2 ≤ 100 * ss n := by
  have hs := s_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h2 : (mu n - n) ^ 2 ≤ (12 / ss n) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mu_bd hn) 2
  rw [mul_pow, tau_sq hn]
  calc (mu n - n) ^ 2 * (ss n ^ 3 / (4 * κ)) ≤ (12 / ss n) ^ 2 * (ss n ^ 3 / (4 * κ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 36 * ss n / κ := by field_simp; norm_num
    _ ≤ 100 * ss n := by rw [div_le_iff₀ hκ]; nlinarith

lemma T3_tau : (T3 n * τ n ^ 3) ^ 2 ≤ 10 ^ 8 * ss n := by
  have hs := s_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h1 : T3 n ≤ 1600 / ss n ^ 4 := by
    rw [le_div_iff₀ (by positivity)]; linarith [T3_bd hn]
  have h2 : T3 n ^ 2 ≤ (1600 / ss n ^ 4) ^ 2 := pow_le_pow_left₀ (T3_nonneg hn) h1 2
  have hκ3 : (1:ℝ)/2 ≤ κ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 82/100) hk.1 3
    norm_num at this ⊢; linarith
  calc (T3 n * τ n ^ 3) ^ 2 = T3 n ^ 2 * (τ n ^ 2) ^ 3 := by ring
    _ ≤ (1600 / ss n ^ 4) ^ 2 * (ss n ^ 3 / (4 * κ)) ^ 3 := by rw [tau_sq hn]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 40000 * ss n / κ ^ 3 := by field_simp; norm_num
    _ ≤ 10 ^ 8 * ss n := by rw [div_le_iff₀ (by positivity)]; nlinarith

end good

lemma s_tendsto : Tendsto ss atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * κ * (1 / (n:ℝ))) atTop (𝓝 (2 * κ * 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_mul _
  have := (𝒷.tendsto                    _).comp h
  rw [mul_zero, 𝔔             ] at this
  refine this.congr fun n => ?_
  simp only [𝒸            ]
  unfold ss
  congr 1
  ring

lemma of_sq_le (f : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in atTop, f n ^ 2 ≤ C * ss n) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 𝒞         (C * ss n)) atTop (𝓝 0) := by
    have := (𝒷.tendsto                    _).comp (s_tendsto.const_mul C)
    rw [mul_zero, 𝔔             ] at this
    exact this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h] with n hn
  exact 𝕥                hn

lemma good_ev : ∀ᶠ n : ℕ in atTop, 1000 ≤ n := eventually_ge_atTop 1000

lemma Vtau_lim : Tendsto (fun n => V n * τ n ^ 2) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := s_tendsto.const_mul 10
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [good_ev] with n hn
  rw [tau_sq hn, 𝒪               , show V n * (ss n ^ 3 / (4 * κ)) = ss n ^ 3 * V n / (4 * κ) by ring]
  exact V_bd hn

/-!  the characteristic function -/

noncomputable def Φ (n : ℕ) (θ : ℝ) : ℂ := ∏ i ∈ range n, Ge (mk n i) (((i:ℝ) + 1) * θ)
noncomputable def Ψ (n : ℕ) (t : ℝ) : ℂ := Φ n (τ n * t) * 𝒦           (-(Complex.I * (n * (τ n * t) : ℝ)))

lemma Ge_cont (m : ℝ) (hm : 0 ≤ m) : Continuous (Ge m) := by
  unfold Ge
  refine Continuous.inv₀ (by fun_prop) fun x h => ?_
  have := De_ge m x hm
  rw [h, norm_zero] at this; linarith

lemma mk_nonneg (n i : ℕ) : 0 ≤ mk n i := by
  unfold mk bm
  refine one_div_nonneg.2 (sub_nonneg.2 (𝕖               ?_))
  have : 0 ≤ ss n := 𝔏                _
  positivity

lemma Φ_cont (n : ℕ) : Continuous (Φ n) := by
  unfold Φ
  exact continuous_finsetProd _ fun i _ => (Ge_cont _ (mk_nonneg n i)).comp (by fun_prop)
lemma Ψ_cont (n : ℕ) : Continuous (Ψ n) := by unfold Ψ; have := Φ_cont n; fun_prop

lemma clt (t : ℝ) : Tendsto (fun n => Ψ n t) atTop (𝓝 ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
  set A : ℕ → ℂ := fun n => ∏ i ∈ range n, (Ge (mk n i) (((i:ℝ) + 1) * (τ n * t)) *
      𝒦           (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ)))) with hA
  set Bb : ℕ → ℂ := fun n => ∏ i ∈ range n, ((𝒜        (-(mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ) with hB
  have hBe : ∀ n, Bb n = ((𝒜        (-(V n * τ n ^ 2 * (t ^ 2 / 2))) : ℝ) : ℂ) := by
    intro n
    simp only [hB]
    rw [← 𝓽                  , ← 𝔗           , sum_neg_distrib]
    congr 3
    unfold V
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold rk br mk; ring
  have hBl : Tendsto Bb atTop (𝓝 ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
    have := ((Vtau_lim.mul_const (t ^ 2 / 2)).neg.rexp)
    rw [one_mul] at this
    exact ((𝓯.tendsto                         _).comp this).congr fun n => (hBe n).symm
  have hAB : Tendsto (fun n => A n - Bb n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => T3 n * τ n ^ 3) atTop (𝓝 0) :=
      of_sq_le _ (10 ^ 8) (good_ev.mono fun n hn => T3_tau hn)
    have h := h0.const_mul (40 * |t| ^ 3)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [good_ev] with n hn
    have hτ := tau_pos hn
    refine (prod_diff n _ _ (fun i => ?_) (fun i => ?_)).trans ?_
    · rw [norm_mul]
      have e1 : ‖𝒦           (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ)))‖ = 1 := by
        rw [← mul_neg, ← 𝓚                 , 𝓂                            ]
      rw [e1, mul_one]
      exact Ge_le _ _ (mk_nonneg n i)
    · rw [𝒬                , 𝒯                   (𝒩            _).le, 𝔅                  ]
      have hm := mk_nonneg n i
      have : 0 ≤ mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2 := by positivity
      linarith
    · have hterm : ∀ i ∈ range n, ‖Ge (mk n i) (((i:ℝ) + 1) * (τ n * t)) *
          𝒦           (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ))) -
          ((𝒜        (-(mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
          40 * |t| ^ 3 * (((i:ℝ) + 1) ^ 3 * (mk n i * (1 + mk n i) ^ 2) * τ n ^ 3) := by
        intro i _
        refine (Ge_factor _ (mk_nonneg n i) _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
        ring
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← mul_sum, ← sum_mul]; rfl
  have hph : Tendsto (fun n => 𝒦           (Complex.I * ((mu n - n) * τ n * t : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n => (mu n - n) * τ n) atTop (𝓝 0) := of_sq_le _ 100 (good_ev.mono fun n hn => mu_tau hn)
    have h := h0.mul_const t
    rw [zero_mul] at h
    have h2 := ((𝓯.tendsto                         _).comp h).const_mul Complex.I
    have := h2.cexp
    simpa using this
  have hmain := (hAB.add hBl).mul hph
  rw [zero_add, mul_one] at hmain
  refine hmain.congr fun n => ?_
  simp only [sub_add_cancel, hA]
  unfold Ψ Φ
  rw [prod_mul_distrib, mul_assoc, ← 𝔶              , ← 𝓔              ]
  congr 2
  rw [sum_neg_distrib, ← mul_sum, ← 𝔫                 ]
  have : ∑ i ∈ range n, mk n i * (((i:ℝ) + 1) * (τ n * t)) = mu n * (τ n * t) := by
    unfold mu; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [this]; push_cast; ring

/-!  decay -/

lemma r_window (u : ℝ) (h1 : 1 ≤ u) (h2 : u ≤ 2) : 15/100 ≤ bm u * (1 + bm u) ∧ bm u * (1 + bm u) ≤ 1 := by
  have e1 := 𝕜                 
  have e2 := 𝕝                 
  have a1 : 𝒜        1 ≤ 𝒜        u := 𝒹.2               h1
  have a2 : 𝒜        u ≤ 𝒜        1 ^ 2 := by rw [← 𝓩               ]; exact 𝒹.2               (by push_cast; linarith)
  have a3 : 𝒜        1 ^ 2 ≤ 7.39 := by nlinarith
  set x := 𝒜        u with hx
  have hx0 : 0 < x - 1 := by linarith
  have e : bm u * (1 + bm u) = x / (x - 1) ^ 2 := by unfold bm; rw [← hx]; field_simp; ring
  rw [e]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_one (by positivity)]; nlinarith

noncomputable def a0 (n : ℕ) : ℕ := ⌈1 / ss n⌉₊
noncomputable def mm (n : ℕ) : ℕ := ⌊1 / ss n⌋₊

section good2
variable {n : ℕ} (hn : 1000 ≤ n)
include hn

lemma mm_bd : 1 / (2 * ss n) ≤ mm n ∧ (mm n : ℝ) * ss n ≤ 1 ∧ 4 ≤ mm n := by
  have hs := s_pos hn
  have h6 := s_le hn
  have h1 : (mm n : ℝ) ≤ 1 / ss n := Nat.floor_le (by positivity)
  have h2 : 1 / ss n < mm n + 1 := Nat.lt_floor_add_one _
  have h3 : 20 ≤ 1 / ss n := by rw [le_div_iff₀ hs]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1 / (2 * ss n) = 1 / ss n / 2 by field_simp]; linarith
  · rwa [le_div_iff₀ hs] at h1
  · exact Nat.le_floor (by push_cast; linarith)

lemma a0_bd : 1 ≤ a0 n * ss n ∧ a0 n * ss n ≤ 1 + ss n ∧ 1 ≤ a0 n := by
  have hs := s_pos hn
  have h1 : 1 / ss n ≤ a0 n := 𝔂           _
  have h2 : (a0 n : ℝ) < 1 / ss n + 1 := 𝓦                   (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rwa [div_le_iff₀ hs] at h1
  · have := mul_lt_mul_of_pos_right h2 hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at this
    exact this.le
  · exact Nat.one_le_iff_ne_zero.2 (𝓘.2            (by positivity)).ne'

lemma win (j : ℕ) (hj : j < mm n) : a0 n - 1 + j < n ∧ 1 ≤ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ∧ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ 2 := by
  have hs := s_pos hn
  obtain ⟨b1, b2, b3⟩ := a0_bd hn
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  have hj' : (j:ℝ) + 1 ≤ mm n := by exact_mod_cast hj
  have e : (((a0 n - 1 + j : ℕ) : ℝ) + 1) = a0 n + j := by
    rw [Nat.cast_add, 𝓨            b3]; push_cast; ring
  have u1 : 1 ≤ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) := by
    rw [e]; have : 0 ≤ ss n * (j:ℝ) := by positivity
    nlinarith
  have u2 : ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ 2 := by
    rw [e]; nlinarith
  refine ⟨?_, u1, u2⟩
  have hU := U_pos hn
  have : ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ ss n * n := by
    have : ss n * n = Uu n := rfl
    linarith
  have := le_of_mul_le_mul_left this hs
  have h3 : (((a0 n - 1 + j : ℕ) : ℝ)) + 1 ≤ n := this
  have : a0 n - 1 + j + 1 ≤ n := by exact_mod_cast h3
  omega

lemma Φ_win (θ : ℝ) : ‖Φ n θ‖ ≤ 𝒜        (-(3/100 * ∑ j ∈ range (mm n), (1 - 𝒰        ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) := by
  set W := (range (mm n)).map ⟨fun j => a0 n - 1 + j, fun a b h => by simpa using h⟩ with hW
  have hsub : W ⊆ range n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact mem_range.2 (win hn j (mem_range.1 hj)).1
  unfold Φ
  rw [norm_prod, ← prod_sdiff hsub]
  have h1 : ∏ i ∈ range n \ W, ‖Ge (mk n i) (((i:ℝ) + 1) * θ)‖ ≤ 1 := prod_le_one (fun _ _ => norm_nonneg _) fun i _ => Ge_le _ _ (mk_nonneg n i)
  have h2 : ∏ i ∈ W, ‖Ge (mk n i) (((i:ℝ) + 1) * θ)‖ ≤ 𝒜        (-(3/100 * ∑ j ∈ range (mm n), (1 - 𝒰        ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) := by
    rw [hW, prod_map, mul_sum, ← sum_neg_distrib, 𝔗           ]
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
    obtain ⟨_, u1, u2⟩ := win hn j (mem_range.1 hj)
    obtain ⟨v1, v2⟩ := r_window _ u1 u2
    refine (Ge_decay (mk n (a0 n - 1 + j)) _ (15/100) (mk_nonneg n _) v1 v2).trans (le_of_eq ?_)
    show 𝒜        (-(15/100/5 * (1 - 𝒰        ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) = 𝒜        (-(3/100 * (1 - 𝒰        ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ))))
    congr 2; norm_num
  calc _ ≤ 1 * 𝒜        (-(3/100 * ∑ j ∈ range (mm n), (1 - 𝒰        ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) :=
        mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = _ := one_mul _

omit hn in
lemma one_sub_cos (x : ℝ) (hx : |x| ≤ π) : x ^ 2 / 5 ≤ 1 - 𝒰        x := by
  have h := 𝕣                              hx
  have hp := 𝒴          
  have hp2 := 𝓷            
  have : (1:ℝ)/5 ≤ 2 / π ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  nlinarith [sq_nonneg x]

lemma nearB (θ : ℝ) (hθ : |θ| ≤ ss n) : ‖Φ n θ‖ ≤ 𝒜        (-(1/2000 * (θ / τ n) ^ 2)) := by
  have hs := s_pos hn
  have hκ := κ_pos
  have hk := κ_bd
  refine (Φ_win hn θ).trans (𝒹.2               (neg_le_neg ?_))
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  have hterm : ∀ j ∈ range (mm n), (1 / ss n * θ) ^ 2 / 5 ≤ 1 - 𝒰        ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ) := by
    intro j hj
    obtain ⟨_, u1, u2⟩ := win hn j (mem_range.1 hj)
    set y := (((a0 n - 1 + j : ℕ) : ℝ) + 1) with hy
    have hy0 : 0 < y := by positivity
    have y1 : 1 / ss n ≤ y := by rw [div_le_iff₀ hs]; linarith
    have hx : |y * θ| ≤ π := by
      rw [abs_mul, abs_of_pos hy0]
      have : y * |θ| ≤ y * ss n := mul_le_mul_of_nonneg_left hθ hy0.le
      linarith [𝓓               ]
    refine le_trans ?_ (one_sub_cos _ hx)
    have : (1 / ss n) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) y1 2
    rw [mul_pow, mul_pow]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg θ)
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have e : (θ / τ n) ^ 2 = 4 * κ * θ ^ 2 / ss n ^ 3 := by rw [div_pow, tau_sq hn]; field_simp
  have hmain : 1/2000 * (θ / τ n) ^ 2 ≤ 3/100 * (1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5)) := by
    rw [e]
    have e2 : 3/100 * (1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5)) = 3/1000 * (θ ^ 2 / ss n ^ 3) := by field_simp; ring
    have e3 : 1/2000 * (4 * κ * θ ^ 2 / ss n ^ 3) = 4 * κ/2000 * (θ ^ 2 / ss n ^ 3) := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : 1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5) ≤ (mm n : ℝ) * ((1 / ss n * θ) ^ 2 / 5) := mul_le_mul_of_nonneg_right m1 (by positivity)
  linarith

omit hn in
lemma pair (a b : ℝ) : (1 - 𝒰        (b - a)) / 2 ≤ (1 - 𝒰        a) + (1 - 𝒰        b) := by
  rw [𝕠           ]
  nlinarith [𝓗                      a, 𝓗                      b, sq_nonneg (𝓱        a + 𝓱        b),
    sq_nonneg (𝒰        a + 𝒰        b - 2), sq_nonneg (𝓱        a - 𝓱        b), sq_nonneg (𝒰        a - 𝒰        b)]

omit hn in
lemma shifted (m h a : ℕ) (hh : h ≤ m) (θ : ℝ) :
    ((m - h : ℕ) : ℝ) * ((1 - 𝒰        (h * θ)) / 4) ≤ ∑ j ∈ range m, (1 - 𝒰        ((((a + j : ℕ) : ℝ) + 1) * θ)) := by
  set f : ℕ → ℝ := fun j => 1 - 𝒰        ((((a + j : ℕ) : ℝ) + 1) * θ) with hf
  have f0 : ∀ j, 0 ≤ f j := fun j => sub_nonneg.2 (𝓮               _)
  have h1 : ∑ j ∈ range (m - h), f j ≤ ∑ j ∈ range m, f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => f0 i
  have h2 : ∑ j ∈ range (m - h), f (h + j) ≤ ∑ j ∈ range m, f j := by
    have := sum_range_add_sum_Ico f hh
    rw [sum_Ico_eq_sum_range] at this
    have h3 : 0 ≤ ∑ j ∈ range h, f j := sum_nonneg fun i _ => f0 i
    linarith
  have h3 : ∑ j ∈ range (m - h), (1 - 𝒰        (h * θ)) / 2 ≤ ∑ j ∈ range (m - h), (f j + f (h + j)) := by
    refine sum_le_sum fun j _ => ?_
    have := pair ((((a + j : ℕ) : ℝ) + 1) * θ) ((((a + (h + j) : ℕ) : ℝ) + 1) * θ)
    rw [show (((a + (h + j) : ℕ) : ℝ) + 1) * θ - (((a + j : ℕ) : ℝ) + 1) * θ = h * θ by push_cast; ring] at this
    exact this
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at h3
  show _ ≤ ∑ j ∈ range m, f j
  linarith

omit hn in
lemma cos_mid (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ π + 1) : 𝒰        x ≤ 3/5 := by
  have hp := 𝓓               
  by_cases hc : x ≤ π
  · have := 𝕤                                  (by norm_num) hc h1
    have := 𝕡              
    linarith
  · have hc' := not_le.1 hc
    have : 𝒰        x ≤ 0 := 𝕢                                      (by linarith) (by linarith)
    linarith

lemma farB' (θ : ℝ) (h0 : ss n ≤ θ) (hpi : θ ≤ π) : ‖Φ n θ‖ ≤ 𝒜        (-(1 / (100000 * ss n))) := by
  have hs := s_pos hn
  have hθ : 0 < θ := by linarith
  refine (Φ_win hn θ).trans (𝒹.2               (neg_le_neg ?_))
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  set m := mm n with hm
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast m3
  have key : (m:ℝ) / 1440 ≤ ∑ j ∈ range m, (1 - 𝒰        ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)) := by
    by_cases hc : (m:ℝ) * θ ≤ 2
    · refine le_trans ?_ (shifted m (m/2) (a0 n - 1) (Nat.div_le_self _ _) θ)
      have d1 : 3 * (m/2) ≥ m := by omega
      have d2 : 2 * (m - m/2) ≥ m := by omega
      have d3 : 2 * (m/2) ≤ m := by omega
      have e1 : (m:ℝ)/3 ≤ ((m/2 : ℕ) : ℝ) := by
        have : (m:ℝ) ≤ 3 * ((m/2 : ℕ) : ℝ) := by exact_mod_cast d1
        linarith
      have e2 : (m:ℝ)/2 ≤ ((m - m/2 : ℕ) : ℝ) := by
        have : (m:ℝ) ≤ 2 * ((m - m/2 : ℕ) : ℝ) := by exact_mod_cast d2
        linarith
      have e3 : ((m/2 : ℕ) : ℝ) ≤ m / 2 := by
        have : 2 * ((m/2 : ℕ) : ℝ) ≤ m := by exact_mod_cast d3
        linarith
      have hx : |((m/2 : ℕ) : ℝ) * θ| ≤ π := by
        rw [abs_of_nonneg (by positivity)]
        have : ((m/2 : ℕ) : ℝ) * θ ≤ m / 2 * θ := mul_le_mul_of_nonneg_right e3 hθ.le
        linarith [𝓓               ]
      have hcos := one_sub_cos _ hx
      have hmt : 1 / 2 ≤ m * θ := by
        calc (1:ℝ) / 2 = 1 / (2 * ss n) * ss n := by field_simp
          _ ≤ m * θ := mul_le_mul m1 h0 hs.le (by positivity)
      have hh : 1 / 6 ≤ ((m/2 : ℕ) : ℝ) * θ := by
        calc (1:ℝ) / 6 ≤ m * θ / 3 := by linarith
          _ = m / 3 * θ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e1 hθ.le
      have hsq : ((1:ℝ) / 6) ^ 2 ≤ (((m/2 : ℕ) : ℝ) * θ) ^ 2 := pow_le_pow_left₀ (by norm_num) hh 2
      have : ((1:ℝ) / 6) ^ 2 / 5 / 4 ≤ (1 - 𝒰        (((m/2 : ℕ) : ℝ) * θ)) / 4 := by linarith
      calc (m:ℝ) / 1440 = (m:ℝ)/2 * (((1:ℝ) / 6) ^ 2 / 5 / 4) := by ring
        _ ≤ _ := mul_le_mul e2 this (by positivity) (by positivity)
    · have hc' := not_le.1 hc
      set h := ⌈1 / θ⌉₊ with hh
      have b1 : 1 / θ ≤ h := 𝔂           _
      have b2 : (h:ℝ) < 1 / θ + 1 := 𝓦                   (by positivity)
      have b3 : 1 / θ < m / 2 := by rw [div_lt_iff₀ hθ]; linarith
      have hhm : (h:ℝ) ≤ m := by linarith
      have hhm' : h ≤ m := by exact_mod_cast hhm
      refine le_trans ?_ (shifted m h (a0 n - 1) hhm' θ)
      have c1 : 1 ≤ h * θ := by rwa [div_le_iff₀ hθ] at b1
      have c2 : h * θ ≤ π + 1 := by
        have := mul_lt_mul_of_pos_right b2 hθ
        rw [add_mul, div_mul_cancel₀ _ hθ.ne', one_mul] at this
        linarith
      have c3 := cos_mid _ c1 c2
      rw [𝓨            hhm']
      have c4 : (m:ℝ)/4 ≤ m - h := by linarith
      have c5 : (1:ℝ)/10 ≤ (1 - 𝒰        (h * θ)) / 4 := by linarith
      calc (m:ℝ) / 1440 ≤ (m:ℝ)/4 * (1/10) := by linarith
        _ ≤ _ := mul_le_mul c4 c5 (by norm_num) (by linarith)
  have h3 : 1 / (100000 * ss n) ≤ 3/100 * ((1 / (2 * ss n)) / 1440) := by
    have e : 3/100 * ((1 / (2 * ss n)) / 1440) = 3/288000 * (1 / ss n) := by field_simp; norm_num
    have e' : 1 / (100000 * ss n) = 1/100000 * (1 / ss n) := by field_simp
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

omit hn in
lemma Ge_conj (m x : ℝ) : Ge m (-x) = (starRingEnd ℂ) (Ge m x) := by
  unfold Ge
  rw [map_inv₀, map_sub, map_one, map_mul, map_sub, map_one, 𝓾                  , ← 𝔾               , map_mul, 𝕂             , 𝓾                  ]
  congr 5; push_cast; ring

omit hn in
lemma Φ_neg (n : ℕ) (θ : ℝ) : ‖Φ n (-θ)‖ = ‖Φ n θ‖ := by
  have : Φ n (-θ) = (starRingEnd ℂ) (Φ n θ) := by
    unfold Φ
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [← Ge_conj]; congr 1; ring
  rw [this, 𝔰                ]

lemma farB (θ : ℝ) (h0 : ss n ≤ |θ|) (hpi : |θ| ≤ π) : ‖Φ n θ‖ ≤ 𝒜        (-(1 / (100000 * ss n))) := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at h0 hpi; exact farB' hn θ h0 hpi
  · rw [abs_of_nonpos h] at h0 hpi
    rw [← Φ_neg]; exact farB' hn (-θ) h0 hpi

omit hn in
lemma Ψ_norm (n : ℕ) (t : ℝ) : ‖Ψ n t‖ = ‖Φ n (τ n * t)‖ := by
  unfold Ψ
  rw [norm_mul, ← mul_neg, ← 𝓚                 , 𝓂                            , mul_one]

end good2

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

lemma far_small : ∀ᶠ n : ℕ in atTop, (1 + (π / τ n) ^ 2) * 𝒜        (-(1 / (100000 * ss n))) ≤ 1 := by
  have h2 : Tendsto ss atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨s_tendsto, good_ev.mono fun n hn => s_pos hn⟩
  have hinv : Tendsto (fun n => 1 / ss n) atTop atTop := (tendsto_inv_nhdsGT_zero.comp h2).congr fun n => by simp [one_div]
  have hx : Tendsto (fun n : ℕ => 1 / ss n / 100000) atTop atTop := hinv.atTop_div_const (by norm_num)
  have h3 := ((𝓖                                            3).comp hx).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (50 * 100000 ^ 3) by positivity))
  filter_upwards [good_ev, h3] with n hn a2
  have hs := s_pos hn
  have hsl := s_le hn
  have hκ := κ_bd
  have hκ0 := κ_pos
  simp only [𝒸            ] at a2
  have e0 : 1 / ss n / 100000 = 1 / (100000 * ss n) := by field_simp
  rw [e0] at a2
  set E := 𝒜        (-(1 / (100000 * ss n))) with hE
  have hE0 : 0 < E := 𝒩            _
  have e1 : (1 / (100000 * ss n)) ^ 3 * E = E / ss n ^ 3 / 100000 ^ 3 := by field_simp
  rw [e1, div_lt_div_iff₀ (by positivity) (by positivity)] at a2
  have c5 : 1 + (π / τ n) ^ 2 ≤ 50 / ss n ^ 3 := by
    rw [div_pow, tau_sq hn, div_div_eq_mul_div, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    have hp : π ^ 2 ≤ 10 := by have := 𝓷            ; have := 𝒴          ; nlinarith
    have : ss n ^ 3 ≤ 1 := pow_le_one₀ hs.le (by linarith)
    nlinarith
  calc (1 + (π / τ n) ^ 2) * E ≤ 50 / ss n ^ 3 * E := mul_le_mul_of_nonneg_right c5 hE0.le
    _ = 50 * (E / ss n ^ 3) := by ring
    _ ≤ 1 := by
        have : E / ss n ^ 3 * (50 * 100000 ^ 3) < 1 * 100000 ^ 3 := by linarith
        linarith

/-!  dominated convergence -/

noncomputable def Kk (n : ℕ) (t : ℝ) : ℂ := Set.indicator (Set.Ioc (-(π / τ n)) (π / τ n)) (Ψ n) t

lemma tau_tendsto : Tendsto (fun n => π / τ n) atTop atTop := by
  have hp := 𝒴          
  have h1 : Tendsto τ atTop (𝓝 0) := by
    refine of_sq_le _ 2 ?_
    filter_upwards [good_ev] with n hn
    have hs := s_pos hn
    have h6 := s_le hn
    have hk := κ_bd
    rw [tau_sq hn, div_le_iff₀ (by linarith [κ_pos])]
    have : ss n ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : Tendsto τ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h1, good_ev.mono fun n hn => tau_pos hn⟩
  exact (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hp

lemma Kk_lim (t : ℝ) : Tendsto (fun n => Kk n t) atTop (𝓝 ((𝒜        (-(1/2) * t ^ 2) : ℝ) : ℂ)) := by
  have h := clt t
  rw [show -(t ^ 2 / 2) = -(1/2) * t ^ 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [tau_tendsto.eventually_gt_atTop |t|] with n hn
  unfold Kk
  have a1 := abs_lt.1 hn
  rw [𝔃                   ]
  exact ⟨a1.1, a1.2.le⟩

lemma Kk_bound : ∀ᶠ n : ℕ in atTop, ∀ t, ‖Kk n t‖ ≤ 𝒜        (-(1/2000) * t ^ 2) + (1 + t ^ 2)⁻¹ := by
  filter_upwards [good_ev, far_small] with n hn hf t
  have hτ := tau_pos hn
  have hs := s_pos hn
  unfold Kk
  by_cases ht : t ∈ Set.Ioc (-(π / τ n)) (π / τ n)
  · rw [𝔃                    ht, Ψ_norm]
    have ht' : |t| ≤ π / τ n := abs_le.2 ⟨ht.1.le, ht.2⟩
    by_cases hc : |τ n * t| ≤ ss n
    · have h := nearB hn _ hc
      rw [mul_div_cancel_left₀ _ hτ.ne'] at h
      rw [neg_mul]
      have : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      linarith
    · have hpi : |τ n * t| ≤ π := by
        rw [abs_mul, abs_of_pos hτ]
        rwa [le_div_iff₀ hτ, mul_comm] at ht'
      have h := farB hn _ (not_le.1 hc).le hpi
      have h2 : 𝒜        (-(1 / (100000 * ss n))) ≤ (1 + t ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        have : t ^ 2 ≤ (π / τ n) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
        have := 𝒩            (-(1 / (100000 * ss n)))
        nlinarith
      have := 𝒩            (-(1/2000) * t ^ 2)
      linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

lemma Kk_int : Tendsto (fun n => ∫ t, Kk n t) atTop (𝓝 ((𝒞         (2 * π) : ℝ) : ℂ)) := by
  have hlim : ∫ t : ℝ, 𝒜        (-(1/2) * t ^ 2) = 𝒞         (2 * π) := by
    rw [integral_gaussian]; congr 1; ring
  rw [← hlim, ← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => 𝒜        (-(1/2000) * t ^ 2) + (1 + t ^ 2)⁻¹) ?_ ?_ ?_
    (Eventually.of_forall Kk_lim)
  · refine Eventually.of_forall fun n => ?_
    unfold Kk
    exact (Ψ_cont n).aestronglyMeasurable.indicator measurableSet_Ioc
  · exact Kk_bound.mono fun n h => Eventually.of_forall h
  · exact (integrable_exp_neg_mul_sq (by norm_num)).add integrable_inv_one_add_sq

/-!  the Euler product and eta -/

noncomputable def Pf (N : ℕ) (s : ℝ) : ℝ := ∏ i ∈ range N, (1 - 𝒜        (-(s * (i + 1))))
noncomputable def Lf (s : ℝ) : ℝ := ‖∏' n : ℕ, (1 - (𝒦           (-(s:ℂ))) ^ (n + 1))‖

lemma term_mem (s : ℝ) (hs : 0 < s) (i : ℕ) : 0 < 1 - 𝒜        (-(s * (i + 1))) ∧ 1 - 𝒜        (-(s * (i + 1))) ≤ 1 := by
  have : 𝒜        (-(s * (i + 1))) < 1 := by
    rw [𝓜                  ]
    have : 0 < s * ((i:ℝ) + 1) := by positivity
    linarith
  exact ⟨by linarith, by linarith [𝒩            (-(s * (i + 1)))]⟩

lemma Pf_pos (N : ℕ) (s : ℝ) (hs : 0 < s) : 0 < Pf N s := prod_pos fun i _ => (term_mem s hs i).1

lemma Pf_tendsto (s : ℝ) (hs : 0 < s) : Tendsto (fun N => Pf N s) atTop (𝓝 (Lf s)) := by
  have hq : ‖𝒦           (-(s:ℂ))‖ < 1 := by
    rw [𝓁               ]; simp [hs]
  have h := (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  have h2 := h.norm
  refine h2.congr fun N => ?_
  unfold Pf
  have : ∏ i ∈ range N, (1 - 𝒦           (-(s:ℂ)) ^ (i + 1)) = ((∏ i ∈ range N, (1 - 𝒜        (-(s * (i + 1)))) : ℝ) : ℂ) := by
    push_cast
    refine prod_congr rfl fun i _ => ?_
    rw [← 𝓆                  ]; congr 2; push_cast; ring
  rw [this, 𝒬                , 𝒯                  ]
  exact (Pf_pos N s hs).le

lemma weier (x : ℕ → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (S : Finset ℕ) : 1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hp : ∏ i ∈ S, (1 - x i) ≤ 1 := prod_le_one (fun i _ => sub_nonneg.2 (h1 i)) fun i _ => by linarith [h0 i]
    have hp0 : 0 ≤ ∏ i ∈ S, (1 - x i) := prod_nonneg fun i _ => sub_nonneg.2 (h1 i)
    nlinarith [h0 a, h1 a]

/-- `∑_{i ∈ [n,N)} e^{-s(i+1)} ≤ e^{-sn}/s` -/
lemma tail_sum (s : ℝ) (hs : 0 < s) (n N : ℕ) (h : n ≤ N) : s * ∑ i ∈ Ico n N, 𝒜        (-(s * (i + 1))) ≤ 𝒜        (-(s * n)) := by
  have hk : ∀ i ∈ Ico n N, s * 𝒜        (-(s * (i + 1))) ≤ 𝒜        (-(s * (i:ℝ))) - 𝒜        (-(s * ((i + 1 : ℕ) : ℝ))) := by
    intro i _
    have e : 𝒜        (-(s * i)) = 𝒜        (-(s * (i + 1))) * 𝒜        s := by rw [← 𝒳           ]; congr 1; ring
    have := 𝒲                   s
    have hp := 𝒩            (-(s * ((i:ℝ) + 1)))
    rw [e]; push_cast; nlinarith
  rw [mul_sum]
  refine (sum_le_sum hk).trans ?_
  have ht : ∀ M, n ≤ M → ∑ i ∈ Ico n M, (𝒜        (-(s * (i:ℝ))) - 𝒜        (-(s * ((i + 1 : ℕ) : ℝ)))) = 𝒜        (-(s * n)) - 𝒜        (-(s * M)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; ring
  rw [ht N h]
  linarith [𝒩            (-(s * (N:ℝ)))]

lemma Lf_bounds (s : ℝ) (hs : 0 < s) (n : ℕ) : Pf n s * (1 - 𝒜        (-(s * n)) / s) ≤ Lf s ∧ Lf s ≤ Pf n s := by
  have hPn := Pf_pos n s hs
  have hsplit : ∀ N, n ≤ N → Pf N s = Pf n s * ∏ i ∈ Ico n N, (1 - 𝒜        (-(s * (i + 1)))) := by
    intro N hN
    unfold Pf; rw [prod_range_mul_prod_Ico _ hN]
  constructor
  · refine ge_of_tendsto (Pf_tendsto s hs) ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [hsplit N hN]
    refine mul_le_mul_of_nonneg_left ?_ hPn.le
    refine le_trans ?_ (weier (fun i => 𝒜        (-(s * (i + 1)))) (fun i => (𝒩            _).le) (fun i => by linarith [(term_mem s hs i).1]) (Ico n N))
    have := tail_sum s hs n N hN
    have : ∑ i ∈ Ico n N, 𝒜        (-(s * (i + 1))) ≤ 𝒜        (-(s * n)) / s := by rw [le_div_iff₀ hs]; linarith
    linarith
  · refine le_of_tendsto (Pf_tendsto s hs) ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [hsplit N hN]
    refine mul_le_of_le_one_right hPn.le (prod_le_one (fun i _ => (term_mem s hs i).1.le) fun i _ => (term_mem s hs i).2)

lemma eta_norm (s : ℝ) (z : ℂ) (hz : z = Complex.I * ((s / (2 * π) : ℝ) : ℂ)) : ‖ModularForm.eta z‖ = 𝒜        (-(s / 24)) * Lf s := by
  have hp := 𝒴          
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold ModularForm.eta Lf
  rw [norm_mul]
  congr 1
  · unfold Function.Periodic.qParam
    rw [𝓁               , hz]
    congr 1
    have : 2 * (π:ℂ) * Complex.I * (Complex.I * ((s / (2 * π) : ℝ) : ℂ)) / (24 : ℝ) = ((-(s / 24) : ℝ) : ℂ) := by
      push_cast
      field_simp
      rw [𝓣           ]; ring
    rw [show ((24:ℝ):ℂ) = (24:ℂ) by norm_num] at this
    first
      | (rw [this, 𝓌                ])
      | (push_cast at this ⊢; rw [this]; norm_num)
  · congr 1
    refine tprod_congr fun n => ?_
    rw [ModularForm.eta_q_eq_cexp, hz, ← 𝓆                  ]
    congr 2
    push_cast
    field_simp
    rw [𝓣           ]; ring

/-- the functional equation -/
lemma Lf_fe (s : ℝ) (hs : 0 < s) : 𝒜        (-(4 * π ^ 2 / s / 24)) * Lf (4 * π ^ 2 / s) = 𝒞         (s / (2 * π)) * (𝒜        (-(s / 24)) * Lf s) := by
  have hp := 𝒴          
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set z : ℂ := Complex.I * ((s / (2 * π) : ℝ) : ℂ) with hz
  have hr : 0 < s / (2 * π) := by positivity
  have him : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show 0 < z.im
    have : z.im = s / (2 * π) := by rw [hz, 𝔳             , 𝕄           , 𝕆           , 𝓌                , 𝔮                ]; ring
    rw [this]; exact hr
  have h := ModularForm.eta_comp_eq_csqrt_I_inv him
  have hn := congrArg norm h
  have e1 : (ModularForm.eta ∘ (fun x => -1 / x)) z = ModularForm.eta (Complex.I * (((4 * π ^ 2 / s) / (2 * π) : ℝ) : ℂ)) := by
    show ModularForm.eta (-1 / z) = _
    congr 1
    rw [hz]; push_cast
    field_simp
    rw [𝓣           ]; ring
  rw [e1, eta_norm (4 * π ^ 2 / s) _ rfl] at hn
  rw [hn]
  have hI : ‖Complex.sqrt Complex.I‖ = 1 := by
    rw [_root_.sqrt_eq_exp Complex.I_ne_zero, 𝓁               ]
    rw [𝔵            ]; simp
  have hzn : ‖z‖ = s / (2 * π) := by
    rw [hz, norm_mul, 𝓬             , one_mul, 𝒬                , 𝒯                   hr.le]
  have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hzn]; exact hr
  have hsq : ‖Complex.sqrt z‖ = 𝒞         (s / (2 * π)) := by
    rw [_root_.sqrt_eq_exp hz0, 𝓁               , 𝕒                , 𝕓                    hr, ← hzn]
    congr 1
    simp [𝔴             ]
    try ring
  show ‖(Complex.sqrt Complex.I)⁻¹ • (Complex.sqrt z * ModularForm.eta z)‖ = _
  rw [norm_smul, norm_inv, hI, inv_one, one_mul, norm_mul, hsq, eta_norm s z hz]

lemma Lf_one : Tendsto Lf atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => 1 - 𝒜        (-(s * (0:ℕ))) / s) atTop (𝓝 (1 - 0)) := by
    have : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine (this.congr fun s => ?_).const_sub 1
    simp
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have := (Lf_bounds s hs 0).1
    simpa [Pf] using this
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have := (Lf_bounds s hs 0).2
    simpa [Pf] using this

lemma Lf_pos (s : ℝ) (hs : 0 < s) : 0 < Lf s := by
  -- choose n large
  have hlim : Tendsto (fun n : ℕ => 𝒜        (-(s * n)) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => s * (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hs
    have := (𝕎.comp                                    h1).div_const s
    rwa [zero_div] at this
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have := (Lf_bounds s hs n).1
  have := Pf_pos n s hs
  have : 0 < Pf n s * (1 - 𝒜        (-(s * n)) / s) := mul_pos this (by linarith)
  linarith

/-- asymptotics of the partition-type normalisation -/
lemma Z_lim : Tendsto (fun n : ℕ => (Pf n (ss n))⁻¹ * 𝒜        (-(ss n * n)) * 𝒞         (2 * π / ss n)) atTop (𝓝 1) := by
  have hp := 𝒴          
  have h2 : Tendsto ss atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨s_tendsto, good_ev.mono fun n hn => s_pos hn⟩
  have hinv : Tendsto (fun n => 4 * π ^ 2 / ss n) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop (show 0 < 4 * π ^ 2 by positivity)
    exact this.congr fun n => by simp [div_eq_mul_inv]
  have l1 := Lf_one.comp hinv
  have l2 : Tendsto (fun n => 𝒜        (-(ss n / 24))) atTop (𝓝 1) := by
    have := (s_tendsto.div_const 24).neg.rexp
    simpa using this
  have l3 : Tendsto (fun n => Lf (ss n) / Pf n (ss n)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - 𝒜        (-(ss n * n)) / ss n) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 𝒜        (-(ss n * n)) / ss n) atTop (𝓝 0) := by
        have hb := s_tendsto.const_mul 15
        rw [mul_zero] at hb
        refine squeeze_zero' ?_ ?_ hb
        · filter_upwards [good_ev] with n hn
          exact div_nonneg (𝒩            _).le (s_pos hn).le
        · filter_upwards [good_ev] with n hn
          have hs := s_pos hn
          have hU := U_pos hn
          have hE := U_exp hn
          have hin := inv_n_le hn
          have h15 : (15:ℝ) / n = 15 * (1 / n) := by ring
          rw [div_le_iff₀ hs]
          have : 𝒜        (-(ss n * n)) ≤ Uu n ^ 2 * 𝒜        (-Uu n) := le_mul_of_one_le_left (𝒩            _).le (one_le_pow₀ (by linarith))
          nlinarith
      have := this.const_sub 1
      rwa [sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [good_ev] with n hn
      have hs := s_pos hn
      rw [le_div_iff₀ (Pf_pos n _ hs)]
      have := (Lf_bounds (ss n) hs n).1
      linarith
    · filter_upwards [good_ev] with n hn
      have hs := s_pos hn
      rw [div_le_one (Pf_pos n _ hs)]
      exact (Lf_bounds (ss n) hs n).2
  have h := (l2.mul (l1.inv₀ one_ne_zero)).mul l3
  norm_num at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have hs := s_pos hn
  have hP := Pf_pos n _ hs
  have hL := Lf_pos _ hs
  have hL' := Lf_pos (4 * π ^ 2 / ss n) (by positivity)
  have hfe := Lf_fe (ss n) hs
  have hsn : 4 * π ^ 2 / ss n / 24 = ss n * n := by
    have := s_sq_n hn
    rw [div_div, div_eq_iff (by positivity)]
    unfold κ at this; nlinarith
  rw [hsn] at hfe
  have hsq : 𝒞         (2 * π / ss n) * 𝒞         (ss n / (2 * π)) = 1 := by
    rw [← 𝒻             (by positivity)]
    have : 2 * π / ss n * (ss n / (2 * π)) = 1 := by field_simp
    rw [this, 𝓐            ]
  have e : 𝒜        (-(ss n * n)) * 𝒞         (2 * π / ss n) = 𝒜        (-(ss n / 24)) * Lf (ss n) * (Lf (4 * π ^ 2 / ss n))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hL'.ne']
    calc 𝒜        (-(ss n * n)) * 𝒞         (2 * π / ss n) * Lf (4 * π ^ 2 / ss n) =
        𝒞         (2 * π / ss n) * (𝒜        (-(ss n * n)) * Lf (4 * π ^ 2 / ss n)) := by ring
      _ = (𝒞         (2 * π / ss n) * 𝒞         (ss n / (2 * π))) * (𝒜        (-(ss n / 24)) * Lf (ss n)) := by rw [hfe]; ring
      _ = _ := by rw [hsq, one_mul]
  rw [show (Pf n (ss n))⁻¹ * 𝒜        (-(ss n * n)) * 𝒞         (2 * π / ss n) = (Pf n (ss n))⁻¹ * (𝒜        (-(ss n * n)) * 𝒞         (2 * π / ss n)) from mul_assoc _ _ _, e]
  field_simp

/-!  coefficients -/

/-- number of partitions -/
noncomputable def pp (n : ℕ) : ℝ := (𝓇            (Nat.Partition n) : ℝ)

noncomputable def Yk (K : ℕ) : PowerSeries ℝ := PowerSeries.mk fun j => if K ∣ j then 1 else 0

lemma Yk_mul (K : ℕ) (hK : 0 < K) : (1 - (PowerSeries.X : PowerSeries ℝ) ^ K) * Yk K = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  unfold Yk
  simp only [PowerSeries.coeff_mk]
  rcases n.eq_zero_or_pos with h | h
  · subst h; simp; omega
  · rw [if_neg h.ne' (t := (1:ℝ))]
    by_cases hd : K ∣ n
    · have hle := Nat.le_of_dvd h hd
      rw [if_pos hd, if_pos hle, if_pos (Nat.dvd_sub hd dvd_rfl), sub_self]
    · rw [if_neg hd]
      split_ifs with h1 h2
      · exact absurd ((Nat.dvd_sub_iff_left h1 dvd_rfl).1 h2) hd
      · simp
      · simp

open scoped PowerSeries.WithPiTopology in
lemma card_coeff (n : ℕ) : pp n = PowerSeries.coeff n (∏ i ∈ range n, Yk (i + 1)) := by
  classical
  have h := 𝔚                                                   ℝ (fun i => i ≤ n)
  have h2 : HasProd (fun i : ℕ => if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1)
      (∏ i ∈ range n, Yk (i + 1)) := by
    have h3 := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ℕ) (f := fun i : ℕ => if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1)
      (s := range n) (fun i hi => if_neg (by simpa using hi))
    have h3e : ∏ i ∈ range n, (if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1) = ∏ i ∈ range n, Yk (i + 1) := ?_
    · rw [← h3e]; exact h3
    refine prod_congr rfl fun i hi => ?_
    rw [if_pos (by have := mem_range.1 hi; omega)]
    have hc : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℝ) ^ (i + 1)) = 0 := by simp
    have h4 := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc
    simp only [← pow_mul] at h4
    have h5 := Yk_mul (i + 1) (𝔘            i)
    have hne : (1 - (PowerSeries.X : PowerSeries ℝ) ^ (i + 1)) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h5; exact zero_ne_one h5
    exact mul_left_cancel₀ hne (h4.trans h5.symm)
  have h6 := h.unique h2
  rw [← h6, PowerSeries.coeff_mk]
  unfold pp
  congr 1
  rw [← card_univ]
  congr 1
  symm
  unfold 𝔙                       
  rw [filter_true_of_mem]
  intro p _ i hi
  rw [← p.parts_sum]
  exact 𝓳                      hi

/-- complex evaluation of absolutely convergent series -/
def Ev (A : PowerSeries ℝ) (z B : ℂ) : Prop := (Summable fun j => ‖((PowerSeries.coeff j A : ℝ) : ℂ) * z ^ j‖) ∧
  HasSum (fun j => ((PowerSeries.coeff j A : ℝ) : ℂ) * z ^ j) B

lemma Ev_mul (A A' : PowerSeries ℝ) (z B B' : ℂ) (h : Ev A z B) (h' : Ev A' z B') : Ev (A * A') z (B * B') := by
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 h'.1
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 h'.1
  rw [h.2.tsum_eq, h'.2.tsum_eq] at h2
  have e : ∀ n, ((PowerSeries.coeff n (A * A') : ℝ) : ℂ) * z ^ n = ∑ kl ∈ antidiagonal n, (((PowerSeries.coeff kl.1 A : ℝ) : ℂ) * z ^ kl.1) * (((PowerSeries.coeff kl.2 A' : ℝ) : ℂ) * z ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← mem_antidiagonal.1 hx, pow_add]; ring
  constructor
  · simp only [e]; exact h1
  · simp only [e]; rw [h2]; exact h1.of_norm.hasSum

lemma Ev_one (z : ℂ) : Ev 1 z 1 := by
  have h1 : ∀ j, j ∉ ({0} : Finset ℕ) → ((PowerSeries.coeff j (1 : PowerSeries ℝ) : ℝ) : ℂ) * z ^ j = 0 := by
    intro j hj
    rw [PowerSeries.coeff_one, if_neg (by simpa using hj)]; simp
  constructor
  · exact (hasSum_sum_of_ne_finset_zero (s := ({0} : Finset ℕ)) (f := fun j => ‖((PowerSeries.coeff j (1 : PowerSeries ℝ) : ℝ) : ℂ) * z ^ j‖) (L := SummationFilter.unconditional ℕ) fun i hi => by rw [h1 i hi, norm_zero]).summable
  · have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h1
    simpa using this

lemma Ev_Y (K : ℕ) (hK : 0 < K) (z : ℂ) (hz : ‖z‖ < 1) : Ev (Yk K) z ((1 - z ^ K)⁻¹) := by
  have hinj : 𝓼                  (fun m : ℕ => K * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hK h
  have hzK : ‖z ^ K‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hK.ne'
  have hoff : ∀ x, x ∉ Set.range (fun m : ℕ => K * m) → ((PowerSeries.coeff x (Yk K) : ℝ) : ℂ) * z ^ x = 0 := by
    intro x hx
    unfold Yk
    rw [PowerSeries.coeff_mk, if_neg (fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩)]; simp
  have hon : ∀ m, ((PowerSeries.coeff (K * m) (Yk K) : ℝ) : ℂ) * z ^ (K * m) = (z ^ K) ^ m := by
    intro m
    unfold Yk
    rw [PowerSeries.coeff_mk, if_pos (dvd_mul_right K m), pow_mul]; simp
  constructor
  · refine (hinj.summable_iff (fun x hx => by rw [hoff x hx, norm_zero])).1 ?_
    simp only [𝓿                , hon]
    simpa using summable_geometric_of_lt_one (norm_nonneg _) hzK
  · refine (hinj.hasSum_iff hoff).1 ?_
    simp only [𝓿                , hon]
    exact hasSum_geometric_of_norm_lt_one hzK

lemma Ev_prod (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) : Ev (∏ i ∈ range n, Yk (i + 1)) z (∏ i ∈ range n, (1 - z ^ (i + 1))⁻¹) := by
  induction n with
  | zero => simpa using Ev_one z
  | succ n ih => rw [prod_range_succ, prod_range_succ]; exact Ev_mul _ _ _ _ _ ih (Ev_Y (n+1) (𝔘            n) z hz)

lemma prod_val {n : ℕ} (hn : 1000 ≤ n) (θ : ℝ) : ∏ i ∈ range n, (1 - 𝒦           (-(ss n) + Complex.I * θ) ^ (i + 1))⁻¹ =
    (((Pf n (ss n))⁻¹ : ℝ) : ℂ) * Φ n θ := by
  have hs := s_pos hn
  unfold Pf Φ
  rw [← prod_inv_distrib, 𝓽                  , ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨t1, t2⟩ := term_mem (ss n) hs i
  set q := 𝒜        (-(ss n * (i + 1))) with hq
  have hq0 : 0 < q := 𝒩            _
  have hm : mk n i = q / (1 - q) := by
    unfold mk bm
    have : 𝒜        (ss n * (i + 1)) = q⁻¹ := by rw [hq, ← 𝓉           , neg_neg]
    rw [this]; field_simp
  have hz : 𝒦           (-(ss n) + Complex.I * θ) ^ (i + 1) = (q : ℂ) * 𝒦           (Complex.I * (((i:ℝ) + 1) * θ : ℝ)) := by
    rw [hq, ← 𝓆                  , 𝔀                 , ← 𝓔              ]
    congr 1; push_cast; ring
  rw [hz]
  unfold Ge
  rw [hm, 𝔭                 , ← mul_inv]
  congr 1
  have h1 : ((1 - q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast t1.ne'
  push_cast at h1 ⊢
  field_simp
  ring

lemma main_id {n : ℕ} (hn : 1000 ≤ n) : 2 * π * ((pp n : ℂ) * (𝒜        (-(ss n * n)) : ℝ)) =
    (((Pf n (ss n))⁻¹ * τ n : ℝ) : ℂ) * ∫ t, Kk n t := by
  have hτ := tau_pos hn
  have hp := 𝒴          
  have hs := s_pos hn
  set A := ∏ i ∈ range n, Yk (i + 1) with hA
  set ρ := 𝒜        (-ss n) with hρ
  have hρ1 : ρ < 1 := by rw [hρ, 𝓜                  ]; linarith
  have hρ0 : 0 < ρ := 𝒩            _
  have hzn : ∀ θ : ℝ, ‖𝒦           (-(ss n) + Complex.I * θ)‖ = ρ := by
    intro θ; rw [𝓁               , hρ]; congr 1; simp
  have hsum0 : Summable fun j => |PowerSeries.coeff j A| * ρ ^ j := by
    have := (Ev_prod n (𝒦           (-(ss n) + Complex.I * (0:ℝ))) (by rw [hzn]; exact hρ1)).1
    refine this.congr fun j => ?_
    rw [norm_mul, norm_pow, hzn, 𝒬                , 𝒪               ]
  -- termwise integration
  have hint : HasSum (fun j : ℕ => ∫ θ in (-π)..π, ((PowerSeries.coeff j A : ℝ) : ℂ) * 𝒦           (-(ss n) + Complex.I * θ) ^ j * 𝒦           (-(Complex.I * (n * θ : ℝ))))
      (∫ θ in (-π)..π, (∏ i ∈ range n, (1 - 𝒦           (-(ss n) + Complex.I * θ) ^ (i + 1))⁻¹) * 𝒦           (-(Complex.I * (n * θ : ℝ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => |PowerSeries.coeff j A| * ρ ^ j) ?_ ?_ ?_ ?_ ?_
    · intro j
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · intro j
      refine Eventually.of_forall fun θ _ => ?_
      rw [norm_mul, norm_mul, norm_pow, hzn, 𝒬                , 𝒪               , ← mul_neg, ← 𝓚                 , 𝓂                            , mul_one]
    · exact Eventually.of_forall fun θ _ => hsum0
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      exact ((Ev_prod n _ (by rw [hzn]; exact hρ1)).2).mul_right _
  have hterm : ∀ j : ℕ, ∫ θ in (-π)..π, ((PowerSeries.coeff j A : ℝ) : ℂ) * 𝒦           (-(ss n) + Complex.I * θ) ^ j * 𝒦           (-(Complex.I * (n * θ : ℝ))) =
      if j = n then 2 * π * ((pp n : ℂ) * (𝒜        (-(ss n * n)) : ℝ)) else 0 := by
    intro j
    have e : ∀ θ : ℝ, ((PowerSeries.coeff j A : ℝ) : ℂ) * 𝒦           (-(ss n) + Complex.I * θ) ^ j * 𝒦           (-(Complex.I * (n * θ : ℝ))) =
        (((PowerSeries.coeff j A : ℝ) : ℂ) * (𝒜        (-(ss n * j)) : ℝ)) * 𝒦           (Complex.I * (((j:ℤ) - (n:ℤ) : ℤ) : ℂ) * θ) := by
      intro θ
      rw [← 𝓆                  , 𝔀                 , mul_assoc, mul_assoc, ← 𝓔              , ← 𝓔              ]
      congr 2; push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, int_exp]
    by_cases h : j = n
    · subst h
      rw [if_pos rfl, if_pos (by simp), hA, card_coeff]; ring
    · rw [if_neg h, if_neg (by omega), mul_zero]
  simp only [hterm] at hint
  have h1 := hint.unique (hasSum_ite_eq n _)
  rw [← h1]
  simp only [prod_val hn, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  have hK : ∫ t, Kk n t = ((τ n)⁻¹ : ℝ) * ∫ θ in (-π)..π, Φ n θ * 𝒦           (-(Complex.I * (n * θ : ℝ))) := by
    have hab : -(π / τ n) ≤ π / τ n := by
      have : 0 < π / τ n := by positivity
      linarith
    unfold Kk
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
    have := intervalIntegral.integral_comp_mul_left (a := -(π / τ n)) (b := π / τ n)
      (fun θ => Φ n θ * 𝒦           (-(Complex.I * (n * θ : ℝ)))) hτ.ne'
    rw [mul_neg, mul_div_cancel₀ _ hτ.ne', 𝔩                ] at this
    exact this
  rw [hK]
  have : (τ n : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  push_cast
  field_simp

lemma main_re {n : ℕ} (hn : 1000 ≤ n) : 2 * π * (pp n * 𝒜        (-(ss n * n))) = (Pf n (ss n))⁻¹ * τ n * (∫ t, Kk n t).re := by
  have h := congrArg 𝔪          (main_id hn)
  rw [𝓸                    ] at h
  rw [← h]
  have : (2 * (π:ℂ) * ((pp n : ℂ) * (𝒜        (-(ss n * n)) : ℝ))) = ((2 * π * (pp n * 𝒜        (-(ss n * n))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, 𝓌                ]

/-- the Hardy-Ramanujan main term -/
noncomputable def HR (n : ℕ) : ℝ := 𝒜        (π * 𝒞         (2 * n / 3)) / (4 * 𝒞         3 * n)

theorem hardy_ramanujan : Tendsto (fun n : ℕ => pp n / HR n) atTop (𝓝 1) := by
  have hp := 𝒴          
  have hI : Tendsto (fun n => (∫ t, Kk n t).re) atTop (𝓝 (𝒞         (2 * π))) := by
    have := (𝕁.tendsto                     _).comp Kk_int
    rwa [𝓌                ] at this
  have hs0 : 𝒞         (2 * π) ≠ 0 := by positivity
  have h := Z_lim.mul (hI.div_const (𝒞         (2 * π)))
  rw [div_self hs0, one_mul] at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have h0 : (0:ℝ) < n := by have := n_pos hn; linarith
  have hs := s_pos hn
  have hτ := tau_pos hn
  have hm := main_re hn
  have hκ := κ_pos
  have e2 : π * 𝒞         (2 * n / 3) = 2 * (ss n * n) := by
    have hsq : (π * 𝒞         (2 * n / 3)) ^ 2 = (2 * (ss n * n)) ^ 2 := by
      rw [mul_pow, 𝒿            (by positivity), mul_pow, mul_pow, s_sq hn]; unfold κ; field_simp; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  set II := (∫ t, Kk n t).re with hII
  set Z := (Pf n (ss n))⁻¹ with hZ
  have ha : pp n = Z * τ n * II * 𝒜        (ss n * n) / (2 * π) := by
    rw [eq_div_iff (by positivity), ← hm, 𝓉           ]
    have := 𝒩            (ss n * n)
    field_simp
  -- constants: τ * 4√3 n /(2π) = sqrt(2π/s)/sqrt(2π)
  have hc : τ n * (4 * 𝒞         3 * n) / (2 * π) = 𝒞         (2 * π / ss n) / 𝒞         (2 * π) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, tau_sq hn, 𝒿            (by norm_num), 𝒿            (by positivity), 𝒿            (by positivity)]
    have h5 := s_sq_n hn
    have h6 : ss n ^ 3 * ((4:ℝ) ^ 2 * 3 * n ^ 2) = 48 * (ss n ^ 2 * n) ^ 2 / ss n := by field_simp; ring
    have h7 : ss n ^ 3 / (4 * κ) * ((4:ℝ) ^ 2 * 3 * n ^ 2) / (2 * π) ^ 2 = (ss n ^ 3 * ((4:ℝ) ^ 2 * 3 * n ^ 2)) / (4 * κ) / (2 * π) ^ 2 := by ring
    rw [h7, h6, h5]
    unfold κ
    field_simp
    norm_num
  unfold HR
  rw [ha, e2]
  have hexp : 𝒜        (2 * (ss n * n)) = 𝒜        (ss n * n) * 𝒜        (ss n * n) := by rw [← 𝒳           ]; congr 1; ring
  rw [hexp, 𝓉           ]
  have hE := 𝒩            (ss n * n)
  have h3 : 𝒞         3 ≠ 0 := by positivity
  have hl : Z * τ n * II * 𝒜        (ss n * n) / (2 * π) / (𝒜        (ss n * n) * 𝒜        (ss n * n) / (4 * 𝒞         3 * n)) =
      Z * (𝒜        (ss n * n))⁻¹ * II * (τ n * (4 * 𝒞         3 * n) / (2 * π)) := by
    field_simp
  rw [hl, hc]
  field_simp

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-!  partitions with a given part -/

open scoped Classical in
def addPart (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (Q : Nat.Partition (n - m)) : Nat.Partition n where
  parts := m ::ₘ Q.parts
  parts_pos := by
    intro i hi
    rcases 𝓋.1                 hi with h | h
    · rw [h]; exact hm
    · exact Q.parts_pos h
  parts_sum := by rw [𝓠                , Q.parts_sum]; omega

lemma addPart_inj (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) : 𝓼                  (addPart n m hm hmn) := by
  intro Q Q' h
  have := congrArg 𝓒                   h
  unfold addPart at this
  exact 𝓅                 ((𝓰                       m).1 this)

open scoped Classical in
lemma pp_nonneg (n : ℕ) : 0 ≤ pp n := Nat.cast_nonneg _

open scoped Classical in
open scoped Classical in
lemma pp_mono : Monotone pp := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold pp
  have h := 𝔨                            _ (addPart_inj (n+1) 1 one_pos (by omega))
  simp only [𝔊                 ] at h
  exact_mod_cast h

noncomputable def Tp (n : ℕ) : ℝ := ∑ i ∈ range n, pp i

/-!  summation -/

/-- the target -/
noncomputable def FF (n : ℕ) : ℝ := 𝒜        (𝒞         (2 * (n : ℝ) / 3) * Real.pi) / (2 * Real.pi * 𝒞         (2 * (n : ℝ)))

noncomputable def cc : ℝ := π * 𝒞         (2 / 3)
lemma cc_pos : 0 < cc := by unfold cc; have := 𝒴          ; positivity

lemma expo (n : ℕ) : 𝒞         (2 * (n : ℝ) / 3) * Real.pi = cc * 𝒞         n := by
  unfold cc
  rw [show 2 * (n:ℝ) / 3 = 2 / 3 * n by ring, 𝒻             (by norm_num)]; ring

lemma FF_eq (n : ℕ) : FF n = 𝒜        (cc * 𝒞         n) / (2 * π * 𝒞         2 * 𝒞         n) := by
  unfold FF
  rw [expo, 𝒻             (by norm_num)]; ring_nf

lemma HR_eq (n : ℕ) : HR n = 𝒜        (cc * 𝒞         n) / (4 * 𝒞         3 * n) := by
  unfold HR
  rw [← expo, mul_comm π]

/-- `FF n / HR n = √(6n)/π` -/
lemma FF_HR (n : ℕ) (hn : 0 < n) : FF n = HR n * (𝒞         (6 * n) / π) := by
  have hp := 𝒴          
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [FF_eq, HR_eq, show 6 * (n:ℝ) = 2 * 3 * n by ring, 𝒻             (by norm_num), 𝒻             (by norm_num)]
  have h2 : 𝒞         2 * 𝒞         2 = 2 := 𝒵                  (by norm_num)
  have h3 : 𝒞         3 ≠ 0 := by positivity
  have hn2 : 𝒞         n * 𝒞         n = n := 𝒵                  hn0.le
  have hs : 𝒞         (n:ℝ) ≠ 0 := by positivity
  have hs2 : 𝒞         2 ≠ 0 := by positivity
  have hE := 𝒩            (cc * 𝒞         n)
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  calc 𝒜        (cc * 𝒞         n) * (4 * 𝒞         3 * n * π) = 𝒜        (cc * 𝒞         n) * 𝒞         3 * π * (2 * 2 * n) := by ring
    _ = 𝒜        (cc * 𝒞         n) * 𝒞         3 * π * (2 * (𝒞         2 * 𝒞         2) * (𝒞         n * 𝒞         n)) := by rw [h2, hn2]
    _ = _ := by ring

lemma inv_sqrt : Tendsto (fun n : ℕ => 1 / 𝒞         n) atTop (𝓝 0) := by
  have h := (𝓺.comp                       tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds.div_atTop h

/-- `(FF(n+1) - FF n)/HR n → 1` -/
lemma FF_step : Tendsto (fun n : ℕ => (FF (n+1) - FF n) / HR n) atTop (𝓝 1) := by
  have hp := 𝒴          
  have hc := cc_pos
  -- d n = c(√(n+1) - √n)
  set d : ℕ → ℝ := fun n => cc * (𝒞         ((n+1 : ℕ):ℝ) - 𝒞         n) with hd
  have hd1 : Tendsto (fun n : ℕ => d n * 𝒞         n) atTop (𝓝 (cc / 2)) := by
    have hr : Tendsto (fun n : ℕ => 𝒞         (((n+1 : ℕ):ℝ) / n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1:ℝ) + 1 / n) atTop (𝓝 (1 + 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_add 1
      rw [add_zero] at h1
      have := (𝒷.tendsto                    1).comp h1
      rw [𝓐            ] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      simp only [𝒸            ]
      congr 1; push_cast; field_simp
    have h2 : Tendsto (fun n : ℕ => cc / (𝒞         (((n+1 : ℕ):ℝ) / n) + 1)) atTop (𝓝 (cc / 2)) := by
      have := (tendsto_const_nhds (x := cc)).div (hr.add_const 1) (by norm_num)
      rw [show (1:ℝ) + 1 = 2 by norm_num] at this
      exact this
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < 𝒞         (n:ℝ) := 𝒱.2             hn0
    have hs1 : 0 < 𝒞         ((n+1 : ℕ):ℝ) := 𝒱.2             (by positivity)
    have q1 : 𝒞         (n:ℝ) * 𝒞         n = n := 𝒵                  hn0.le
    have q2 : 𝒞         ((n+1 : ℕ):ℝ) * 𝒞         ((n+1 : ℕ):ℝ) = ((n+1 : ℕ):ℝ) := 𝒵                  (by positivity)
    have hdiff : (𝒞         ((n+1 : ℕ):ℝ) - 𝒞         n) * (𝒞         ((n+1 : ℕ):ℝ) + 𝒞         n) = 1 := by
      push_cast at q2 ⊢; nlinarith
    rw [𝓶             (by positivity)]
    simp only [hd]
    rw [div_eq_iff (by positivity)]
    have : cc * (𝒞         ((n+1 : ℕ):ℝ) - 𝒞         n) * 𝒞         n * (𝒞         ((n+1 : ℕ):ℝ) / 𝒞         n + 1) =
        cc * ((𝒞         ((n+1 : ℕ):ℝ) - 𝒞         n) * (𝒞         ((n+1 : ℕ):ℝ) + 𝒞         n)) := by field_simp
    rw [this, hdiff, mul_one]
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have := hd1.mul inv_sqrt
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 𝒞         (n:ℝ) ≠ 0 := by positivity
    field_simp
  -- (e^d - 1) √n → c/2
  have he : Tendsto (fun n : ℕ => (𝒜        (d n) - 1) * 𝒞         n) atTop (𝓝 (cc / 2)) := by
    have hslope : Tendsto (fun n : ℕ => dslope 𝒜        0 (d n)) atTop (𝓝 1) := by
      have hcont : Continuous (dslope 𝒜        0) := by
        rw [← continuousOn_univ]
        exact (continuousOn_dslope (by simp)).2 ⟨𝔇.continuousOn                  , 𝓻.differentiableAt                      ⟩
      have := (hcont.tendsto 0).comp hd0
      rw [dslope_same, 𝕟             , 𝒽            ] at this
      exact this
    have := hslope.mul hd1
    rw [one_mul] at this
    refine this.congr fun n => ?_
    have hs : dslope 𝒜        0 (d n) * d n = 𝒜        (d n) - 1 := by
      have := sub_smul_dslope 𝒜        0 (d n)
      rw [sub_zero, smul_eq_mul, 𝒽            ] at this
      linarith
    rw [← hs]; ring
  -- sqrt ratio
  have hrat : Tendsto (fun n : ℕ => 𝒞         n / 𝒞         ((n+1 : ℕ):ℝ)) atTop (𝓝 1) := by
    have := (𝒷.tendsto                    1).comp (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [𝓐            ] at this
    refine this.congr fun n => ?_
    simp only [𝒸            ]
    rw [𝓶             (by positivity)]; push_cast; rfl
  have hrat2 : Tendsto (fun n : ℕ => (𝒞         n / 𝒞         ((n+1 : ℕ):ℝ) - 1) * 𝒞         n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(d n / cc) * (𝒞         n / 𝒞         ((n+1 : ℕ):ℝ))) atTop (𝓝 (-(0 / cc) * 1)) := ((hd0.div_const cc).neg).mul hrat
    norm_num at h1
    refine h1.congr fun n => ?_
    have hs1 : 𝒞         ((n+1 : ℕ):ℝ) ≠ 0 := by positivity
    simp only [hd]
    push_cast at hs1 ⊢
    field_simp
    ring
  have hfin := ((he.mul hrat).add hrat2).mul_const (𝒞         6 / π)
  have hval : (cc / 2 * 1 + 0) * (𝒞         6 / π) = 1 := by
    unfold cc
    have : 𝒞         (2/3) * 𝒞         6 = 2 := by
      rw [← 𝒻             (by norm_num), show (2:ℝ)/3 * 6 = 2 ^ 2 by norm_num, 𝕏            (by norm_num)]
    have hp0 : π ≠ 0 := hp.ne'
    have h9 : π * 𝒞         (2/3) * 𝒞         6 = π * 2 := by rw [mul_assoc, this]
    rw [mul_one, add_zero, div_mul_div_comm, h9]
    field_simp
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < 𝒞         (n:ℝ) := 𝒱.2             hn0
  have hs1 : 0 < 𝒞         ((n+1 : ℕ):ℝ) := 𝒱.2             (by positivity)
  have hHR : 0 < HR n := by rw [HR_eq]; positivity
  have hF := FF_HR n hn
  have hF1 : FF (n+1) = FF n * (𝒜        (d n) * (𝒞         n / 𝒞         ((n+1 : ℕ):ℝ))) := by
    rw [FF_eq, FF_eq]
    have : 𝒜        (cc * 𝒞         ((n+1 : ℕ):ℝ)) = 𝒜        (cc * 𝒞         n) * 𝒜        (d n) := by
      rw [← 𝒳           ]; congr 1; simp only [hd]; ring
    rw [this]
    field_simp
  rw [hF1, hF, show 6 * (n:ℝ) = 6 * n by rfl, 𝒻             (by norm_num)]
  field_simp
  ring

lemma pp_pos (n : ℕ) : 0 < pp n := by
  unfold pp
  have : 0 < 𝓇            (Nat.Partition n) := 𝔈               
  exact_mod_cast this

lemma Tp_top : Tendsto Tp atTop atTop := by
  have : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) this
  have h0 : ∀ i, 1 ≤ pp i := fun i => by
    have : 0 < 𝓇            (Nat.Partition i) := 𝔈               
    unfold pp; exact_mod_cast this
  calc (n:ℝ) = ∑ i ∈ range n, (1:ℝ) := by simp
    _ ≤ Tp n := sum_le_sum fun i _ => h0 i

lemma Tp_FF : Tendsto (fun n => FF n / Tp n) atTop (𝓝 1) := by
  -- ΔFF - p = o(p)
  have h1 : Tendsto (fun n : ℕ => (FF (n+1) - FF n) / pp n) atTop (𝓝 1) := by
    have := FF_step.div hardy_ramanujan one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hHR : HR n ≠ 0 := by rw [HR_eq]; have hn0 : (0:ℝ) < n := by exact_mod_cast hn
                              positivity
    have := (pp_pos n).ne'
    simp only [Pi.div_apply]
    field_simp
  have h2 : (fun n : ℕ => (FF (n+1) - FF n) - pp n) =o[atTop] pp := by
    rw [Asymptotics.isLittleO_iff_tendsto (fun n h => absurd h (pp_pos n).ne')]
    have := h1.sub_const 1
    rw [sub_self] at this
    refine this.congr fun n => ?_
    rw [sub_div (FF (n+1) - FF n), div_self (pp_pos n).ne']
  have h3 := h2.sum_range (fun n => pp_nonneg n) Tp_top
  have e : ∀ n, ∑ i ∈ range n, ((FF (i+1) - FF i) - pp i) = FF n - FF 0 - Tp n := by
    intro n; rw [sum_sub_distrib, sum_range_sub]; rfl
  simp only [e] at h3
  have hT : ∀ᶠ n in atTop, Tp n ≠ 0 := (Tp_top.eventually_gt_atTop 0).mono fun n h => h.ne'
  have h4 := h3.tendsto_div_nhds_zero
  have h5 : Tendsto (fun n => FF 0 / Tp n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Tp_top
  have h6 := (h4.add h5).add_const 1
  rw [zero_add, zero_add] at h6
  refine h6.congr' ?_
  filter_upwards [hT] with n hn
  have hs : ∑ i ∈ range n, pp i = Tp n := rfl
  rw [hs]
  field_simp
  ring

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-!  adding a fixed multiset of parts -/

def addM (n r : ℕ) (R : Multiset ℕ) (hR : ∀ i ∈ R, 0 < i) (hr : R.sum = r) (hs : r ≤ n) (Q : Nat.Partition (n - r)) : Nat.Partition n where
  parts := R + Q.parts
  parts_pos := by
    intro i hi
    rcases 𝓀.1                hi with h | h
    · exact hR i h
    · exact Q.parts_pos h
  parts_sum := by rw [𝓎               , Q.parts_sum]; omega

lemma msum_le (R S : Multiset ℕ) (h : R ≤ S) : R.sum ≤ S.sum := by
  obtain ⟨T, rfl⟩ := 𝓪.1                          h
  rw [𝓎               ]; omega

/-- partitions of `n` containing `R` and satisfying `pr` correspond to partitions of the rest -/
lemma card_addM (n r : ℕ) (R : Multiset ℕ) (hR : ∀ i ∈ R, 0 < i) (hr : R.sum = r) (hs : r ≤ n) (pr : Nat.Partition n → Prop)
    [DecidablePred fun P : Nat.Partition n => R ≤ P.parts ∧ pr P] [DecidablePred fun Q : Nat.Partition (n - r) => pr (addM n r R hR hr hs Q)] :
    (univ.filter fun P : Nat.Partition n => R ≤ P.parts ∧ pr P).card = (univ.filter fun Q : Nat.Partition (n - r) => pr (addM n r R hR hr hs Q)).card := by
  symm
  refine card_bij (fun Q _ => addM n r R hR hr hs Q) ?_ ?_ ?_
  · intro Q hQ
    exact mem_filter.2 ⟨mem_univ _, 𝔣                     R Q.parts, (mem_filter.1 hQ).2⟩
  · intro Q _ Q' _ h
    have := congrArg 𝓒                   h
    exact 𝓅                 (add_left_cancel (this : R + Q.parts = R + Q'.parts))
  · intro P hP
    obtain ⟨h1, h2⟩ := (mem_filter.1 hP).2
    obtain ⟨T, hT⟩ := 𝓪.1                          h1
    have hsum : T.sum = n - r := by
      have := P.parts_sum
      rw [hT, 𝓎               ] at this; omega
    have he : addM n r R hR hr hs ⟨T, fun {i} hi => P.parts_pos (by rw [hT]; exact 𝓀.2                (Or.inr hi)), hsum⟩ = P := 𝓅                 hT.symm
    refine ⟨⟨T, fun {i} hi => P.parts_pos (by rw [hT]; exact 𝓀.2                (Or.inr hi)), hsum⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, he⟩
    rw [he]; exact h2

lemma part_le (n : ℕ) (P : Nat.Partition n) (j : ℕ) (h : j ∈ P.parts) : j ≤ n := by
  rw [← P.parts_sum]; exact 𝓳                      h

/-!  partitions without ones -/

open scoped Classical in
noncomputable def ff (n : ℕ) : ℕ := (univ.filter fun P : Nat.Partition n => 1 ∉ P.parts).card

open scoped Classical in
lemma ff_rec (n : ℕ) (hn : 1 ≤ n) : (ff n : ℝ) = pp n - pp (n - 1) := by
  have h1 := card_addM n 1 {1} (by simp) (by simp) hn (fun _ => True)
  have h2 : (univ.filter fun P : Nat.Partition n => ({1} : Multiset ℕ) ≤ P.parts ∧ True) = univ.filter fun P : Nat.Partition n => ¬ (1 ∉ P.parts) := by
    ext P; simp
  rw [h2] at h1
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Nat.Partition n))) (fun P => 1 ∉ P.parts)
  rw [h1] at h3
  unfold ff pp
  have h4 : (univ.filter fun Q : Nat.Partition (n - 1) => True).card = 𝓇            (Nat.Partition (n-1)) := by simp
  rw [h4, card_univ] at h3
  rw [← h3]; push_cast; ring

lemma pp_zero : pp 0 = 1 := by unfold pp; simp

open scoped Classical in
lemma ff_zero : ff 0 = 1 := by
  unfold ff
  rw [filter_true_of_mem]
  · simp
  · intro P _ h
    have := part_le 0 P 1 h
    omega

lemma exists_max (n : ℕ) (hn : 1 ≤ n) (P : Nat.Partition n) : ∃ M ∈ P.parts, ∀ x ∈ P.parts, x ≤ M := by
  have hne : P.parts.toFinset.Nonempty := by
    rw [𝔛                         ]
    intro h
    have := P.parts_sum
    rw [h, 𝔜                ] at this; omega
  refine ⟨P.parts.toFinset.max' hne, 𝓴.1                     (max'_mem _ hne), fun x hx => le_max' _ _ (𝓴.2                     hx)⟩

open scoped Classical in
lemma ff_mono1 (n : ℕ) (hn : 1 ≤ n) : ff n ≤ ff (n + 1) := by
  choose M hM1 hM2 using exists_max n hn
  set up : Nat.Partition n → Nat.Partition (n + 1) := fun P =>
    ⟨(M P + 1) ::ₘ P.parts.erase (M P), by
      intro i hi
      rcases 𝓋.1                 hi with h | h
      · omega
      · exact P.parts_pos (𝓊                         h), by
      have h := P.parts_sum
      rw [← 𝓙                   (hM1 P), 𝓠                ] at h
      rw [𝓠                ]; omega⟩ with hup
  have hpu : ∀ P, (up P).parts = (M P + 1) ::ₘ P.parts.erase (M P) := fun P => rfl
  unfold ff
  refine card_le_card_of_injOn up ?_ ?_
  · intro P hP
    have h1 := (mem_filter.1 (mem_coe.1 hP)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [hpu, 𝓋                ]
    rintro (h | h)
    · have := P.parts_pos (hM1 P); omega
    · exact h1 (𝓊                         h)
  · intro P _ Q _ h
    have hp := congrArg 𝓒                   h
    rw [hpu, hpu] at hp
    have hle : ∀ P Q : Nat.Partition n, (M P + 1) ::ₘ P.parts.erase (M P) = (M Q + 1) ::ₘ Q.parts.erase (M Q) → M P ≤ M Q := by
      intro P Q h
      have : M P + 1 ∈ (M Q + 1) ::ₘ Q.parts.erase (M Q) := by rw [← h]; exact 𝔡                      _ _
      rcases 𝓋.1                 this with h1 | h1
      · omega
      · have := hM2 Q _ (𝓊                         h1); omega
    have hMe : M P = M Q := le_antisymm (hle P Q hp) (hle Q P hp.symm)
    rw [hMe] at hp
    have h2 := (𝓰                       _).1 hp
    refine 𝓅                 ?_
    rw [← 𝓙                   (hM1 P), ← 𝓙                   (hM1 Q), hMe, h2]

/-- `F' = f` except `F'(0) = 0`; it is monotone -/
noncomputable def Fp (n : ℕ) : ℝ := if n = 0 then 0 else ff n

lemma Fp_mono : Monotone Fp := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold Fp
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg h, if_neg (𝔑                n)]
    exact_mod_cast ff_mono1 n (by omega)

lemma Fp_nonneg (n : ℕ) : 0 ≤ Fp n := by unfold Fp; split_ifs <;> positivity
lemma ff_le (n : ℕ) : (ff n : ℝ) ≤ Fp n + 1 := by
  unfold Fp
  by_cases h : n = 0
  · subst h; rw [ff_zero]; simp
  · rw [if_neg h]; linarith

lemma Fp_sum (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range n, Fp i ≤ pp n := by
  have h : ∀ m, ∑ i ∈ range (m+1), Fp i = pp m - 1 := by
    intro m
    induction m with
    | zero => simp [Fp, pp_zero]
    | succ m ih =>
      rw [sum_range_succ, ih]
      unfold Fp
      rw [if_neg (𝔑                m), ff_rec (m+1) (by omega), 𝔊                 ]; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [h]
  have := pp_mono (Nat.le_succ m)
  linarith

/-!  ties -/

open scoped Classical in
noncomputable def tj (j n : ℕ) : ℕ := (univ.filter fun P : Nat.Partition n => P.parts.count 1 = P.parts.count j).card

open scoped Classical in
lemma tj_le (j : ℕ) (hj : 2 ≤ j) : ∀ n, (tj j n : ℝ) ≤ ff n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- split by whether 1 occurs
    have hsplit : tj j n = (univ.filter fun P : Nat.Partition n => 1 ∉ P.parts ∧ j ∉ P.parts).card +
        (univ.filter fun P : Nat.Partition n => ({1, j} : Multiset ℕ) ≤ P.parts ∧ P.parts.count 1 = P.parts.count j).card := by
      unfold tj
      rw [← card_filter_add_card_filter_not (s := univ.filter fun P : Nat.Partition n => P.parts.count 1 = P.parts.count j) (fun P => 1 ∉ P.parts),
        filter_filter, filter_filter]
      congr 2
      · ext P
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          rw [← 𝓑                     ] at h2 ⊢
          omega
        · rintro ⟨h1, h2⟩
          rw [← 𝓑                     ] at h1 h2
          refine ⟨by omega, 𝓑.1                      h1⟩
      · ext P
        simp only [mem_filter, mem_univ, true_and, not_not]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1⟩
          have c1 : 1 ≤ P.parts.count 1 := 𝓧.2                             h2
          rw [𝓵                    ]
          intro a
          rw [𝓏                      , 𝔦                  , 𝓍                       ]
          by_cases ha1 : a = 1
          · subst ha1
            rw [if_neg (by omega)]; simp; exact c1
          · rw [if_neg ha1 (t := 1)]
            by_cases haj : a = j
            · subst haj; simp; omega
            · rw [if_neg haj]; simp
        · rintro ⟨h1, h2⟩
          exact ⟨h2, 𝔞                     h1 (by simp)⟩
    -- first piece
    have hg : ((univ.filter fun P : Nat.Partition n => 1 ∉ P.parts ∧ j ∉ P.parts).card : ℝ) = ff n - (if j ≤ n then (ff (n - j) : ℝ) else 0) := by
      have h3 := card_filter_add_card_filter_not (s := univ.filter fun P : Nat.Partition n => 1 ∉ P.parts) (fun P => j ∉ P.parts)
      rw [filter_filter, filter_filter] at h3
      have h4 : ((univ.filter fun P : Nat.Partition n => 1 ∉ P.parts ∧ ¬ (j ∉ P.parts)).card : ℝ) = if j ≤ n then (ff (n - j) : ℝ) else 0 := by
        split_ifs with hjn
        · have h5 := card_addM n j {j} (by simp; omega) (by simp) hjn (fun P => 1 ∉ P.parts)
          have h6 : (univ.filter fun P : Nat.Partition n => 1 ∉ P.parts ∧ ¬ (j ∉ P.parts)) = univ.filter fun P : Nat.Partition n => ({j} : Multiset ℕ) ≤ P.parts ∧ 1 ∉ P.parts := by
            ext P; simp [and_comm]
          rw [h6, h5]
          unfold ff
          congr 2
          ext Q
          simp only [mem_filter, mem_univ, true_and]
          show 1 ∉ ({j} : Multiset ℕ) + Q.parts ↔ _
          rw [𝓀               , 𝔟                     ]
          constructor
          · intro h h1; exact h (Or.inr h1)
          · rintro h (h1 | h1)
            · omega
            · exact h h1
        · rw [filter_false_of_mem]
          · simp
          · rintro P _ ⟨_, h⟩
            rw [not_not] at h
            exact hjn (part_le n P j h)
      have h7 : ((univ.filter fun P : Nat.Partition n => 1 ∉ P.parts ∧ j ∉ P.parts).card : ℝ) + ((univ.filter fun P : Nat.Partition n => 1 ∉ P.parts ∧ ¬ (j ∉ P.parts)).card : ℝ) = ff n := by
        unfold ff; exact_mod_cast h3
      rw [h4] at h7
      linarith
    -- second piece
    have hb : ((univ.filter fun P : Nat.Partition n => ({1, j} : Multiset ℕ) ≤ P.parts ∧ P.parts.count 1 = P.parts.count j).card) = if 1 + j ≤ n then tj j (n - (1 + j)) else 0 := by
      have hsum : ({1, j} : Multiset ℕ).sum = 1 + j := by simp
      split_ifs with h
      · have h5 := card_addM n (1 + j) {1, j} (by simp; omega) hsum h (fun P => P.parts.count 1 = P.parts.count j)
        rw [h5]
        unfold tj
        congr 1
        ext Q
        simp only [mem_filter, mem_univ, true_and]
        show (({1, j} : Multiset ℕ) + Q.parts).count 1 = (({1, j} : Multiset ℕ) + Q.parts).count j ↔ _
        rw [𝒾                 , 𝒾                 ]
        have c1 : ({1, j} : Multiset ℕ).count 1 = 1 := by
          rw [𝓏                      , 𝔤                       , 𝓍                       , if_neg (by omega)]
        have c2 : ({1, j} : Multiset ℕ).count j = 1 := by
          rw [𝓏                      , 𝔥                         (by omega), 𝓍                       , if_pos rfl]
        rw [c1, c2]; omega
      · rw [filter_false_of_mem]
        · simp
        · rintro P _ ⟨h1, _⟩
          have : ({1, j} : Multiset ℕ).sum ≤ P.parts.sum := msum_le _ _ h1
          rw [hsum, P.parts_sum] at this
          exact h this
    rw [hsplit, hb]
    push_cast
    rw [hg]
    by_cases h1 : 1 + j ≤ n
    · rw [if_pos h1, if_pos (by omega)]
      by_cases h0 : n - (1 + j) = 0
      · rw [h0]
        have : (tj j 0 : ℝ) ≤ 1 := by
          have : tj j 0 ≤ 𝓇            (Nat.Partition 0) := by unfold tj; exact card_filter_le _ _
          have h2 : 𝓇            (Nat.Partition 0) = 1 := by simp
          rw [h2] at this; exact_mod_cast this
        have : (0:ℝ) ≤ ff (n - j) := by positivity
        linarith
      · have hi := ih (n - (1 + j)) (by omega)
        have hm := ff_mono1 (n - (1 + j)) (by omega)
        rw [show n - (1 + j) + 1 = n - j by omega] at hm
        have : (ff (n - (1 + j)) : ℝ) ≤ ff (n - j) := by exact_mod_cast hm
        linarith
    · rw [if_neg h1]
      have : (0:ℝ) ≤ if j ≤ n then (ff (n - j) : ℝ) else 0 := by split_ifs <;> positivity
      push_cast
      linarith

/-!  lower sets -/

lemma rep_pos (b j : ℕ) (hj : 2 ≤ j) : ∀ i ∈ 𝒥                  b 1 + 𝒥                  b j, 0 < i := by
  intro i hi
  rcases 𝓀.1                hi with h | h
  · rw [𝓃                            h]; norm_num
  · rw [𝓃                            h]; omega


lemma rep_sum (b j : ℕ) : (𝒥                  b 1 + 𝒥                  b j).sum = b * (1 + j) := by
  rw [𝓎               , 𝓲                     , 𝓲                     ]; simp; ring

lemma rep_le (b j : ℕ) (hj : 2 ≤ j) (s : Multiset ℕ) : 𝒥                  b 1 + 𝒥                  b j ≤ s ↔ b ≤ s.count 1 ∧ b ≤ s.count j := by
  rw [𝓵                    ]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h j
    rw [𝒾                 , 𝒶                       , 𝒶                       ] at h1 h2
    rw [if_pos rfl, if_neg (by omega)] at h1
    rw [if_neg (by omega), if_pos rfl] at h2
    omega
  · rintro ⟨h1, h2⟩ a
    rw [𝒾                 , 𝒶                       , 𝒶                       ]
    by_cases ha : 1 = a
    · subst ha; rw [if_pos rfl, if_neg (by omega)]; omega
    · rw [if_neg ha]
      by_cases haj : j = a
      · subst haj; rw [if_pos rfl]; omega
      · rw [if_neg haj]; omega

open scoped Classical in
lemma card_ge1 (n b : ℕ) (h : b ≤ n) : ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1).card : ℝ) = pp (n - b) := by
  have h1 := card_addM n b (𝒥                  b 1) (fun i hi => by rw [𝓃                            hi]; norm_num) (by simp) h (fun _ => True)
  have h2 : (univ.filter fun P : Nat.Partition n => 𝒥                  b 1 ≤ P.parts ∧ True) = univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 := by
    ext P; simp [𝔢                                 ]
  rw [h2] at h1
  rw [h1]
  unfold pp
  simp

open scoped Classical in
lemma card_both (n b j : ℕ) (hj : 2 ≤ j) : ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ b ≤ P.parts.count j).card : ℝ) =
    if b * (1 + j) ≤ n then pp (n - b * (1 + j)) else 0 := by
  have h2 : (univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ b ≤ P.parts.count j) = univ.filter fun P : Nat.Partition n => 𝒥                  b 1 + 𝒥                  b j ≤ P.parts ∧ True := by
    ext P; simp [rep_le b j hj]
  rw [h2]
  split_ifs with h
  · rw [card_addM n (b * (1 + j)) (𝒥                  b 1 + 𝒥                  b j) (rep_pos b j hj) (rep_sum b j) h (fun _ => True)]
    unfold pp
    simp
  · rw [filter_false_of_mem]
    · simp
    · rintro P _ ⟨h1, _⟩
      have : (𝒥                  b 1 + 𝒥                  b j).sum ≤ P.parts.sum := msum_le _ _ h1
      rw [rep_sum, P.parts_sum] at this
      exact h this

open scoped Classical in
lemma card_tie (n b j : ℕ) (hj : 2 ≤ j) : ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ P.parts.count 1 = P.parts.count j).card : ℝ) ≤
    if b * (1 + j) ≤ n then Fp (n - b * (1 + j)) + 2 else 0 := by
  have h2 : (univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ P.parts.count 1 = P.parts.count j) =
      univ.filter fun P : Nat.Partition n => 𝒥                  b 1 + 𝒥                  b j ≤ P.parts ∧ P.parts.count 1 = P.parts.count j := by
    ext P
    simp only [mem_filter, mem_univ, true_and, rep_le b j hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ h1⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [h2]
  split_ifs with h
  · rw [card_addM n (b * (1 + j)) (𝒥                  b 1 + 𝒥                  b j) (rep_pos b j hj) (rep_sum b j) h (fun P => P.parts.count 1 = P.parts.count j)]
    have e : (univ.filter fun Q : Nat.Partition (n - b * (1 + j)) =>
        (addM n (b * (1 + j)) (𝒥                  b 1 + 𝒥                  b j) (rep_pos b j hj) (rep_sum b j) h Q).parts.count 1 = (addM n (b * (1 + j)) (𝒥                  b 1 + 𝒥                  b j) (rep_pos b j hj) (rep_sum b j) h Q).parts.count j).card = tj j (n - b * (1 + j)) := by
      unfold tj
      congr 1
      ext Q
      simp only [mem_filter, mem_univ, true_and]
      show ((𝒥                  b 1 + 𝒥                  b j) + Q.parts).count 1 = ((𝒥                  b 1 + 𝒥                  b j) + Q.parts).count j ↔ _
      simp only [𝒾                 , 𝒶                       ]
      simp only [if_true, if_neg (show ¬ j = 1 by omega), if_neg (show ¬ 1 = j by omega)]
      omega
    rw [e]
    have := tj_le j hj (n - b * (1 + j))
    have := ff_le (n - b * (1 + j))
    linarith
  · rw [filter_false_of_mem]
    · simp
    · rintro P _ ⟨h1, _⟩
      have : (𝒥                  b 1 + 𝒥                  b j).sum ≤ P.parts.sum := msum_le _ _ h1
      rw [rep_sum, P.parts_sum] at this
      exact h this

/-- disjoint blocks -/
lemma blocks (F : ℕ → ℝ) (hF : Monotone F) (hF0 : ∀ i, 0 ≤ F i) (n b : ℕ) (hb : 1 ≤ b) :
    (b:ℝ) * ∑ j ∈ Icc 2 n, (if b * (1 + j) ≤ n then F (n - b * (1 + j)) else 0) ≤ ∑ i ∈ range (n - 2 * b), F i := by
  rw [← sum_filter, mul_sum]
  set S := (Icc 2 n).filter (fun j => b * (1 + j) ≤ n) with hS
  have hterm : ∀ j ∈ S, (b:ℝ) * F (n - b * (1 + j)) ≤ ∑ i ∈ Ico (n - b * (1 + j)) (n - b * j), F i := by
    intro j hj
    have hjn := (mem_filter.1 hj).2
    have hc : (Ico (n - b * (1 + j)) (n - b * j)).card = b := by
      rw [Nat.card_Ico]
      have : b * (1 + j) = b + b * j := by ring
      omega
    have : ∑ i ∈ Ico (n - b * (1 + j)) (n - b * j), F (n - b * (1 + j)) ≤ ∑ i ∈ Ico (n - b * (1 + j)) (n - b * j), F i :=
      sum_le_sum fun i hi => hF (mem_Ico.1 hi).1
    rwa [sum_const, hc, nsmul_eq_mul] at this
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hF0 i
    intro i hi
    obtain ⟨j, hj, hi⟩ := mem_biUnion.1 hi
    have h1 := (mem_Ico.1 hi).2
    have h2 := (mem_Icc.1 (mem_filter.1 hj).1).1
    have : b * 2 ≤ b * j := 𝓥                   b h2
    exact mem_range.2 (by omega)
  · intro x hx y hy hxy
    rw [𝔧             , Finset.disjoint_left]
    intro i h1 h2
    have hx1 := mem_Ico.1 h1
    have hy1 := mem_Ico.1 h2
    have hxn := (mem_filter.1 (mem_coe.1 hx)).2
    have hyn := (mem_filter.1 (mem_coe.1 hy)).2
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · have : b * (1 + x) ≤ b * y := 𝓥                   b (by omega)
      omega
    · have : b * (1 + y) ≤ b * x := 𝓥                   b (by omega)
      omega

open OMA.S_oeis_a364193

open scoped Classical in
lemma one_lower (n b : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n) : pp (n - b) - Tp (n - 2 * b) / b ≤ oneMode n := by
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hsub : (univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1) ⊆
      (univ.filter fun p : Nat.Partition n => 1 ∈ p.parts ∧ ∀ j ∈ p.parts, p.parts.count j ≤ p.parts.count 1) ∪
      (Icc 2 n).biUnion fun j => univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ b ≤ P.parts.count j := by
    intro P hP
    have h1 := (mem_filter.1 hP).2
    by_cases h : ∃ j ∈ Icc 2 n, b ≤ P.parts.count j
    · obtain ⟨j, hj, hj2⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨mem_univ _, h1, hj2⟩⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, 𝓧.1                             (by omega), fun j hj => ?_⟩)
      have hpos := P.parts_pos hj
      have hle := part_le n P j hj
      by_cases hj1 : j = 1
      · rw [hj1]
      · by_contra hc
        exact h ⟨j, mem_Icc.2 ⟨by omega, hle⟩, by omega⟩
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hc' : ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1).card : ℝ) ≤ oneMode n +
      ∑ j ∈ Icc 2 n, ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ b ≤ P.parts.count j).card : ℝ) := by
    unfold oneMode
    exact_mod_cast hc
  rw [card_ge1 n b hbn, sum_congr rfl fun j hj => card_both n b j (mem_Icc.1 hj).1] at hc'
  have hbl := blocks pp pp_mono pp_nonneg n b hb
  have : ∑ j ∈ Icc 2 n, (if b * (1 + j) ≤ n then pp (n - b * (1 + j)) else 0) ≤ Tp (n - 2 * b) / b := by
    rw [le_div_iff₀ hb0, mul_comm]; exact hbl
  linarith

open scoped Classical in
lemma diff_bound (n b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n) :
    |(leastUnique n : ℝ) - oneMode n| ≤ (pp n - pp (n - b)) + pp n / b + 2 * n + (pp n - pp (n - 1)) := by
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  set Lq := univ.filter (fun p : Nat.Partition n => ∃ m ∈ p.parts, (∀ j ∈ p.parts, m ≤ j) ∧ ∀ j ∈ p.parts, j ≠ m → p.parts.count j < p.parts.count m) with hL
  set Oq := univ.filter (fun p : Nat.Partition n => 1 ∈ p.parts ∧ ∀ j ∈ p.parts, p.parts.count j ≤ p.parts.count 1) with hO
  have hLc : leastUnique n = Lq.card := rfl
  have hOc : oneMode n = Oq.card := rfl
  -- least ⊆ one ∪ no ones
  have h1 : Lq ⊆ Oq ∪ univ.filter fun P : Nat.Partition n => 1 ∉ P.parts := by
    intro P hP
    obtain ⟨m, hm, hmin, hmax⟩ := (mem_filter.1 hP).2
    by_cases h : 1 ∈ P.parts
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, fun j hj => ?_⟩)
      have hm1 : m = 1 := le_antisymm (hmin 1 h) (P.parts_pos hm)
      by_cases hjm : j = m
      · rw [hjm, hm1]
      · rw [← hm1]; exact (hmax j hj hjm).le
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have h1c := (card_le_card h1).trans (card_union_le _ _)
  have h1r : (leastUnique n : ℝ) ≤ oneMode n + (pp n - pp (n - 1)) := by
    rw [← ff_rec n hn, hLc, hOc]; unfold ff; exact_mod_cast h1c
  -- one ⊆ least ∪ few ones ∪ ties
  have h2 : Oq ⊆ (Lq ∪ univ.filter fun P : Nat.Partition n => ¬ (b ≤ P.parts.count 1)) ∪
      (Icc 2 n).biUnion fun j => univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ P.parts.count 1 = P.parts.count j := by
    intro P hP
    obtain ⟨hmem, hmax⟩ := (mem_filter.1 hP).2
    by_cases hb1 : b ≤ P.parts.count 1
    · by_cases h : ∃ j ∈ Icc 2 n, P.parts.count 1 = P.parts.count j
      · obtain ⟨j, hj, hj2⟩ := h
        exact mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨mem_univ _, hb1, hj2⟩⟩)
      · refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, 1, hmem, fun j hj => P.parts_pos hj, fun j hj hne => ?_⟩))
        have hpos := P.parts_pos hj
        have hle := part_le n P j hj
        refine lt_of_le_of_ne (hmax j hj) fun he => h ⟨j, mem_Icc.2 ⟨by omega, hle⟩, he.symm⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hb1⟩))
  have h2c := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  have hfew : ((univ.filter fun P : Nat.Partition n => ¬ (b ≤ P.parts.count 1)).card : ℝ) = pp n - pp (n - b) := by
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Nat.Partition n))) (fun P => b ≤ P.parts.count 1)
    rw [card_univ] at h3
    have h4 : ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1).card : ℝ) + ((univ.filter fun P : Nat.Partition n => ¬ (b ≤ P.parts.count 1)).card : ℝ) = pp n := by
      unfold pp; exact_mod_cast h3
    rw [card_ge1 n b hbn] at h4
    linarith
  have hties : ∑ j ∈ Icc 2 n, ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ P.parts.count 1 = P.parts.count j).card : ℝ) ≤ pp n / b + 2 * n := by
    have hle : ∀ j ∈ Icc 2 n, ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ P.parts.count 1 = P.parts.count j).card : ℝ) ≤
        (if b * (1 + j) ≤ n then Fp (n - b * (1 + j)) else 0) + 2 := by
      intro j hj
      refine (card_tie n b j (mem_Icc.1 hj).1).trans ?_
      split_ifs <;> linarith
    refine (sum_le_sum hle).trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hbl := blocks Fp Fp_mono Fp_nonneg n b hb
    have hs : ∑ i ∈ range (n - 2 * b), Fp i ≤ pp n :=
      (sum_le_sum_of_subset_of_nonneg (range_mono (𝔉          _ _)) fun i _ _ => Fp_nonneg i).trans (Fp_sum n hn)
    have : ∑ j ∈ Icc 2 n, (if b * (1 + j) ≤ n then Fp (n - b * (1 + j)) else 0) ≤ pp n / b := by
      rw [le_div_iff₀ hb0, mul_comm]; linarith
    have h5 : ((n + 1 - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n + 1 - 2 ≤ n)
    linarith
  have h2r : (oneMode n : ℝ) ≤ leastUnique n + (pp n - pp (n - b)) + (pp n / b + 2 * n) := by
    have : (oneMode n : ℝ) ≤ (leastUnique n + ((univ.filter fun P : Nat.Partition n => ¬ (b ≤ P.parts.count 1)).card : ℝ)) +
        ∑ j ∈ Icc 2 n, ((univ.filter fun P : Nat.Partition n => b ≤ P.parts.count 1 ∧ P.parts.count 1 = P.parts.count j).card : ℝ) := by
      rw [hLc, hOc]; exact_mod_cast h2c
    rw [hfew] at this
    linarith
  have hm1 : pp (n - b) ≤ pp n := pp_mono (𝔉          _ _)
  have hm2 : pp (n - 1) ≤ pp n := pp_mono (𝔉          _ _)
  have hp0 := pp_nonneg n
  have : 0 ≤ pp n / b := by positivity
  have : (0:ℝ) ≤ n := by positivity
  rw [abs_le]
  constructor <;> linarith

/-!  shifts by a multiple of `√n` -/

lemma shift_lim (k : ℕ → ℕ) (B : ℝ) (hk : Tendsto (fun n : ℕ => (k n : ℝ) / 𝒞         n) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => pp (n - k n) / pp n) atTop (𝓝 (𝒜        (-(cc * B / 2)))) ∧
    Tendsto (fun n : ℕ => HR (n - k n) / HR n) atTop (𝓝 (𝒜        (-(cc * B / 2)))) ∧
    Tendsto (fun n : ℕ => ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 1) ∧ Tendsto (fun n : ℕ => n - k n) atTop atTop := by
  have hc := cc_pos
  have hkn : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 0) := by
    have := hk.mul inv_sqrt
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hq : 𝒞         (n:ℝ) * 𝒞         n = n := 𝒵                  hn0.le
    rw [div_mul_div_comm, mul_one, hq]
  have hle : ∀ᶠ n : ℕ in atTop, k n ≤ n := by
    filter_upwards [hkn.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n h hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_lt_one hn0] at h
    exact_mod_cast h.le
  have hr : Tendsto (fun n : ℕ => ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have := hkn.const_sub 1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hle, eventually_gt_atTop 0] with n h hn
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    rw [𝓨            h, sub_div, div_self hn0]
  have htop : Tendsto (fun n : ℕ => n - k n) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    have := hr.pos_mul_atTop one_pos (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    field_simp
  have hsr : Tendsto (fun n : ℕ => 𝒞         (((n - k n : ℕ) : ℝ) / n)) atTop (𝓝 1) := by
    have := (𝒷.tendsto                    1).comp hr
    rw [𝓐            ] at this
    exact this
  -- exponent
  have hex : Tendsto (fun n : ℕ => cc * (𝒞         ((n - k n : ℕ) : ℝ) - 𝒞         n)) atTop (𝓝 (-(cc * B / 2))) := by
    have h1 : Tendsto (fun n : ℕ => -(cc * ((k n : ℝ) / 𝒞         n) / (𝒞         (((n - k n : ℕ) : ℝ) / n) + 1))) atTop (𝓝 (-(cc * B / (1 + 1)))) :=
      ((hk.const_mul cc).div (hsr.add_const 1) (by norm_num)).neg
    rw [show (1:ℝ) + 1 = 2 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [hle, eventually_gt_atTop 0] with n h hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < 𝒞         (n:ℝ) := 𝒱.2             hn0
    have q1 : 𝒞         (n:ℝ) * 𝒞         n = n := 𝒵                  hn0.le
    have q2 : 𝒞         ((n - k n : ℕ):ℝ) * 𝒞         ((n - k n : ℕ):ℝ) = ((n - k n : ℕ):ℝ) := 𝒵                  (by positivity)
    have hs2 : 0 ≤ 𝒞         ((n - k n : ℕ):ℝ) := 𝔏                _
    rw [𝓶             (by positivity)]
    have hcast : ((n - k n : ℕ):ℝ) = n - k n := 𝓨            h
    have hd : (𝒞         ((n - k n : ℕ) : ℝ) - 𝒞         n) * (𝒞         ((n - k n : ℕ) : ℝ) + 𝒞         n) = -(k n : ℝ) := by
      nlinarith
    have hne : 𝒞         ((n - k n : ℕ) : ℝ) + 𝒞         n ≠ 0 := by positivity
    have e1 : cc * ((k n : ℝ) / 𝒞         n) / (𝒞         ((n - k n : ℕ) : ℝ) / 𝒞         n + 1) = cc * (k n : ℝ) / (𝒞         ((n - k n : ℕ) : ℝ) + 𝒞         n) := by
      field_simp
    rw [e1, eq_comm, ← neg_div, eq_div_iff hne, mul_assoc, hd]; ring
  have hHR : Tendsto (fun n : ℕ => HR (n - k n) / HR n) atTop (𝓝 (𝒜        (-(cc * B / 2)))) := by
    have h2 := (hex.rexp).mul (hr.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [hle, eventually_gt_atTop 0, htop.eventually_gt_atTop 0] with n h hn hnk
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have hnk0 : ((n - k n : ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k n ≠ 0)
    rw [HR_eq, HR_eq, mul_sub, 𝕛           ]
    have := 𝒩            (cc * 𝒞         n)
    have h3 : 𝒞         3 ≠ 0 := by positivity
    field_simp
  refine ⟨?_, hHR, hr, htop⟩
  have h1 := hardy_ramanujan.comp htop
  have h2 := (h1.mul hHR).div hardy_ramanujan one_ne_zero
  rw [one_mul, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, htop.eventually_gt_atTop 0] with n hn hnk
  have a1 : HR n ≠ 0 := by rw [HR_eq]; have hn0 : (0:ℝ) < n := by exact_mod_cast hn
                           positivity
  have a2 : HR (n - k n) ≠ 0 := by rw [HR_eq]; have hn0 : (0:ℝ) < ((n - k n : ℕ):ℝ) := by exact_mod_cast hnk
                                   positivity
  have a3 := (pp_pos n).ne'
  simp only [𝒸            , Pi.div_apply]
  field_simp

lemma ceil_lim (B : ℝ) (hB : 0 < B) : Tendsto (fun n : ℕ => ((⌈B * 𝒞         n⌉₊ : ℕ) : ℝ) / 𝒞         n) atTop (𝓝 B) := by
  have h1 : Tendsto (fun n : ℕ => B + 1 / 𝒞         n) atTop (𝓝 (B + 0)) := inv_sqrt.const_add B
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < 𝒞         (n:ℝ) := 𝒱.2             (by exact_mod_cast hn)
    rw [le_div_iff₀ hs]; exact 𝔂           _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < 𝒞         (n:ℝ) := 𝒱.2             (by exact_mod_cast hn)
    rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    exact (𝓦                   (by positivity)).le

lemma n_pp : Tendsto (fun n : ℕ => (n:ℝ) / pp n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) / HR n) atTop (𝓝 0) := by
    have hc := cc_pos
    have h := (𝓖                                            4).comp ((𝓺.comp                       tendsto_natCast_atTop_atTop (α := ℕ)).const_mul_atTop hc)
    have h2 := h.const_mul (4 * 𝒞         3 / cc ^ 4)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [𝒸            ]
    rw [HR_eq, 𝓉           ]
    have hq : 𝒞         (n:ℝ) ^ 2 = n := 𝒿            (by positivity)
    have hq4 : (cc * 𝒞         (n:ℝ)) ^ 4 = cc ^ 4 * (n:ℝ) ^ 2 := by rw [mul_pow, show 𝒞         (n:ℝ) ^ 4 = (𝒞         (n:ℝ) ^ 2) ^ 2 by ring, hq]
    rw [hq4]
    have hE := 𝒩            (cc * 𝒞         n)
    rw [div_div_eq_mul_div]
    field_simp
  have h2 := h1.div hardy_ramanujan one_ne_zero
  rw [zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hHR : HR n ≠ 0 := by rw [HR_eq]; have hn0 : (0:ℝ) < n := by exact_mod_cast hn
                            positivity
  have := (pp_pos n).ne'
  simp only [Pi.div_apply]
  field_simp

/-- positive proportion -/
lemma one_prop : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ * pp n ≤ oneMode n := by
  have hp := 𝒴          
  have hc := cc_pos
  set b : ℕ → ℕ := fun n => ⌈1 * 𝒞         n⌉₊ with hb
  have hb1 := ceil_lim 1 one_pos
  have hb2 : Tendsto (fun n : ℕ => ((2 * b n : ℕ) : ℝ) / 𝒞         n) atTop (𝓝 (2 * 1)) := by
    refine (hb1.const_mul 2).congr fun n => ?_
    push_cast; ring
  obtain ⟨s1, _, _, htop1⟩ := shift_lim b 1 hb1
  obtain ⟨_, s2, s3, s4⟩ := shift_lim (fun n => 2 * b n) (2 * 1) hb2
  -- T(n-2b)/(b p n) → e^{-cc} √6/π
  have hT : Tendsto (fun n => Tp n / FF n) atTop (𝓝 1) := by
    have := Tp_FF.inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.congr fun n => inv_div _ _
  have hT2 : Tendsto (fun n : ℕ => Tp (n - 2 * b n) / b n / pp n) atTop (𝓝 (𝒜        (-(cc * (2 * 1) / 2)) * (𝒞         6 / π))) := by
    have hsr : Tendsto (fun n : ℕ => 𝒞         (((n - 2 * b n : ℕ) : ℝ) / n)) atTop (𝓝 1) := by
      have := (𝒷.tendsto                    1).comp s3
      rw [𝓐            ] at this
      exact this
    have h := ((((hT.comp s4).mul s2).mul (hsr.mul (hb1.inv₀ one_ne_zero))).div hardy_ramanujan one_ne_zero).mul_const (𝒞         6 / π)
    norm_num at h
    norm_num
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, s4.eventually_gt_atTop 0] with n hn hnk
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < 𝒞         (n:ℝ) := 𝒱.2             hn0
    have hbp : (0:ℝ) < b n := by
      have : 0 < b n := 𝓘.2            (by positivity)
      exact_mod_cast this
    have hnk' : 0 < n - 2 * b n := hnk
    have hF := FF_HR (n - 2 * b n) hnk'
    have hnk0 : (0:ℝ) < ((n - 2 * b n : ℕ):ℝ) := by exact_mod_cast hnk'
    have hHR : 0 < HR n := by rw [HR_eq]; positivity
    have hHR2 : 0 < HR (n - 2 * b n) := by rw [HR_eq]; positivity
    have hpp := pp_pos n
    have hs6 : 0 < 𝒞         6 := by positivity
    have hs7 : 0 < 𝒞         ((n - 2 * b n : ℕ):ℝ) := 𝒱.2             hnk0
    try simp only [𝒸            , Pi.div_apply]
    rw [hF, 𝒻             (by norm_num)]
    have hbd : ((⌈𝒞         (n:ℝ)⌉₊ : ℕ):ℝ) = b n := by simp only [hb, one_mul]
    try simp only [hbd]
    have hbn : (b n : ℝ) ≠ 0 := hbp.ne'
    have hpn : π ≠ 0 := hp.ne'
    field_simp
  set L1 := 𝒜        (-(cc * 1 / 2)) with hL1
  set L2 := 𝒜        (-(cc * (2 * 1) / 2)) * (𝒞         6 / π) with hL2
  have hpos : 0 < L1 - L2 := by
    have e : 𝒜        (-(cc * (2 * 1) / 2)) = L1 * L1 := by rw [hL1, ← 𝒳           ]; congr 1; ring
    have h1 : 0 < L1 := 𝒩            _
    have h2 : L1 < 1 := by rw [hL1, 𝓜                  ]; linarith
    have h3 : 𝒞         6 / π < 1 := by
      rw [div_lt_one hp, 𝕐             hp]; nlinarith [𝓓               ]
    have h4 : 0 < 𝒞         6 / π := by positivity
    rw [hL2, e]
    have : L1 * L1 * (𝒞         6 / π) < L1 * 1 * 1 := by
      have a1 : L1 * L1 < L1 * 1 := mul_lt_mul_of_pos_left h2 h1
      calc L1 * L1 * (𝒞         6 / π) < L1 * 1 * (𝒞         6 / π) := mul_lt_mul_of_pos_right a1 h4
        _ < L1 * 1 * 1 := mul_lt_mul_of_pos_left h3 (by linarith)
    linarith
  refine ⟨(L1 - L2) / 2, by linarith, ?_⟩
  have hdiff := s1.sub hT2
  filter_upwards [hdiff.eventually (lt_mem_nhds (show (L1 - L2) / 2 < L1 - L2 by linarith)), eventually_gt_atTop 0, htop1.eventually_gt_atTop 0] with n h hn hnk
  have hpp := pp_pos n
  have hbp : 1 ≤ b n := 𝓘.2            (by have : (0:ℝ) < n := by exact_mod_cast hn
                                           positivity)
  have hbn : b n ≤ n := by have : 0 < n - b n := hnk
                           omega
  have hl := one_lower n (b n) hbp hbn
  rw [← sub_div, lt_div_iff₀ hpp] at h
  linarith

lemma diff_small : Tendsto (fun n : ℕ => ((leastUnique n : ℝ) - oneMode n) / pp n) atTop (𝓝 0) := by
  have hc := cc_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose B with 1 - exp(-cc B/2) < ε/2
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ 1 - 𝒜        (-(cc * B / 2)) < ε / 2 := by
    refine ⟨min (ε / (2 * cc)) 1, by positivity, ?_⟩
    have h1 := 𝒲                   (-(cc * min (ε / (2 * cc)) 1 / 2))
    have h2 : cc * min (ε / (2 * cc)) 1 ≤ ε / 2 := by
      calc cc * min (ε / (2 * cc)) 1 ≤ cc * (ε / (2 * cc)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
        _ = ε / 2 := by field_simp
    linarith
  set b : ℕ → ℕ := fun n => ⌈B * 𝒞         n⌉₊ with hb
  obtain ⟨s1, _, _, htop1⟩ := shift_lim b B (ceil_lim B hB0)
  have hone : Tendsto (fun n : ℕ => ((1 : ℕ) : ℝ) / 𝒞         n) atTop (𝓝 0) := by simpa using inv_sqrt
  obtain ⟨s2, _, _, _⟩ := shift_lim (fun _ => 1) 0 hone
  have hbinv : Tendsto (fun n : ℕ => 1 / (b n : ℝ)) atTop (𝓝 0) := by
    have h1 := inv_sqrt.mul ((ceil_lim B hB0).inv₀ hB0.ne')
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < 𝒞         (n:ℝ) := 𝒱.2             (by exact_mod_cast hn)
    have hbp : (0:ℝ) < ((⌈B * 𝒞         n⌉₊ : ℕ):ℝ) := by
      have : 0 < ⌈B * 𝒞         (n:ℝ)⌉₊ := 𝓘.2            (by positivity)
      exact_mod_cast this
    simp only [hb]
    field_simp
  have hlim : Tendsto (fun n : ℕ => (1 - pp (n - b n) / pp n) + 1 / (b n : ℝ) + 2 * ((n:ℝ) / pp n) + (1 - pp (n - 1) / pp n)) atTop
      (𝓝 ((1 - 𝒜        (-(cc * B / 2))) + 0 + 2 * 0 + (1 - 𝒜        (-(cc * 0 / 2))))) :=
    (((s1.const_sub 1).add hbinv).add (n_pp.const_mul 2)).add (s2.const_sub 1)
  have hval : (1 - 𝒜        (-(cc * B / 2))) + 0 + 2 * 0 + (1 - 𝒜        (-(cc * 0 / 2))) < ε := by
    rw [show -(cc * 0 / 2) = 0 by ring, 𝒽            ]; linarith
  obtain ⟨N, hN⟩ := (((hlim.eventually (gt_mem_nhds hval)).and (eventually_gt_atTop 0)).and (htop1.eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨h1, hn0⟩, hnk⟩ := hN n hn
  have hpp := pp_pos n
  have hbp : 1 ≤ b n := 𝓘.2            (by have : (0:ℝ) < n := by exact_mod_cast hn0
                                           positivity)
  have hbn : b n ≤ n := by have : 0 < n - b n := hnk
                           omega
  have hd := diff_bound n (b n) hn0 hbp hbn
  rw [dist_zero_right, 𝒪               , abs_div, abs_of_pos hpp]
  refine lt_of_le_of_lt ?_ h1
  rw [div_le_iff₀ hpp]
  refine hd.trans (le_of_eq ?_)
  have hb0 : (b n : ℝ) ≠ 0 := by exact_mod_cast (by omega : b n ≠ 0)
  field_simp

end QDist

open QDist Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a364193.main := by
  obtain ⟨δ, hδ, hone⟩ := one_prop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_norm_zero.comp diff_small).const_mul (1 / δ)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hone] with n hn
  have hpp := pp_pos n
  have hO : (0:ℝ) < OMA.S_oeis_a364193.oneMode n := lt_of_lt_of_le (by positivity) hn
  simp only [𝒸            , 𝒪               ]
  rw [div_sub_one hO.ne', abs_div, abs_div, abs_of_pos hO, abs_of_pos hpp, div_le_iff₀ hO]
  have hA := abs_nonneg ((OMA.S_oeis_a364193.leastUnique n : ℝ) - OMA.S_oeis_a364193.oneMode n)
  calc |(OMA.S_oeis_a364193.leastUnique n : ℝ) - OMA.S_oeis_a364193.oneMode n| =
      1 / δ * (|(OMA.S_oeis_a364193.leastUnique n : ℝ) - OMA.S_oeis_a364193.oneMode n| / pp n) * (δ * pp n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
