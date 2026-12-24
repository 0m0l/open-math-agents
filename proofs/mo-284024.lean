import OMAStatements.S_mo_284024
import Mathlib

open MeasureTheory Set

private lemma summable_mittagLeffler {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : ℝ) :
    Summable (fun n : ℕ => z ^ n / Real.Gamma (α * (n : ℝ) + β)) := by
  apply Summable.of_norm
  let m : ℕ := max 1 (Nat.ceil (1 / α))
  have hm_pos : 0 < m := by positivity
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) * α := by
    have h1 : 1 / α ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have := (div_le_iff₀ hα).mp h1
    linarith
  let r : ℝ := max 1 |z|
  have hr_ge1 : 1 ≤ r := le_max_left 1 |z|
  have hz_le : |z| ≤ r := le_max_right 1 |z|
  let head : ℝ := ∑ n ∈ Finset.range (2 * m), ‖z ^ n / Real.Gamma (α * (n : ℝ) + β)‖
  have hbound : ∀ k : ℕ,
      ∑ n ∈ Finset.range (2 * m + k), ‖z ^ n / Real.Gamma (α * (n : ℝ) + β)‖ ≤
        head + (m : ℝ) * r ^ (3 * m) * Real.exp (r ^ m) := by
    intro k
    rw [Finset.sum_range_add]
    refine add_le_add le_rfl ?_
    have hterm : ∀ j : ℕ,
        ‖z ^ (2 * m + j) / Real.Gamma (α * ((2 * m + j : ℕ) : ℝ) + β)‖ ≤
          r ^ (3 * m) * ((r ^ m) ^ (j / m) / ((j / m).factorial : ℝ)) := by
      intro j
      have harg_pos : 0 < α * ((2 * m + j : ℕ) : ℝ) + β := by positivity
      have hG_pos : 0 < Real.Gamma (α * ((2 * m + j : ℕ) : ℝ) + β) :=
        Real.Gamma_pos_of_pos harg_pos
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hG_pos]
      set q : ℕ := j / m
      have hq_le : q * m ≤ j := Nat.div_mul_le_self j m
      have hj_lt : j < (q + 1) * m := by
        have := Nat.div_add_mod j m
        have hmod := Nat.mod_lt j hm_pos
        dsimp only [q]
        nlinarith
      have hnum : |z| ^ (2 * m + j) ≤ r ^ (3 * m) * (r ^ m) ^ q := by
        calc |z| ^ (2 * m + j)
            ≤ r ^ (2 * m + j) := pow_le_pow_left₀ (abs_nonneg z) hz_le _
          _ ≤ r ^ (3 * m + m * q) := pow_le_pow_right₀ hr_ge1 (by linarith)
          _ = r ^ (3 * m) * (r ^ m) ^ q := by rw [pow_add, pow_mul r m q]
      have harg_ge : ((q + 2 : ℕ) : ℝ) ≤ α * ((2 * m + j : ℕ) : ℝ) + β := by
        have hnm : (q + 2) * m ≤ 2 * m + j := by linarith
        have h1 : ((q + 2 : ℕ) : ℝ) * ((m : ℝ) * α) ≤ α * ((2 * m + j : ℕ) : ℝ) := by
          have : (((q + 2) * m : ℕ) : ℝ) ≤ ((2 * m + j : ℕ) : ℝ) := by exact_mod_cast hnm
          push_cast at this
          have h2' : (↑q + 2) * (↑m * α) = α * ((↑q + 2) * ↑m) := by ring
          push_cast; rw [h2']; nlinarith
        have h2 : ((q + 2 : ℕ) : ℝ) ≤ ((q + 2 : ℕ) : ℝ) * ((m : ℝ) * α) := by
          nlinarith [show (0 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) by positivity]
        linarith
      have hG_ge : ((q.factorial : ℕ) : ℝ) ≤ Real.Gamma (α * ((2 * m + j : ℕ) : ℝ) + β) := by
        have hq2_mem : ((q + 2 : ℕ) : ℝ) ∈ Ici (2 : ℝ) := by
          change (2 : ℝ) ≤ ((q + 2 : ℕ) : ℝ)
          push_cast; linarith
        have harg_mem : α * ((2 * m + j : ℕ) : ℝ) + β ∈ Ici (2 : ℝ) :=
          le_trans hq2_mem harg_ge
        have hmono : Real.Gamma ((q + 2 : ℕ) : ℝ) ≤ Real.Gamma (α * ((2 * m + j : ℕ) : ℝ) + β) :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn hq2_mem harg_mem harg_ge
        have hfac : Real.Gamma ((q + 2 : ℕ) : ℝ) = ((q + 1).factorial : ℝ) := by
          have := Real.Gamma_nat_eq_factorial (q + 1)
          exact_mod_cast this
        have hf_le : (q.factorial : ℝ) ≤ ((q + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ q)
        linarith
      calc |z| ^ (2 * m + j) / Real.Gamma (α * ((2 * m + j : ℕ) : ℝ) + β)
          ≤ (r ^ (3 * m) * (r ^ m) ^ q) / (q.factorial : ℝ) :=
            div_le_div₀ (by positivity) hnum (by positivity) hG_ge
        _ = r ^ (3 * m) * ((r ^ m) ^ q / (q.factorial : ℝ)) := by ring
    calc ∑ j ∈ Finset.range k,
            ‖z ^ (2 * m + j) / Real.Gamma (α * ((2 * m + j : ℕ) : ℝ) + β)‖
        ≤ ∑ j ∈ Finset.range k,
            r ^ (3 * m) * ((r ^ m) ^ (j / m) / ((j / m).factorial : ℝ)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = r ^ (3 * m) * ∑ j ∈ Finset.range k, ((r ^ m) ^ (j / m) / ((j / m).factorial : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ r ^ (3 * m) * ((m : ℝ) * ∑ q ∈ Finset.range k, ((r ^ m) ^ q / (q.factorial : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : Finset.range k ⊆ (Finset.range k ×ˢ Finset.range m).image
              (fun p => p.1 * m + p.2) := by
            intro j hj
            rw [Finset.mem_image]
            refine ⟨(j / m, j % m), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt j hm_pos)⟩, ?_⟩
            · exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self j m) (Finset.mem_range.mp hj))
            · have := Nat.div_add_mod j m; linarith
          calc ∑ j ∈ Finset.range k, ((r ^ m) ^ (j / m) / ((j / m).factorial : ℝ))
              ≤ ∑ j ∈ (Finset.range k ×ˢ Finset.range m).image (fun p => p.1 * m + p.2),
                  ((r ^ m) ^ (j / m) / ((j / m).factorial : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ ∑ p ∈ Finset.range k ×ˢ Finset.range m,
                  ((r ^ m) ^ ((p.1 * m + p.2) / m) / (((p.1 * m + p.2) / m).factorial : ℝ)) :=
                Finset.sum_image_le_of_nonneg fun _ _ => by positivity
            _ = ∑ p ∈ Finset.range k ×ˢ Finset.range m,
                  ((r ^ m) ^ p.1 / (p.1.factorial : ℝ)) := by
                refine Finset.sum_congr rfl fun p hp => ?_
                have hlt : p.2 < m := Finset.mem_range.mp (Finset.mem_product.mp hp).2
                have hdiv : (p.1 * m + p.2) / m = p.1 := by
                  rw [mul_comm p.1 m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hlt, add_zero]
                rw [hdiv]
            _ = (m : ℝ) * ∑ q ∈ Finset.range k, ((r ^ m) ^ q / (q.factorial : ℝ)) := by
                rw [Finset.sum_product]
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ r ^ (3 * m) * ((m : ℝ) * Real.exp (r ^ m)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) k) (by positivity)
      _ = (m : ℝ) * r ^ (3 * m) * Real.exp (r ^ m) := by ring
  refine summable_of_sum_range_le (c := head + (m : ℝ) * r ^ (3 * m) * Real.exp (r ^ m))
    (fun _ => norm_nonneg _) fun N => ?_
  calc ∑ n ∈ Finset.range N, ‖z ^ n / Real.Gamma (α * (n : ℝ) + β)‖
      ≤ ∑ n ∈ Finset.range (2 * m + N), ‖z ^ n / Real.Gamma (α * (n : ℝ) + β)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => norm_nonneg _
    _ ≤ head + (m : ℝ) * r ^ (3 * m) * Real.exp (r ^ m) := hbound N

private lemma integrableOn_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) volume := by
  have hg : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent ha
  have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(r * t)) * (r * t) ^ (a - 1)) (Ioi 0) volume := by
    have hi : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-u) * u ^ (a - 1))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hg
    have hc := hi.comp_mul_left' (ne_of_gt hr)
    have hpre : (fun t : ℝ => r * t) ⁻¹' Ioi 0 = Ioi 0 := by
      ext t; simp only [mem_preimage, mem_Ioi]; exact mul_pos_iff_of_pos_left hr
    have heq : (fun t : ℝ => (Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) (r * t)) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-(r * t)) * (r * t) ^ (a - 1)) := by
      ext t
      by_cases ht : 0 < t
      · have hrt : 0 < r * t := mul_pos hr ht
        simp [ht, hrt]
      · have hrt : ¬ 0 < r * t := fun h => ht ((mul_pos_iff_of_pos_left hr).mp h)
        simp [ht, hrt]
    rw [heq] at hc
    exact (integrable_indicator_iff measurableSet_Ioi).mp hc
  have hscaled : IntegrableOn (fun t : ℝ => r ^ (1 - a) * (Real.exp (-(r * t)) * (r * t) ^ (a - 1))) (Ioi 0) volume :=
    hcomp.const_mul (r ^ (1 - a))
  refine IntegrableOn.congr_fun hscaled (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [Real.mul_rpow hr.le ht0.le]
  have hrr : r ^ (1 - a) * r ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hr]; norm_num
  calc r ^ (1 - a) * (Real.exp (-(r * t)) * (r ^ (a - 1) * t ^ (a - 1)))
      = (r ^ (1 - a) * r ^ (a - 1)) * (t ^ (a - 1) * Real.exp (-(r * t))) := by ring
    _ = t ^ (a - 1) * Real.exp (-(r * t)) := by rw [hrr, one_mul]

private lemma laplace_mittagLeffler {α β lam ξ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hξ : 0 < ξ) (hlt : lam < ξ ^ α) :
    let E : ℝ → ℝ := fun z => ∑' n : ℕ, z ^ n / Real.Gamma (α * (n : ℝ) + β)
    IntegrableOn (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ (β - 1) * E (-(lam * t ^ α))))
      (Ioi 0) volume ∧
    (∫ t : ℝ in Ioi 0, Real.exp (-(ξ * t)) * (t ^ (β - 1) * E (-(lam * t ^ α)))) =
      ξ ^ (α - β) / (ξ ^ α + lam) := by
  intro E
  let F : ℕ → ℝ → ℝ := fun n t =>
    Real.exp (-(ξ * t)) * (t ^ (β - 1) * ((-(lam * t ^ α)) ^ n / Real.Gamma (α * (n : ℝ) + β)))
  have hF_eq : ∀ n : ℕ, ∀ t ∈ Ioi (0 : ℝ),
      F n t = ((-lam) ^ n / Real.Gamma (α * (n : ℝ) + β)) *
        (t ^ (α * (n : ℝ) + β - 1) * Real.exp (-(ξ * t))) := by
    intro n t ht
    have ht0 : 0 < t := ht
    dsimp only [F]
    have hpow : (-(lam * t ^ α)) ^ n = (-lam) ^ n * t ^ (α * (n : ℝ)) := by
      rw [show -(lam * t ^ α) = (-lam) * t ^ α by ring, mul_pow,
        ← Real.rpow_natCast (t ^ α) n, ← Real.rpow_mul ht0.le]
    have htp : t ^ (β - 1) * t ^ (α * (n : ℝ)) = t ^ (α * (n : ℝ) + β - 1) := by
      rw [← Real.rpow_add ht0]; ring_nf
    rw [hpow]
    calc Real.exp (-(ξ * t)) * (t ^ (β - 1) * ((-lam) ^ n * t ^ (α * (n : ℝ)) / Real.Gamma (α * (n : ℝ) + β)))
        = ((-lam) ^ n / Real.Gamma (α * (n : ℝ) + β)) *
            ((t ^ (β - 1) * t ^ (α * (n : ℝ))) * Real.exp (-(ξ * t))) := by ring
      _ = ((-lam) ^ n / Real.Gamma (α * (n : ℝ) + β)) *
            (t ^ (α * (n : ℝ) + β - 1) * Real.exp (-(ξ * t))) := by rw [htp]
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    have ha : 0 < α * (n : ℝ) + β := by positivity
    exact IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_mul ha hξ).const_mul _)
      (fun t ht => (hF_eq n t ht).symm) measurableSet_Ioi
  have hF_norm_int : ∀ n : ℕ,
      ∫ t : ℝ in Ioi 0, ‖F n t‖ = ξ ^ (-β) * (lam * ξ ^ (-α)) ^ n := by
    intro n
    have ha : 0 < α * (n : ℝ) + β := by positivity
    have hG_pos : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos ha
    have hcongr : ∫ t : ℝ in Ioi 0, ‖F n t‖ =
        (lam ^ n / Real.Gamma (α * (n : ℝ) + β)) *
          ∫ t : ℝ in Ioi 0, t ^ (α * (n : ℝ) + β - 1) * Real.exp (-(ξ * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      rw [hF_eq n t ht, norm_mul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
        abs_of_pos hlam, abs_of_pos hG_pos, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)]
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hξ]
    have h1 : (1 / ξ) ^ (α * (n : ℝ) + β) = ξ ^ (-β) * (ξ ^ (-α)) ^ n := by
      rw [one_div, Real.inv_rpow hξ.le, ← Real.rpow_neg hξ.le,
        show -(α * (n : ℝ) + β) = -β + (-α) * (n : ℝ) by ring,
        Real.rpow_add hξ, Real.rpow_mul hξ.le, Real.rpow_natCast]
    rw [h1]
    have hGn : Real.Gamma (α * (n : ℝ) + β) ≠ 0 := ne_of_gt hG_pos
    field_simp [hGn]
    rw [mul_pow, mul_comm]
  have hr_lt : lam * ξ ^ (-α) < 1 := by
    rw [Real.rpow_neg hξ.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hξ α), one_mul]
    exact hlt
  have hr_nn : 0 ≤ lam * ξ ^ (-α) := by positivity
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ in Ioi 0, ‖F n t‖) := by
    simp_rw [hF_norm_int]
    exact (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hsum_eq : ∀ t : ℝ,
      Real.exp (-(ξ * t)) * (t ^ (β - 1) * E (-(lam * t ^ α))) = ∑' n : ℕ, F n t := by
    intro t
    dsimp only [E, F]
    rw [← tsum_mul_left, ← tsum_mul_left]
  have h_ae_int : Integrable (fun t : ℝ => ∑' n : ℕ, F n t) (volume.restrict (Ioi 0)) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => ∑' n : ℕ, F n t) (volume.restrict (Ioi 0)) :=
      AEStronglyMeasurable.tsum fun n => (hF_int n).aestronglyMeasurable
    have hlint : ∫⁻ t : ℝ in Ioi 0, ‖∑' n : ℕ, F n t‖ₑ ∂volume < ⊤ := by
      calc ∫⁻ t : ℝ in Ioi 0, ‖∑' n : ℕ, F n t‖ₑ ∂volume
          ≤ ∫⁻ t : ℝ in Ioi 0, ∑' n : ℕ, ‖F n t‖ₑ ∂volume := by
            refine lintegral_mono fun t => ?_
            exact enorm_tsum_le_tsum_enorm
        _ = ∑' n : ℕ, ∫⁻ t : ℝ in Ioi 0, ‖F n t‖ₑ ∂volume :=
            lintegral_tsum fun n => (hF_int n).aestronglyMeasurable.enorm
        _ = ∑' n : ℕ, ENNReal.ofReal (∫ t : ℝ in Ioi 0, ‖F n t‖) := by
            congr 1; funext n
            rw [ofReal_integral_norm_eq_lintegral_enorm (hF_int n)]
        _ = ENNReal.ofReal (∑' n : ℕ, ∫ t : ℝ in Ioi 0, ‖F n t‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hF_sum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ⟨hmeas, hlint⟩
  have hint_res : IntegrableOn
      (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ (β - 1) * E (-(lam * t ^ α))))
      (Ioi 0) volume := by
    exact (integrable_congr (Filter.Eventually.of_forall hsum_eq)).mpr h_ae_int
  have hval : ∫ t : ℝ in Ioi 0, Real.exp (-(ξ * t)) * (t ^ (β - 1) * E (-(lam * t ^ α))) =
      ξ ^ (α - β) / (ξ ^ α + lam) := by
    simp_rw [hsum_eq]
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm_int : ∀ n : ℕ,
        ∫ t : ℝ in Ioi 0, F n t = ξ ^ (-β) * (-(lam * ξ ^ (-α))) ^ n := by
      intro n
      have ha : 0 < α * (n : ℝ) + β := by positivity
      have hG_pos : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos ha
      have hcongr : ∫ t : ℝ in Ioi 0, F n t =
          ((-lam) ^ n / Real.Gamma (α * (n : ℝ) + β)) *
            ∫ t : ℝ in Ioi 0, t ^ (α * (n : ℝ) + β - 1) * Real.exp (-(ξ * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => hF_eq n t ht
      rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hξ]
      have h1 : (1 / ξ) ^ (α * (n : ℝ) + β) = ξ ^ (-β) * (ξ ^ (-α)) ^ n := by
        rw [one_div, Real.inv_rpow hξ.le, ← Real.rpow_neg hξ.le,
          show -(α * (n : ℝ) + β) = -β + (-α) * (n : ℝ) by ring,
          Real.rpow_add hξ, Real.rpow_mul hξ.le, Real.rpow_natCast]
      rw [h1]
      have hGn : Real.Gamma (α * (n : ℝ) + β) ≠ 0 := ne_of_gt hG_pos
      field_simp [hGn]
      rw [show -(lam * ξ ^ (-α)) = (-lam) * ξ ^ (-α) by ring, mul_pow]
    simp_rw [hterm_int]
    rw [tsum_mul_left]
    have hnorm_lt : ‖-(lam * ξ ^ (-α))‖ < 1 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg hr_nn]; exact hr_lt
    rw [tsum_geometric_of_norm_lt_one hnorm_lt]
    have hxa_pos : 0 < ξ ^ α := Real.rpow_pos_of_pos hξ α
    have hden : ξ ^ α + lam ≠ 0 := by linarith
    have h1 : 1 - -(lam * ξ ^ (-α)) = (ξ ^ α + lam) / ξ ^ α := by
      rw [Real.rpow_neg hξ.le]
      field_simp [ne_of_gt hxa_pos]
      ring
    rw [h1, inv_div, Real.rpow_sub hξ, Real.rpow_neg hξ.le]
    field_simp [ne_of_gt hxa_pos, hden]
  exact ⟨hint_res, hval⟩

theorem OMA.solution : type_of% @OMA.S_mo_284024.main := by
  intro α ξ hα hα1 hξ lam hlt E
  have h1α : 0 < 1 - α := by linarith
  have hlam : 0 < lam := div_pos hα h1α
  have hxa_pos : 0 < ξ ^ α := Real.rpow_pos_of_pos hξ α
  have hden : ξ ^ α + lam ≠ 0 := by linarith
  have h1 := laplace_mittagLeffler hα one_pos hlam hξ hlt
  have hαL := laplace_mittagLeffler hα hα hlam hξ hlt
  have hE1_int : IntegrableOn (fun t : ℝ => Real.exp (-(ξ * t)) * E 1 (-(lam * t ^ α)))
      (Ioi 0) volume := by
    simpa [E, sub_self, Real.rpow_zero, one_mul] using h1.1
  have hE1_val : ∫ t : ℝ in Ioi 0, Real.exp (-(ξ * t)) * E 1 (-(lam * t ^ α)) =
      ξ ^ (α - 1) / (ξ ^ α + lam) := by
    simpa [E, sub_self, Real.rpow_zero, one_mul] using h1.2
  have hEα_int : IntegrableOn
      (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ (α - 1) * E α (-(lam * t ^ α))))
      (Ioi 0) volume := hαL.1
  have hEα_val :
      ∫ t : ℝ in Ioi 0, Real.exp (-(ξ * t)) * (t ^ (α - 1) * E α (-(lam * t ^ α))) =
        1 / (ξ ^ α + lam) := by
    simpa [sub_self, Real.rpow_zero] using hαL.2
  refine ⟨fun β hβ z => summable_mittagLeffler hα hβ z, hE1_int, hE1_val, ?_, ?_, ?_,
    hEα_int, hEα_val, ?_⟩
  · rw [hE1_val, mul_div_assoc']
    congr 1
    calc ξ * ξ ^ (α - 1) = ξ ^ (1 : ℝ) * ξ ^ (α - 1) := by rw [Real.rpow_one]
      _ = ξ ^ (1 + (α - 1)) := (Real.rpow_add hξ _ _).symm
      _ = ξ ^ α := by ring_nf
  · rw [div_eq_mul_inv, add_comm]
  · field_simp [hden]; ring
  · intro T hT
    let ξ₀ : ℝ := (lam + 1) ^ (1 / α)
    have hξ₀_pos : 0 < ξ₀ := Real.rpow_pos_of_pos (by linarith) _
    have hξ₀_lt : lam < ξ₀ ^ α := by
      dsimp only [ξ₀]
      rw [← Real.rpow_mul (by linarith : 0 ≤ lam + 1), one_div_mul_cancel (ne_of_gt hα),
        Real.rpow_one]
      linarith
    have hbase := (laplace_mittagLeffler hα hα hlam hξ₀_pos hξ₀_lt).1
    have hIoc : IntegrableOn
        (fun t : ℝ => Real.exp (-(ξ₀ * t)) * (t ^ (α - 1) * E α (-(lam * t ^ α))))
        (Ioc 0 T) volume :=
      hbase.mono_set Ioc_subset_Ioi_self
    have hdom := (hIoc.norm).const_mul (Real.exp (ξ₀ * T))
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => t ^ (α - 1) * E α (-(lam * t ^ α)))
        (volume.restrict (Ioc 0 T)) := by
      have hm := hIoc.aestronglyMeasurable
      have hc : Continuous (fun t : ℝ => Real.exp (ξ₀ * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      refine (hc.aestronglyMeasurable.mul hm).congr ?_
      filter_upwards with t
      dsimp only [Pi.mul_apply]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hexp_le : Real.exp (ξ₀ * t) ≤ Real.exp (ξ₀ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hξ₀_pos.le)
    rw [norm_mul (Real.exp (-(ξ₀ * t))), Real.norm_eq_abs (Real.exp (-(ξ₀ * t))),
      abs_of_pos (Real.exp_pos _)]
    calc ‖t ^ (α - 1) * E α (-(lam * t ^ α))‖
        = Real.exp (ξ₀ * t) * (Real.exp (-(ξ₀ * t)) * ‖t ^ (α - 1) * E α (-(lam * t ^ α))‖) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (ξ₀ * T) * (Real.exp (-(ξ₀ * t)) * ‖t ^ (α - 1) * E α (-(lam * t ^ α))‖) := by
          exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
