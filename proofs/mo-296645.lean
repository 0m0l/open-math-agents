import OMAStatements.S_mo_296645

open OMA.S_mo_296645
open MeasureTheory Set

namespace OMA.P_mo_296645

noncomputable def kernel (a b t : ℝ) : ℝ := if t < 1 then t ^ a else t ^ b

lemma kernel_nonneg (a b t : ℝ) (ht : 0 ≤ t) : 0 ≤ kernel a b t := by
  unfold kernel
  split <;> positivity

lemma kernel_int (n : ℕ) (hn : 0 < n) (a b : ℝ)
    (ha : -(n : ℝ) < a) (hb : b < -(n : ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => kernel a b ‖x‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hd : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [hd])
  change Integrable (fun x : E => kernel a b ‖x‖)
  rw [integrable_fun_norm_addHaar volume (f := kernel a b), hd]
  simp only [smul_eq_mul]
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← Ioo_union_Ici_eq_Ioi (show (0 : ℝ) < 1 by norm_num)]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun t : ℝ => t ^ ((n : ℝ) - 1 + a)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    refine (integrableOn_congr_fun ?_ measurableSet_Ioo).2 h
    intro t ht
    simp only [kernel, if_pos ht.2, ← Real.rpow_natCast, hc, ← Real.rpow_add ht.1]
  · have h : IntegrableOn (fun t : ℝ => t ^ ((n : ℝ) - 1 + b)) (Ici 1) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine (integrableOn_congr_fun ?_ measurableSet_Ici).2 h
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans_le ht
    simp only [kernel, if_neg (not_lt.mpr (show 1 ≤ t from ht)), ← Real.rpow_natCast, hc, ← Real.rpow_add ht']

lemma pow_bound (p u v : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p ≤ (2 : ℝ) ^ p * (u ^ p + v ^ p) := by
  rcases le_total u v with h | h
  · calc
      (u + v) ^ p ≤ (2 * v) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * v ^ p := Real.mul_rpow (by norm_num) hv
      _ ≤ _ := by gcongr; have := Real.rpow_nonneg hu p; linarith
  · calc
      (u + v) ^ p ≤ (2 * u) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * u ^ p := Real.mul_rpow (by norm_num) hu
      _ ≤ _ := by gcongr; have := Real.rpow_nonneg hv p; linarith

end OMA.P_mo_296645

open OMA.P_mo_296645

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_296645.main := by
  intro n α β p hn hβ hβα hα hp f hf
  rcases hf with ⟨hf, g, hg, hgn, hineq⟩
  refine ⟨hf, ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let a : ℝ := α * p - ((n : ℝ) + β * p)
  let b : ℝ := -((n : ℝ) + β * p)
  let k : E → ℝ := fun x => kernel a b ‖x‖
  let h : E → ℝ := fun x => |f x| ^ p + |g x| ^ p
  have hpp : 0 < p := by linarith
  have hk : Integrable k μ := kernel_int n hn a b (by dsimp [a]; nlinarith [mul_pos (sub_pos.mpr hβα) hpp])
    (by dsimp [b]; nlinarith [mul_pos hβ hpp])
  have hh : Integrable h μ := by
    have hf' := hf.integrable_norm_rpow (by simp [hpp]) ENNReal.ofReal_ne_top
    have hg' := hg.integrable_norm_rpow (by simp [hpp]) ENNReal.ofReal_ne_top
    change Integrable ((fun x : E => |f x| ^ p) + fun x : E => |g x| ^ p) μ
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hpp.le] using hf'.add hg'
  have h1 : Integrable (fun z : E × E => h z.1 * k (z.1 - z.2)) (μ.prod μ) := by
    have H := (measurePreserving_prod_sub μ μ).integrable_comp_of_integrable (hh.mul_prod hk)
    simpa only [Function.comp_def, k, norm_sub_rev] using H
  have h2 : Integrable (fun z : E × E => k (z.1 - z.2) * h z.2) (μ.prod μ) :=
    (measurePreserving_sub_prod μ μ).integrable_comp_of_integrable (hk.mul_prod hh)
  let F : E × E → ℝ := fun z => |f z.1 - f z.2| ^ p / ‖z.1 - z.2‖ ^ ((n : ℝ) + β * p)
  have hFm : AEMeasurable F (μ.prod μ) := by
    have H₁ : AEMeasurable (fun z : E × E => f z.1) (μ.prod μ) := hf.aemeasurable.comp_fst
    have H₂ : AEMeasurable (fun z : E × E => f z.2) (μ.prod μ) := hf.aemeasurable.comp_snd
    dsimp [F]
    exact ((H₁.sub H₂).abs.pow_const p).div (by fun_prop)
  have hFn : ∀ z, 0 ≤ F z := by intro z; dsimp [F]; positivity
  have hInt : Integrable F (μ.prod μ) := by
    apply ((h1.add h2).const_mul ((2 : ℝ) ^ p)).mono' hFm.aestronglyMeasurable
    filter_upwards [hineq] with z hz
    rcases z with ⟨x,y⟩
    simp only [F, Real.norm_eq_abs, abs_of_nonneg (hFn (x,y))]
    change _ ≤ 2 ^ p * (h x * k (x-y) + k (x-y) * h y)
    let r := ‖x-y‖
    have hr : 0 ≤ r := norm_nonneg _
    have hn' : 0 ≤ k (x-y) := kernel_nonneg a b r hr
    by_cases hr0 : r = 0
    · have he : x = y := sub_eq_zero.mp (norm_eq_zero.mp hr0)
      subst y
      simp only [sub_self, abs_zero, Real.zero_rpow hpp.ne', zero_div]
      have Hx : 0 ≤ h x := by dsimp [h]; positivity
      have Hk : 0 ≤ k (0 : E) := kernel_nonneg a b _ (norm_nonneg _)
      positivity
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    change |f x - f y| ^ p / r ^ ((n : ℝ) + β * p) ≤ _
    by_cases ht : r < 1
    · have hz' : |f x - f y| ≤ r ^ α * (g x + g y) := hz
      have H := Real.rpow_le_rpow (abs_nonneg _) hz' hpp.le
      rw [Real.mul_rpow (Real.rpow_nonneg hr _) (add_nonneg (hgn x) (hgn y)), ← Real.rpow_mul hr] at H
      calc
        _ ≤ (r ^ (α*p) * (g x + g y) ^ p) / r ^ ((n : ℝ) + β*p) :=
          div_le_div_of_nonneg_right H (by positivity)
        _ = r ^ a * (g x + g y) ^ p := by dsimp [a]; rw [Real.rpow_sub hrp]; ring
        _ ≤ r ^ a * (2 ^ p * (g x ^ p + g y ^ p)) :=
          mul_le_mul_of_nonneg_left (pow_bound p _ _ hpp.le (hgn x) (hgn y)) (by positivity)
        _ ≤ _ := by
          simp only [k, kernel, show ‖x-y‖ = r from rfl, if_pos ht, h, abs_of_nonneg (hgn x), abs_of_nonneg (hgn y)]
          have hx : 0 ≤ |f x| ^ p := by positivity
          have hy : 0 ≤ |f y| ^ p := by positivity
          have ha' : 0 ≤ r ^ a := by positivity
          have hp' : 0 ≤ (2 : ℝ) ^ p := by positivity
          nlinarith [mul_nonneg (mul_nonneg ha' hp') hx, mul_nonneg (mul_nonneg ha' hp') hy]
    · have H0 : |f x - f y| ≤ |f x| + |f y| := by
        simpa using abs_sub_le (f x) (0 : ℝ) (f y)
      have H := Real.rpow_le_rpow (abs_nonneg (f x-f y)) H0 hpp.le
      calc
        _ ≤ (|f x| + |f y|) ^ p / r ^ ((n : ℝ) + β*p) := div_le_div_of_nonneg_right H (by positivity)
        _ = r ^ b * (|f x| + |f y|) ^ p := by dsimp [b]; rw [Real.rpow_neg hr]; ring
        _ ≤ r ^ b * (2 ^ p * (|f x| ^ p + |f y| ^ p)) :=
          mul_le_mul_of_nonneg_left (pow_bound p _ _ hpp.le (abs_nonneg _) (abs_nonneg _)) (by positivity)
        _ ≤ _ := by
          simp only [k, kernel, show ‖x-y‖ = r from rfl, if_neg ht, h]
          have hx : 0 ≤ |g x| ^ p := by positivity
          have hy : 0 ≤ |g y| ^ p := by positivity
          have hb' : 0 ≤ r ^ b := by positivity
          have hp' : 0 ≤ (2 : ℝ) ^ p := by positivity
          nlinarith [mul_nonneg (mul_nonneg hb' hp') hx, mul_nonneg (mul_nonneg hb' hp') hy]
  change (∫⁻ x, ∫⁻ y, ENNReal.ofReal (F (x,y))) < ⊤
  rw [← lintegral_prod _ hFm.ennreal_ofReal]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hFn)).1 hInt.hasFiniteIntegral
