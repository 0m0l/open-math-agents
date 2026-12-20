import OMAStatements.S_mo_448870

open OMA.S_mo_448870
open MeasureTheory Set Real
open scoped Nat

namespace OMA.P_mo_448870

noncomputable def w (k : ℕ) (t : ℝ) : ℝ := t ^ k / (exp t - 1)

lemma expInt (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ k * exp (-b * t)) (Ioi 0) := by
  simpa only [rpow_natCast, rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ)) one_pos hb)

lemma expMoment (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, t ^ k * exp (-b * t)) = (k ! : ℝ) / b ^ (k + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k : ℝ))
    (b := b) one_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ)) hb
  simp only [div_one, one_div_one, mul_one, one_mul, rpow_one] at h
  rw [rpow_neg hb.le, ← Nat.cast_succ, rpow_natCast] at h
  simpa [rpow_natCast, Gamma_nat_eq_factorial, Nat.cast_succ, div_eq_mul_inv, mul_comm] using h

lemma geomExp {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => exp (-(j + 1 : ℝ) * t)) (1 / (exp t - 1)) := by
  have he : exp (-t) < 1 := by simpa using exp_lt_exp.mpr (neg_lt_zero.mpr ht)
  have hs := (hasSum_geometric_of_norm_lt_one (show ‖exp (-t)‖ < 1 by
    simpa [Real.norm_of_nonneg (exp_pos _).le] using he)).mul_left (exp (-t))
  have he' : exp t ≠ 0 := (exp_pos _).ne'
  have hd : exp t - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [Real.add_one_le_exp t])
  have hf : (fun j : ℕ => exp (-t) * exp (-t) ^ j) =
      (fun j : ℕ => exp (-(j + 1 : ℝ) * t)) := by
    funext j
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  have hv : exp (-t) * (1 - exp (-t))⁻¹ = 1 / (exp t - 1) := by
    have hne : 1 - exp (-t) ≠ 0 := sub_ne_zero.mpr (ne_of_gt he)
    rw [exp_neg] at hne ⊢
    field_simp
    <;> ring
  rw [hf, hv] at hs
  exact hs

lemma moment (n : ℕ) (hn : 0 < n) :
    (∫ t : ℝ in Ioi 0, w (2 * n - 1) t) = ((2 * n - 1)! : ℝ) * eulerValue n := by
  let k := 2 * n - 1
  have hk : k + 1 = 2 * n := by dsimp [k]; omega
  let F (j : ℕ) (t : ℝ) := t ^ k * exp (-(j + 1 : ℝ) * t)
  have hF (j : ℕ) : IntegrableOn (F j) (Ioi 0) := expInt k (by positivity)
  have hm (j : ℕ) : (∫ t in Ioi (0 : ℝ), F j t) = (k ! : ℝ) / (j + 1 : ℝ) ^ (2 * n) := by
    rw [show F j = fun t => t ^ k * exp (-(j + 1 : ℝ) * t) by rfl, expMoment k (by positivity), hk]
  have hz : HasSum (fun j : ℕ => 1 / (j + 1 : ℝ) ^ (2 * n)) (eulerValue n) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hn.ne')
    simpa [eulerValue, Nat.cast_add, show 2 * n ≠ 0 by omega] using h
  have hs : HasSum (fun j => ∫ t in Ioi (0 : ℝ), F j t) ((k ! : ℝ) * eulerValue n) := by
    simpa only [hm, mul_one_div] using hz.mul_left (k ! : ℝ)
  have hnorm (j : ℕ) : (∫ t in Ioi (0 : ℝ), ‖F j t‖) = ∫ t in Ioi (0 : ℝ), F j t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact Real.norm_of_nonneg (by dsimp [F]; have := mem_Ioi.mp ht; positivity)
  have H := hasSum_integral_of_summable_integral_norm hF (by simpa only [hnorm] using hs.summable)
  have hh : (∫ t in Ioi (0 : ℝ), ∑' j, F j t) = ∫ t in Ioi (0 : ℝ), w k t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simpa [F, w, div_eq_mul_inv] using ((geomExp (mem_Ioi.mp ht)).mul_left (t ^ k)).tsum_eq
  rw [hh] at H
  exact H.unique hs

lemma boundInt (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    IntegrableOn (fun t => w k t * cosh (a * t)) (Ioi 0) := by
  have h := (expInt (k - 1) (show 0 < 1 - a by linarith)).add
    (expInt k (show 0 < 1 - a by linarith))
  apply h.mono' (by unfold w; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht : 0 < t := ht
  have he : 0 < exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hp : 0 ≤ w k t := by unfold w; positivity
  have hc : cosh (a * t) ≤ exp (a * t) := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (show -(a * t) ≤ a * t by nlinarith)]
  have hrat : t / (exp t - 1) ≤ (t + 1) * exp (-t) := by
    rw [exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ he (exp_pos t)).2
    nlinarith [Real.add_one_le_exp t]
  have hpow : t ^ k = t ^ (k - 1) * t := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hw : w k t ≤ (t ^ (k - 1) * (t + 1)) * exp (-t) := by
    rw [w, hpow, mul_div_assoc]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hrat (pow_nonneg ht.le (k - 1))
  rw [Real.norm_of_nonneg (mul_nonneg hp (cosh_pos _).le)]
  calc
    _ ≤ w k t * exp (a * t) := mul_le_mul_of_nonneg_left hc hp
    _ ≤ (t ^ (k - 1) * (t + 1)) * exp (-t) * exp (a * t) :=
      mul_le_mul_of_nonneg_right hw (exp_pos _).le
    _ = _ := by
      change _ = t ^ (k - 1) * exp (-(1 - a) * t) + t ^ k * exp (-(1 - a) * t)
      rw [hpow, mul_assoc (t ^ (k - 1) * (t + 1)), ← exp_add]
      rw [show -t + a * t = -(1 - a) * t by ring]
      ring

end OMA.P_mo_448870

open OMA.P_mo_448870

theorem OMA.solution : type_of% @OMA.S_mo_448870.main := by
  intro n hn a ha ha'
  let k := 2 * n - 1
  let F (j : ℕ) (t : ℝ) := w k t * ((-1 : ℝ) ^ j * (a * t) ^ (2 * j) / (2 * j)!)
  let B (j : ℕ) (t : ℝ) := w k t * ((a * t) ^ (2 * j) / (2 * j)!)
  have hb (t : ℝ) : HasSum (fun j => B j t) (w k t * cosh (a * t)) :=
    (Real.hasSum_cosh (a * t)).mul_left _
  have hsum (t : ℝ) : HasSum (fun j => F j t) (w k t * cos (a * t)) :=
    (Real.hasSum_cos (a * t)).mul_left _
  have H := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (f := fun t => w k t * cos (a * t)) B
    (fun j => by unfold F w; fun_prop)
    (fun j => by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht : 0 < t := ht
      have he : 0 < exp t - 1 := by linarith [Real.add_one_le_exp t]
      have hp : 0 ≤ w k t := by unfold w; positivity
      simp [F, B, norm_mul, norm_div, norm_pow, Real.norm_of_nonneg hp,
        Real.norm_of_nonneg (show 0 ≤ a * t by positivity)])
    (Filter.Eventually.of_forall fun t => (hb t).summable)
    (by
      rw [show (fun t => ∑' j, B j t) = (fun t => w k t * cosh (a * t)) by
        funext t
        exact (hb t).tsum_eq]
      exact boundInt k (by dsimp [k]; omega) ha ha')
    (Filter.Eventually.of_forall hsum)
  have hI (j : ℕ) :
      (∫ t in Ioi (0 : ℝ), F j t) =
        ((-1 : ℝ) ^ j * a ^ (2 * j) / (2 * j)!) *
          (((2 * (n + j) - 1)! : ℝ) * eulerValue (n + j)) := by
    rw [← moment (n + j) (by omega), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hk : 2 * (n + j) - 1 = k + 2 * j := by dsimp [k]; omega
    simp only [F, w, hk, pow_add, mul_pow]
    ring
  have hG : Gamma (2 * (n : ℝ)) = (k ! : ℝ) := by
    rw [show 2 * (n : ℝ) = (k : ℝ) + 1 by
      exact_mod_cast (show 2 * n = k + 1 by dsimp [k]; omega), Gamma_nat_eq_factorial]
  have H' := H.div_const ((k ! : ℝ))
  unfold cosineZeta
  rw [hG]
  have hf : (fun j => (∫ t in Ioi (0 : ℝ), F j t) / (k ! : ℝ)) = bernoulliTerm n a := by
    funext j
    rw [hI]
    unfold bernoulliTerm
    dsimp [k]
    ring
  have hv : (∫ t in Ioi (0 : ℝ), w k t * cos (a * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ (2 * n - 1) * cos (a * t) / (exp t - 1) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold w
    dsimp [k]
    ring
  rw [hf, hv] at H'
  exact H'
