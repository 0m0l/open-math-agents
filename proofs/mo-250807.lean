import OMAStatements.S_mo_250807
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OMA.S_mo_250807

noncomputable section

theorem total_add (f g : List Obs → ℝ) (n : ℕ) :
    total (fun zs => f zs + g zs) n = total f n + total g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [total, ih, Finset.sum_add_distrib]

theorem total_mul (c : ℝ) (f : List Obs → ℝ) (n : ℕ) :
    total (fun zs => c * f zs) n = c * total f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [total, ih, Finset.mul_sum]

theorem weights_sum (π : Policy) (p q : ℝ) (past : List Obs) :
    (∑ z : Obs, weight π p q past z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, weight, arm, reward, Bool.false_eq_true, ↓reduceIte]
  ring

theorem weight_pulls (π : Policy) (p q : ℝ) (past : List Obs) :
    (∑ z : Obs, weight π p q past z * indicators z) = π past := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, weight, arm, reward, indicators, Bool.false_eq_true, ↓reduceIte]
  ring

theorem weight_logs (π : Policy) (p q q' : ℝ) (past : List Obs) :
    (∑ z : Obs, weight π p q past z * stepLog q q' z) = π past * kl q q' := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, weight, arm, reward, stepLog, kl, Bool.false_eq_true, ↓reduceIte]
  ring

theorem trajectories_sum (π : Policy) (p q : ℝ) (past : List Obs) (n : ℕ) :
    total (trajectory π p q past) n = 1 := by
  induction n generalizing past with
  | zero => rfl
  | succ n ih =>
    simp only [total, trajectory, total_mul, ih, mul_one, weights_sum]

theorem reward_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (r : Bool) : 0 ≤ reward p r := by
  cases r
  · exact sub_nonneg.mpr h₁
  · exact h₀

theorem reward_pos {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (r : Bool) : 0 < reward p r := by
  cases r
  · exact sub_pos.mpr h₁
  · exact h₀

theorem likelihood_factor (π : Policy) {p q q' : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq'₀ : 0 < q') (hq'₁ : q' < 1) (past zs : List Obs)
    (hpath : trajectory π p q past zs ≠ 0) :
    trajectory π p q past zs = trajectory π p q' past zs * Real.exp (logPath q q' zs) := by
  induction zs generalizing past with
  | nil => simp [trajectory, logPath]
  | cons z zs ih =>
    have hparts := mul_ne_zero_iff.mp (show weight π p q past z *
      trajectory π p q (z :: past) zs ≠ 0 from hpath)
    rw [trajectory, trajectory, logPath, Real.exp_add, ih (z :: past) hparts.2]
    have hstep : weight π p q past z = weight π p q' past z * Real.exp (stepLog q q' z) := by
      obtain ⟨a, r⟩ := z
      cases a
      · simp [weight, arm, stepLog]
      · simp only [weight, arm, stepLog, if_true]
        have hqne : reward q r ≠ 0 := (mul_ne_zero_iff.mp (show
          reward (π past) true * reward q r ≠ 0 from hparts.1)).2
        have hqr := lt_of_le_of_ne (reward_nonneg hq₀ hq₁ r) hqne.symm
        rw [Real.exp_log (div_pos hqr (reward_pos hq'₀ hq'₁ r))]
        field_simp [(reward_pos hq'₀ hq'₁ r).ne']
    rw [hstep]
    ring

theorem weighted_likelihood (π : Policy) {p q q' : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq'₀ : 0 < q') (hq'₁ : q' < 1) (past zs : List Obs) :
    trajectory π p q past zs * Real.log (trajectory π p q past zs / trajectory π p q' past zs) =
      trajectory π p q past zs * logPath q q' zs := by
  by_cases hz : trajectory π p q past zs = 0
  · simp [hz]
  · have h := likelihood_factor π hq₀ hq₁ hq'₀ hq'₁ past zs hz
    have hz' : trajectory π p q' past zs ≠ 0 := fun he => hz (by simp [h, he])
    have he : trajectory π p q past zs / trajectory π p q' past zs = Real.exp (logPath q q' zs) := by
      rw [h]
      field_simp
    rw [he, Real.log_exp]

theorem chain_sum (π : Policy) (p q q' : ℝ) (past : List Obs) (n : ℕ) :
    total (fun zs => trajectory π p q past zs * logPath q q' zs) n =
      kl q q' * total (fun zs => trajectory π p q past zs * pulls zs) n := by
  induction n generalizing past with
  | zero => simp [total, logPath, pulls]
  | succ n ih =>
    simp only [total, trajectory, logPath, pulls]
    let w := weight π p q past
    have hs (z : Obs) (f : List Obs → ℝ) (a : ℝ) :
        total (fun zs => (w z * trajectory π p q (z :: past) zs) * (a + f zs)) n =
          w z * a + w z * total (fun zs => trajectory π p q (z :: past) zs * f zs) n := by
      have h : (fun zs => (w z * trajectory π p q (z :: past) zs) * (a + f zs)) =
          (fun zs => (w z * a) * trajectory π p q (z :: past) zs +
            w z * (trajectory π p q (z :: past) zs * f zs)) := by funext zs; ring
      rw [h, total_add, total_mul, total_mul, trajectories_sum, mul_one]
    change (∑ z : Obs, total (fun zs => w z * trajectory π p q (z :: past) zs *
      (stepLog q q' z + logPath q q' zs)) n) =
      kl q q' * ∑ z : Obs, total (fun zs => w z * trajectory π p q (z :: past) zs *
        (indicators z + pulls zs)) n
    simp only [hs, Finset.sum_add_distrib, ih, weight_logs, weight_pulls, w]
    rw [mul_add, mul_comm (kl q q') (π past), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem history_chain_rule (π : Policy) {p q q' : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq'₀ : 0 < q') (hq'₁ : q' < 1) (n : ℕ) :
    historyKL π p q q' n = expectedPulls π p q n * kl q q' := by
  unfold historyKL expectedPulls
  simp only [weighted_likelihood π hq₀ hq₁ hq'₀ hq'₁, chain_sum]
  exact mul_comm _ _

theorem kl_pos {q p : ℝ} (hq : 0 ≤ q) (hqp : q < p) (hp : p < 1) : 0 < kl q p := by
  have hp₀ : 0 < p := hq.trans_lt hqp
  by_cases hz : q = 0
  · subst q
    have hcompl : 0 < 1 - p := sub_pos.mpr hp
    simpa [kl, one_div, Real.log_inv] using neg_pos.mpr
      (Real.log_neg hcompl (by linarith : 1 - p < 1))
  · have hq₀ : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hq₁ : 0 < 1 - q := sub_pos.mpr (hqp.trans hp)
    have hp₁ : 0 < 1 - p := sub_pos.mpr hp
    have hf : p / q ≠ 1 := ne_of_gt ((one_lt_div hq₀).2 hqp)
    have hfirst := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hp₀ hq₀) hf) hq₀
    have hsecond := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp₁ hq₁)) hq₁.le
    have hsum := add_lt_add_of_lt_of_le hfirst hsecond
    have hzero : q * (p / q - 1) + (1 - q) * ((1 - p) / (1 - q) - 1) = 0 := by
      field_simp [hq₀.ne', hq₁.ne']; ring
    have h₁ : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    have h₂ : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by
      rw [← Real.log_inv, inv_div]
    rw [hzero] at hsum
    rw [kl, h₁, h₂]
    linarith

theorem kl_continuousAt {q p : ℝ} (hq : 0 ≤ q) (hqp : q < p) (hp : p < 1) :
    ContinuousAt (kl q) p := by
  have hp₀ : 0 < p := hq.trans_lt hqp
  have hp₁ : 0 < 1 - p := sub_pos.mpr hp
  have hq₁ : 0 < 1 - q := sub_pos.mpr (hqp.trans hp)
  have hCompl : ContinuousAt (fun x : ℝ => (1 - q) / (1 - x)) p :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) hp₁.ne'
  have hRight : ContinuousAt (fun x : ℝ => (1 - q) * Real.log ((1 - q) / (1 - x))) p :=
    continuousAt_const.mul (ContinuousAt.comp' (f := fun x : ℝ => (1 - q) / (1 - x))
      (x := p) (Real.continuousAt_log (div_pos hq₁ hp₁).ne') hCompl)
  by_cases hz : q = 0
  · change ContinuousAt (fun x : ℝ => kl q x) p
    simpa only [kl, hz, zero_mul, zero_add] using hRight
  · have hq₀ : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hRatio : ContinuousAt (fun x : ℝ => q / x) p :=
      continuousAt_const.div continuousAt_id hp₀.ne'
    have hLeft : ContinuousAt (fun x : ℝ => q * Real.log (q / x)) p :=
      continuousAt_const.mul (ContinuousAt.comp' (f := fun x : ℝ => q / x)
        (x := p) (Real.continuousAt_log (div_pos hq₀ hp₀).ne') hRatio)
    exact hLeft.add hRight

theorem nearby_better_arm {q p ε : ℝ} (hq : 0 ≤ q) (hqp : q < p) (hp : p < 1)
    (hε : 0 < ε) : ∃ q' : ℝ, p < q' ∧ q' < 1 ∧ kl q q' ≤ (1 + ε) * kl q p := by
  have hpos := kl_pos hq hqp hp
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousAt_iff.mp (kl_continuousAt hq hqp hp) (ε * kl q p) (mul_pos hε hpos)
  let h := min (δ / 2) ((1 - p) / 2)
  have hh : 0 < h := lt_min (by linarith) (by linarith)
  have hδ' : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have hp' : p + h < 1 := by linarith [show h ≤ (1 - p) / 2 from min_le_right _ _]
  have hdist : dist (p + h) p < δ := by
    rw [Real.dist_eq, show p + h - p = h by ring, abs_of_pos hh]
    exact hδ'
  have hclose := hnear hdist
  rw [Real.dist_eq] at hclose
  have hb := (abs_lt.mp hclose).2
  refine ⟨p + h, by linarith, hp', ?_⟩
  linarith

theorem total_nonneg (f : List Obs → ℝ) (hf : ∀ zs, 0 ≤ f zs) (n : ℕ) :
    0 ≤ total f n := by
  induction n generalizing f with
  | zero => exact hf []
  | succ n ih => exact Finset.sum_nonneg fun z _ => ih _ (fun zs => hf (z :: zs))

theorem trajectory_nonneg (π : Policy) (hπ : ∀ past, 0 ≤ π past ∧ π past ≤ 1)
    {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (past zs : List Obs) :
    0 ≤ trajectory π p q past zs := by
  induction zs generalizing past with
  | nil => exact zero_le_one
  | cons z zs ih =>
    have har : 0 ≤ arm p q z.1 ∧ arm p q z.1 ≤ 1 := by
      cases z.1
      · exact hp
      · exact hq
    exact mul_nonneg (mul_nonneg (reward_nonneg (hπ past).1 (hπ past).2 z.1)
      (reward_nonneg har.1 har.2 z.2)) (ih (z :: past))

theorem pulls_nonneg (zs : List Obs) : 0 ≤ pulls zs := by
  induction zs with
  | nil => exact le_rfl
  | cons z zs ih =>
    have hz : 0 ≤ indicators z := by cases ha : z.1 <;> simp [indicators, ha]
    exact add_nonneg hz ih

theorem first_arm_paths (π : Policy) (p q q' : ℝ) (past zs : List Obs)
    (h : ∀ z ∈ zs, z.1 = false) : trajectory π p q past zs = trajectory π p q' past zs := by
  induction zs generalizing past with
  | nil => rfl
  | cons z zs ih =>
    have ha := h z (by simp)
    have ht : ∀ u ∈ zs, u.1 = false := fun u hu => h u (by simp [hu])
    simp only [trajectory, weight, arm, ha, Bool.false_eq_true, ↓reduceIte, ih (z :: past) ht]

end

end OMA.S_mo_250807

open OMA.S_mo_250807

theorem OMA.solution : type_of% @OMA.S_mo_250807.main := by
  intro π hπ p q ε hq hqp hp hε
  obtain ⟨q', hbetter, hq'₁, hnear⟩ := nearby_better_arm hq hqp hp hε
  have hp₀ := hq.trans_lt hqp
  have hq'₀ := hp₀.trans hbetter
  have hp' : 0 ≤ p ∧ p ≤ 1 := ⟨hp₀.le, hp.le⟩
  have hq' : 0 ≤ q ∧ q ≤ 1 := ⟨hq, (hqp.trans hp).le⟩
  have hq'' : 0 ≤ q' ∧ q' ≤ 1 := ⟨hq'₀.le, hq'₁.le⟩
  refine ⟨q', hbetter, hq'₁, hnear, ?_, ?_, ?_⟩
  · intro n
    have he : 0 ≤ expectedPulls π p q n := total_nonneg _
      (fun zs => mul_nonneg (trajectory_nonneg π hπ hp' hq' [] zs) (pulls_nonneg zs)) n
    have hkl : historyKL π p q q' n = expectedPulls π p q n * kl q q' :=
      history_chain_rule π hq hq'.2 hq'₀ hq'₁ n
    exact ⟨trajectories_sum π p q [] n, trajectories_sum π p q' [] n, hkl,
      hkl.le.trans (mul_le_mul_of_nonneg_left hnear he)⟩
  · intro zs
    exact ⟨trajectory_nonneg π hπ hp' hq' [] zs, trajectory_nonneg π hπ hp' hq'' [] zs,
      first_arm_paths π p q q' [] zs⟩
  · exact ne_of_gt hqp
