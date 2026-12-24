import OMAStatements.S_mo_419965
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_419965

namespace X108W8

lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

lemma qP_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) : 0 < qPochhammer t k := by
  unfold qPochhammer
  apply Finset.prod_pos
  intro i hi
  have : t ^ i < 1 := pow_lt_one₀ ht0.le ht1 (by simp at hi; omega)
  linarith

lemma qP_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) : (1 - t) ^ k ≤ qPochhammer t k := by
  unfold qPochhammer
  have : (1 - t) ^ k = ∏ i ∈ Finset.Icc 1 k, (1 - t) := by simp
  rw [this]
  apply Finset.prod_le_prod
  · intro i _; linarith
  · intro i hi
    have : t ^ i ≤ t := pow_le_of_le_one ht0.le ht1.le (by simp at hi; omega)
    linarith

lemma qP_succ (t : ℝ) (k : ℕ) : qPochhammer t (k+1) = qPochhammer t k * (1 - t^(k+1)) := by
  unfold qPochhammer
  rw [Finset.prod_Icc_succ_top (by omega)]

noncomputable def cc (t : ℝ) (k : ℕ) : ℝ := (-1) ^ k * t ^ (k.choose 2) / qPochhammer t k
noncomputable def aa (t : ℝ) (k : ℕ) : ℝ := (-1) ^ k * t ^ ((k+1).choose 2) / qPochhammer t k
noncomputable def BB (t : ℝ) (k : ℕ) : ℝ := t ^ (k.choose 2) / (1 - t) ^ k

lemma BB_succ {t : ℝ} (ht1 : t < 1) (k : ℕ) : BB t (k+1) = BB t k * (t ^ k / (1 - t)) := by
  have : (1 - t) ≠ 0 := by linarith
  unfold BB; rw [choose_two_succ, pow_add, pow_succ]; field_simp

lemma BB_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) : 0 < BB t k := by
  unfold BB; have : 0 < 1 - t := by linarith
  positivity

lemma BB_summable {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : Summable (BB t) := by
  have h1 : 0 < 1 - t := by linarith
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1
  have hev : ∀ᶠ k : ℕ in Filter.atTop, t ^ k < (1 - t) / 2 :=
    (tendsto_order.1 hl).2 _ (by linarith)
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [hev] with k hk
  rw [BB_succ ht1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (BB_pos ht0 ht1 k),
    abs_of_pos (mul_pos (BB_pos ht0 ht1 k) (by positivity))]
  have : t ^ k / (1 - t) ≤ 1 / 2 := by
    rw [div_le_iff₀ h1]; linarith
  have := BB_pos ht0 ht1 k
  nlinarith

lemma abs_cc_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) : |cc t k| ≤ BB t k := by
  unfold cc BB
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos ht0 _), abs_of_pos (qP_pos ht0 ht1 k)]
  apply div_le_div_of_nonneg_left (pow_pos ht0 _).le (pow_pos (by linarith) _) (qP_ge ht0 ht1 k)

lemma aa_eq (t : ℝ) (k : ℕ) : aa t k = cc t k * t ^ k := by
  unfold aa cc; rw [choose_two_succ, pow_add]; ring

lemma abs_aa_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) : |aa t k| ≤ BB t k := by
  rw [aa_eq, abs_mul, abs_of_pos (pow_pos ht0 _)]
  have := abs_cc_le ht0 ht1 k
  have h2 : t ^ k ≤ 1 := pow_le_one₀ ht0.le ht1.le
  nlinarith [abs_nonneg (cc t k)]

lemma cc_succ {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) :
    cc t (k+1) = aa t (k+1) - aa t k := by
  have hQ := qP_pos ht0 ht1 k
  have hu : t ^ (k+1) < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
  have hu' : 1 - t ^ (k+1) ≠ 0 := by linarith
  unfold cc aa
  rw [qP_succ, choose_two_succ (k+1), pow_add]
  field_simp
  ring

lemma cc_zero (t : ℝ) : cc t 0 = 1 := by simp [cc, qPochhammer]
lemma aa_zero (t : ℝ) : aa t 0 = 1 := by simp [aa, qPochhammer]

lemma cc_rec {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) :
    cc t (k+1) * (1 - t ^ (k+1)) = - (t ^ k * cc t k) := by
  have hQ := qP_pos ht0 ht1 k
  have hu : t ^ (k+1) < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
  have hu' : 1 - t ^ (k+1) ≠ 0 := by linarith
  unfold cc
  rw [qP_succ, choose_two_succ k, pow_add]
  field_simp
  ring

end X108W8

namespace X108W8

noncomputable def Phi (t x : ℝ) : ℝ := ∑' k : ℕ, aa t k * Real.exp (-(x / t ^ k))
noncomputable def Hh (t x : ℝ) : ℝ := ∑' k : ℕ, cc t k * Real.exp (-(x / t ^ k))

lemma exp_le_one' {t x : ℝ} (ht0 : 0 < t) (hx : 0 ≤ x) (k : ℕ) :
    Real.exp (-(x / t ^ k)) ≤ 1 := by
  rw [Real.exp_le_one_iff]; have := pow_pos ht0 k; have : 0 ≤ x / t ^ k := by positivity
  linarith

lemma exp_le_exp' {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 ≤ x) (k : ℕ) :
    Real.exp (-(x / t ^ k)) ≤ Real.exp (-x) := by
  rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (pow_pos ht0 k)]
  have : t ^ k ≤ 1 := pow_le_one₀ ht0.le ht1.le
  nlinarith

lemma summ_gen {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 ≤ x) (u : ℕ → ℝ)
    (hu : ∀ k, |u k| ≤ BB t k) : Summable (fun k => u k * Real.exp (-(x / t ^ k))) := by
  refine (BB_summable ht0 ht1).of_norm_bounded (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have := exp_le_one' ht0 hx k
  have := Real.exp_pos (-(x / t ^ k))
  nlinarith [hu k, abs_nonneg (u k)]

lemma summ_aa {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 ≤ x) :
    Summable (fun k => aa t k * Real.exp (-(x / t ^ k))) :=
  summ_gen ht0 ht1 hx _ (abs_aa_le ht0 ht1)

lemma summ_cc {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 ≤ x) :
    Summable (fun k => cc t k * Real.exp (-(x / t ^ k))) :=
  summ_gen ht0 ht1 hx _ (abs_cc_le ht0 ht1)

lemma H_eq {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 ≤ x) :
    Hh t x = Phi t x - Phi t (x / t) := by
  have hxt : 0 ≤ x / t := by positivity
  have e1 : ∀ k : ℕ, x / t / t ^ k = x / t ^ (k+1) := by
    intro k; rw [div_div, pow_succ, mul_comm]
  unfold Hh Phi
  rw [(summ_cc ht0 ht1 hx).tsum_eq_zero_add, (summ_aa ht0 ht1 hx).tsum_eq_zero_add]
  simp_rw [e1]
  have s1 := (summable_nat_add_iff 1).mpr (summ_aa ht0 ht1 hx)
  have s2 : Summable (fun k : ℕ => aa t k * Real.exp (-(x / t ^ (k+1)))) := by
    have := summ_aa ht0 ht1 hxt; simp_rw [e1] at this; exact this
  simp only [cc_succ ht0 ht1, sub_mul, cc_zero, aa_zero]
  rw [s1.tsum_sub s2]
  ring

lemma Phi_deriv {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 < x) :
    HasDerivAt (Phi t) (- Hh t x) x := by
  have key := hasDerivAt_tsum_of_isPreconnected (u := BB t) (t := Set.Ioi (0:ℝ))
    (g := fun k y => aa t k * Real.exp (-(y / t ^ k)))
    (g' := fun k y => aa t k * (Real.exp (-(y / t ^ k)) * (-(1 / t ^ k))))
    (BB_summable ht0 ht1) isOpen_Ioi isPreconnected_Ioi
    (fun k y _ => by
      apply HasDerivAt.const_mul
      have := ((hasDerivAt_id y).div_const (t ^ k)).neg.exp
      simpa [neg_div] using this)
    (fun k y hy => by
      have hk := pow_pos ht0 k
      have e : aa t k * (Real.exp (-(y / t ^ k)) * (-(1 / t ^ k)))
          = -(cc t k * Real.exp (-(y / t ^ k))) := by
        rw [aa_eq]; field_simp
      rw [e, norm_neg, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have := exp_le_one' ht0 (le_of_lt hy) k
      have := Real.exp_pos (-(y / t ^ k))
      nlinarith [abs_cc_le ht0 ht1 k, abs_nonneg (cc t k)])
    (Set.mem_Ioi.2 hx) (summ_aa ht0 ht1 hx.le) (Set.mem_Ioi.2 hx)
  have e : ∀ k : ℕ, aa t k * (Real.exp (-(x / t ^ k)) * (-(1 / t ^ k)))
          = -(cc t k * Real.exp (-(x / t ^ k))) := by
    intro k; have hk := pow_pos ht0 k
    rw [aa_eq]; field_simp
  simp_rw [e, tsum_neg] at key
  exact key

lemma Phi_cont {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : ContinuousOn (Phi t) (Set.Ici 0) := by
  apply continuousOn_tsum (u := BB t) (fun k => by fun_prop) (BB_summable ht0 ht1)
  intro k x hx
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have := exp_le_one' ht0 (Set.mem_Ici.1 hx) k
  have := Real.exp_pos (-(x / t ^ k))
  nlinarith [abs_aa_le ht0 ht1 k, abs_nonneg (aa t k)]

lemma Hh_cont {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : ContinuousOn (Hh t) (Set.Ici 0) := by
  apply continuousOn_tsum (u := BB t) (fun k => by fun_prop) (BB_summable ht0 ht1)
  intro k x hx
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have := exp_le_one' ht0 (Set.mem_Ici.1 hx) k
  have := Real.exp_pos (-(x / t ^ k))
  nlinarith [abs_cc_le ht0 ht1 k, abs_nonneg (cc t k)]

lemma Phi_bound {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 ≤ x) :
    |Phi t x| ≤ (∑' k, BB t k) * Real.exp (-x) := by
  unfold Phi
  rw [← tsum_mul_right]
  have hs := summ_aa ht0 ht1 hx
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) hs.norm ((BB_summable ht0 ht1).mul_right _)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have := exp_le_exp' ht0 ht1 hx k
  have := Real.exp_pos (-(x / t ^ k))
  nlinarith [abs_aa_le ht0 ht1 k, abs_nonneg (aa t k)]

lemma Phi_tendsto_atTop {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Filter.Tendsto (Phi t) Filter.atTop (nhds 0) := by
  have h2 : Filter.Tendsto (fun x : ℝ => (∑' k, BB t k) * Real.exp (-x)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (∑' k, BB t k)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun x => abs_nonneg _) ?_ h2
  filter_upwards [Filter.eventually_ge_atTop 0] with x hx
  exact Phi_bound ht0 ht1 hx

end X108W8

namespace X108W8

lemma Hh_large {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : ∀ᶠ x in Filter.atTop, 0 < Hh t x := by
  set S := ∑' k, BB t (k+1)
  have hc : 0 < 1 / t - 1 := by rw [one_div, sub_pos]; exact one_lt_inv₀ ht0 |>.2 ht1
  have hT : Filter.Tendsto (fun x : ℝ => S * Real.exp (-(x * (1/t - 1)))) Filter.atTop (nhds 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.atTop_mul_const hc)).const_mul S
    simpa using this
  filter_upwards [(tendsto_order.1 hT).2 1 one_pos, Filter.eventually_ge_atTop 0] with x hx hx0
  have hs := summ_cc ht0 ht1 hx0
  unfold Hh
  rw [hs.tsum_eq_zero_add, cc_zero]
  simp only [pow_zero, div_one, one_mul]
  have hs1 := (summable_nat_add_iff 1).mpr hs
  have hB1 : Summable (fun k => BB t (k+1)) := (summable_nat_add_iff 1).mpr (BB_summable ht0 ht1)
  have bound : |∑' k : ℕ, cc t (k+1) * Real.exp (-(x / t ^ (k+1)))| ≤ S * Real.exp (-(x / t)) := by
    rw [← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm hs1.norm).trans ?_
    refine Summable.tsum_le_tsum (fun k => ?_) hs1.norm (hB1.mul_right _)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 : Real.exp (-(x / t ^ (k+1))) ≤ Real.exp (-(x / t)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left hx0 (pow_pos ht0 _)
      exact pow_le_of_le_one ht0.le ht1.le (by omega)
    have := Real.exp_pos (-(x / t ^ (k+1)))
    nlinarith [abs_cc_le ht0 ht1 (k+1), abs_nonneg (cc t (k+1))]
  have e : Real.exp (-(x / t)) = Real.exp (-(x * (1/t - 1))) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hpos := Real.exp_pos (-x)
  have : S * Real.exp (-(x / t)) < Real.exp (-x) := by
    rw [e, ← mul_assoc]; nlinarith
  have := neg_abs_le (∑' k : ℕ, cc t (k+1) * Real.exp (-(x / t ^ (k+1))))
  linarith

theorem Hh_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : ∀ x, 0 < x → 0 < Hh t x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0, hx0'⟩ := hcon
  set S := {x : ℝ | 0 < x ∧ Hh t x ≤ 0}
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (Hh_large ht0 ht1)
  have hbdd : BddAbove S := ⟨X, fun y hy => by
    by_contra h; push Not at h; have := hX y h.le; linarith [hy.2]⟩
  have hne : S.Nonempty := ⟨x0, hx0, hx0'⟩
  set s := sSup S
  have hx0s : x0 ≤ s := le_csSup hbdd ⟨hx0, hx0'⟩
  have hs0 : 0 < s := lt_of_lt_of_le hx0 hx0s
  have hA : ∀ y, s < y → 0 < Hh t y := by
    intro y hy
    by_contra h; push Not at h
    have : y ≤ s := le_csSup hbdd ⟨hs0.trans hy, h⟩
    linarith
  have hcontAt : ∀ y, 0 < y → ContinuousAt (Hh t) y := fun y hy =>
    (Hh_cont ht0 ht1).continuousAt (Ici_mem_nhds hy)
  have hB : Hh t s ≤ 0 := by
    by_contra h; push Not at h
    have hev := (hcontAt s hs0).eventually (lt_mem_nhds h)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hne (show s - ε < s by linarith)
    have hys : y ≤ s := le_csSup hbdd hyS
    have : dist y s < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hball this
    linarith [hyS.2]
  have hst : s < s / t := by rw [lt_div_iff₀ ht0]; nlinarith
  have hanti : StrictAntiOn (Phi t) (Set.Icc s (s / t)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro y hy
      exact (Phi_deriv ht0 ht1 (hs0.trans_le hy.1)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(Phi_deriv ht0 ht1 (hs0.trans hy.1)).deriv]
      linarith [hA y hy.1]
  have h1 := hanti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
  have h2 := H_eq ht0 ht1 hs0.le
  linarith

end X108W8

namespace X108W8

noncomputable def FF (t z : ℝ) : ℝ := ∑' k : ℕ, cc t k * z ^ k

lemma summ_F {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun k => cc t k * z ^ k) := by
  refine (BB_summable ht0 ht1).of_norm_bounded (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz0 _)]
  have := pow_le_one₀ hz0 hz1 (n := k)
  have := pow_nonneg hz0 k
  nlinarith [abs_cc_le ht0 ht1 k, abs_nonneg (cc t k)]

lemma F_func {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    FF t z = (1 - z) * FF t (t * z) := by
  have htz0 : 0 ≤ t * z := by positivity
  have htz1 : t * z ≤ 1 := by nlinarith
  have s1 := summ_F ht0 ht1 hz0 hz1
  have s2 := summ_F ht0 ht1 htz0 htz1
  have key : FF t z - FF t (t * z) = - z * FF t (t * z) := by
    unfold FF
    rw [← s1.tsum_sub s2]
    have s3 := s1.sub s2
    rw [s3.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, sub_self, zero_add]
    rw [← tsum_mul_left]
    congr 1; funext k
    have := cc_rec ht0 ht1 k
    rw [mul_pow, mul_pow]
    linear_combination z ^ (k+1) * this
  linarith

lemma F_iter {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    FF t t = (∏ i ∈ Finset.range n, (1 - t ^ (i+1))) * FF t (t ^ (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.prod_range_succ, F_func ht0 ht1 (pow_nonneg ht0.le _)
      (pow_le_one₀ ht0.le ht1.le), ← pow_succ']
    ring

lemma F_zero (t : ℝ) : FF t 0 = 1 := by
  unfold FF
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp [cc_zero]

lemma F_cont {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : ContinuousOn (FF t) (Set.Icc 0 1) := by
  apply continuousOn_tsum (u := BB t) (fun k => by fun_prop) (BB_summable ht0 ht1)
  intro k z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1 _)]
  have := pow_le_one₀ hz.1 hz.2 (n := k)
  have := pow_nonneg hz.1 k
  nlinarith [abs_cc_le ht0 ht1 k, abs_nonneg (cc t k)]

theorem euler {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : Phi t 0 = qPochhammerInf t := by
  have hP : Phi t 0 = FF t t := by
    unfold Phi FF; congr 1; funext k; simp [aa_eq]
  rw [hP]
  have hm : Multipliable (fun i : ℕ => 1 - t ^ (i+1)) := by
    have := Real.multipliable_one_add_of_summable (f := fun i : ℕ => -t ^ (i+1))
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one ht0.le ht1)).neg
    simpa [sub_eq_add_neg] using this
  have h1 := hm.tendsto_prod_tprod_nat
  have h2 : Filter.Tendsto (fun n : ℕ => FF t (t ^ (n+1))) Filter.atTop (nhds 1) := by
    have hc := (F_cont ht0 ht1) 0 ⟨le_rfl, zero_le_one⟩
    rw [← F_zero t]
    apply hc.tendsto.comp
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n =>
      ⟨pow_nonneg ht0.le _, pow_le_one₀ ht0.le ht1.le⟩⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1).comp (Filter.tendsto_add_atTop_nat 1)
  have h3 := h1.mul h2
  rw [mul_one] at h3
  have h4 : Filter.Tendsto (fun n : ℕ => (∏ i ∈ Finset.range n, (1 - t ^ (i+1))) * FF t (t ^ (n+1)))
      Filter.atTop (nhds (FF t t)) := by
    simp_rw [← F_iter ht0 ht1]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h4 h3

end X108W8

namespace X108W8

theorem g_nat {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum (fun n : ℕ => Hh t (t ^ (n : ℤ))) (Phi t 0 - Phi t (1 / t)) := by
  have hpos : ∀ d : ℤ, 0 < Hh t (t ^ d) := fun d => Hh_pos ht0 ht1 _ (zpow_pos ht0 d)
  have htne : t ≠ 0 := ht0.ne'
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (hpos n).le)]
  have e : ∀ n : ℕ, Hh t (t ^ (n : ℤ)) = Phi t (t ^ (n+1) / t) - Phi t (t ^ n / t) := by
    intro n
    rw [zpow_natCast, H_eq ht0 ht1 (pow_nonneg ht0.le _), pow_succ, mul_div_assoc,
      div_self htne, mul_one]
  have e2 : ∀ N : ℕ, ∑ i ∈ Finset.range N, Hh t (t ^ (i : ℤ)) = Phi t (t ^ N / t) - Phi t (1 / t) := by
    intro N
    rw [Finset.sum_congr rfl (fun n _ => e n), Finset.sum_range_sub (fun n => Phi t (t ^ n / t))]
    simp only [pow_zero]
  simp only [e2]
  apply Filter.Tendsto.sub_const
  have hc := (Phi_cont ht0 ht1) 0 (Set.mem_Ici.2 le_rfl)
  apply hc.tendsto.comp
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => Set.mem_Ici.2 (by positivity)⟩
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1).div_const t)
  rw [zero_div] at this; exact this

theorem g_neg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum (fun n : ℕ => Hh t (t ^ (-((n : ℤ) + 1)))) (Phi t (1 / t)) := by
  have hpos : ∀ d : ℤ, 0 < Hh t (t ^ d) := fun d => Hh_pos ht0 ht1 _ (zpow_pos ht0 d)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (hpos _).le)]
  have e : ∀ n : ℕ, Hh t (t ^ (-((n : ℤ) + 1))) =
      Phi t (t⁻¹ ^ (n+1)) - Phi t (t⁻¹ ^ (n+1+1)) := by
    intro n
    have h1 : t ^ (-((n : ℤ) + 1)) = t⁻¹ ^ (n+1) := by
      rw [zpow_neg, inv_pow]; norm_cast
    rw [h1, H_eq ht0 ht1 (by positivity), pow_succ t⁻¹ (n+1), div_eq_mul_inv]
  have e2 : ∀ N : ℕ, ∑ i ∈ Finset.range N, Hh t (t ^ (-((i : ℤ) + 1))) =
      Phi t (1 / t) - Phi t (t⁻¹ ^ (N+1)) := by
    intro N
    rw [Finset.sum_congr rfl (fun n _ => e n),
      Finset.sum_range_sub' (fun n => Phi t (t⁻¹ ^ (n+1)))]
    simp
  simp only [e2]
  have : Phi t (1 / t) = Phi t (1 / t) - 0 := by simp
  conv => rhs; rw [this]
  apply Filter.Tendsto.const_sub
  apply (Phi_tendsto_atTop ht0 ht1).comp
  exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ ht0 |>.2 ht1)).comp
    (Filter.tendsto_add_atTop_nat 1)

theorem g_hasSum {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum (fun d : ℤ => Hh t (t ^ d)) (Phi t 0) := by
  have := HasSum.of_nat_of_neg_add_one (f := fun d : ℤ => Hh t (t ^ d)) (g_nat ht0 ht1) (g_neg ht0 ht1)
  rwa [sub_add_cancel] at this

theorem final : ∀ t : ℝ, 0 < t → t < 1 →
    (∀ d : ℤ, Summable (term t d)) ∧ (∀ d : ℤ, 0 < f t d) ∧ HasSum (f t) 1 := by
  intro t ht0 ht1
  have hterm : ∀ d : ℤ, term t d = fun k => cc t k * Real.exp (-(t ^ d / t ^ k)) := by
    intro d; funext k
    unfold term cc
    rw [zpow_sub₀ ht0.ne', zpow_natCast]
  have hf : ∀ d : ℤ, f t d = 1 / qPochhammerInf t * Hh t (t ^ d) := by
    intro d; unfold f; rw [hterm d]; rfl
  have hg := g_hasSum ht0 ht1
  rw [euler ht0 ht1] at hg
  have hpos : ∀ d : ℤ, 0 < Hh t (t ^ d) := fun d => Hh_pos ht0 ht1 _ (zpow_pos ht0 d)
  have hP : 0 < qPochhammerInf t :=
    lt_of_lt_of_le (hpos 0) (le_hasSum hg 0 (fun j _ => (hpos j).le))
  refine ⟨fun d => ?_, fun d => ?_, ?_⟩
  · rw [hterm d]; exact summ_cc ht0 ht1 (zpow_pos ht0 d).le
  · rw [hf d]; exact mul_pos (by positivity) (hpos d)
  · have := hg.mul_left (1 / qPochhammerInf t)
    rw [one_div_mul_cancel hP.ne'] at this
    have e : f t = fun d => 1 / qPochhammerInf t * Hh t (t ^ d) := funext hf
    rw [e]; exact this

end X108W8

theorem OMA.solution : type_of% @OMA.S_mo_419965.main := X108W8.final
