import OMAStatements.S_arxiv_2005_09989

/-!
The two solutions agree at the terminal time. At earlier times the
second has a linear tail in the direction of the allowed impulses.
The impulse obstacle is active on the intermediate plateau. The drift
is chosen so that the transport equation holds on the remaining tail.
-/

open Set Filter
open scoped Topology NNReal ENNReal
open OMA.S_arxiv_2005_09989

namespace ImpulseControlCounterexample

noncomputable section

private def T : ℝ := 1 / 8

private def ramp (w : ℝ) : ℝ := min 1 (max 0 (w - 2))
private def profile (w : ℝ) : ℝ := 1 - 3 * ramp w ^ 2 + 2 * ramp w ^ 3
private def slope (w : ℝ) : ℝ := 6 * ramp w * (1 - ramp w)

private theorem ramp_bounds (w : ℝ) : 0 ≤ ramp w ∧ ramp w ≤ 1 := by
  unfold ramp
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem profile_bounds (w : ℝ) : 0 ≤ profile w ∧ profile w ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := ramp_bounds w
  unfold profile
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1-ramp w)) (show 0 ≤ 1+2*ramp w by linarith)]
  · nlinarith [mul_nonneg (sq_nonneg (ramp w)) (show 0 ≤ 3-2*ramp w by linarith)]

private theorem slope_nonneg (w : ℝ) : 0 ≤ slope w := by
  obtain ⟨h₁, h₂⟩ := ramp_bounds w
  exact mul_nonneg (mul_nonneg (by norm_num) h₁) (sub_nonneg.mpr h₂)

private theorem slope_bound (w : ℝ) : slope w ≤ 6 := by
  obtain ⟨h₁, h₂⟩ := ramp_bounds w
  unfold slope
  nlinarith [sq_nonneg (ramp w)]

private theorem profile_left {w : ℝ} (h : w ≤ 2) : profile w = 1 := by
  simp [profile, ramp, max_eq_left (show w - 2 ≤ 0 by linarith)]

private theorem profile_right {w : ℝ} (h : 3 ≤ w) : profile w = 0 := by
  norm_num [profile, ramp, max_eq_right (show 0 ≤ w - 2 by linarith),
    min_eq_left (show 1 ≤ w - 2 by linarith)]

private theorem slope_zero_of_left {w : ℝ} (h : w ≤ 2) : slope w = 0 := by
  simp [slope, ramp, max_eq_left (show w - 2 ≤ 0 by linarith)]

private theorem slope_zero_of_right {w : ℝ} (h : 3 ≤ w) : slope w = 0 := by
  simp [slope, ramp, max_eq_right (show 0 ≤ w - 2 by linarith),
    min_eq_left (show 1 ≤ w - 2 by linarith)]

private theorem ramp_lip : LipschitzWith 1 ramp := by
  have hl : LipschitzWith 1 (fun x : ℝ => x - 2) := by
    simpa using LipschitzWith.id.sub (LipschitzWith.const (2 : ℝ))
  change LipschitzWith 1 (fun w : ℝ => min 1 (max 0 (w-2)))
  simpa using (LipschitzWith.const (1:ℝ)).min ((LipschitzWith.const (0:ℝ)).max hl)

private theorem slope_lip (x y : ℝ) : |slope x - slope y| ≤ 6 * |x-y| := by
  have h := ramp_lip.dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  obtain ⟨hx₀, hx₁⟩ := ramp_bounds x
  obtain ⟨hy₀, hy₁⟩ := ramp_bounds y
  rw [show slope x - slope y = 6 * (ramp x - ramp y) * (1-ramp x-ramp y) by
    unfold slope; ring, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  have hb : |1-ramp x-ramp y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ 6 * |ramp x-ramp y| * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by linarith

private def tailFactor (s y : ℝ) : ℝ := slope (s*y) / (1 + s * slope (s*y))

private theorem factor_nonneg {s : ℝ} (hs : 0 ≤ s) (y : ℝ) : 0 ≤ tailFactor s y :=
  div_nonneg (slope_nonneg _) (by linarith [mul_nonneg hs (slope_nonneg (s*y))])

private theorem factor_le {s : ℝ} (hs : 0 ≤ s) (y : ℝ) : tailFactor s y ≤ 6 := by
  have hh := mul_nonneg hs (slope_nonneg (s*y))
  unfold tailFactor
  apply (div_le_iff₀ (by linarith)).2
  linarith [slope_bound (s*y)]

private theorem factor_lip {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    |tailFactor s x - tailFactor s y| ≤ (6*s) * |x-y| := by
  have hx := mul_nonneg hs (slope_nonneg (s*x))
  have hy := mul_nonneg hs (slope_nonneg (s*y))
  have hpos : 0 < (1+s*slope (s*x))*(1+s*slope (s*y)) :=
    mul_pos (by linarith) (by linarith)
  have heq :
      tailFactor s x - tailFactor s y =
        (slope (s*x)-slope (s*y))/((1+s*slope (s*x))*(1+s*slope (s*y))) := by
    unfold tailFactor
    have hx' : 1+s*slope (s*x) ≠ 0 := ne_of_gt (by linarith)
    have hy' : 1+s*slope (s*y) ≠ 0 := ne_of_gt (by linarith)
    field_simp [hx',hy']
    ring
  rw [heq, abs_div, abs_of_pos hpos]
  have hb : 1 ≤ (1+s*slope (s*x))*(1+s*slope (s*y)) := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  calc
    _ ≤ |slope (s*x)-slope (s*y)| := div_le_self (abs_nonneg _) hb
    _ ≤ 6 * |s*x - s*y| := slope_lip _ _
    _ = _ := by rw [← mul_sub, abs_mul, abs_of_nonneg hs]; ring

private theorem correction_lip {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ T) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(x-1)*tailFactor s x - (y-1)*tailFactor s y| ≤ 30*|x-y| := by
  wlog hne : tailFactor s x ≠ 0 generalizing x y
  · by_cases he : tailFactor s y = 0
    · simp [not_ne_iff.mp hne, he]
    · simpa [abs_sub_comm] using this hy hx he
  have hlt : s*x < 3 := by
    by_contra! h
    simp [tailFactor, slope_zero_of_right h] at hne
  have hsT : s ≤ 1 := by unfold T at hs₁; linarith
  have hbound : s * |x - 1| ≤ 4 := by
    rw [← abs_of_nonneg hs.le, ← abs_mul, abs_le]
    rw [mul_sub, mul_one]
    constructor <;> nlinarith [mul_nonneg hs.le hx]
  have hfac : |tailFactor s y| ≤ 6 := by
    rw [abs_of_nonneg (factor_nonneg hs.le _)]
    exact factor_le hs.le _
  rw [show (x-1)*tailFactor s x - (y-1)*tailFactor s y =
    (x-1)*(tailFactor s x-tailFactor s y)+(x-y)*tailFactor s y by ring]
  calc
    _ ≤ |(x-1)*(tailFactor s x-tailFactor s y)| + |(x-y)*tailFactor s y| := abs_add_le _ _
    _ ≤ |x-1| * ((6*s)*|x-y|) + |x-y| * 6 := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (factor_lip hs.le _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hfac (abs_nonneg _))
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_right hbound (show 0 ≤ 6*|x-y| by positivity)
      nlinarith

private def y (x : ℝ) : ℝ := max 0 (x-1)
private def τ (t : ℝ) : ℝ := T-t
private def R (t : ℝ) : ℝ := (τ t)⁻¹
private def C (t : ℝ) : ℝ := 3 - Real.log (8 * τ t)

private def drift (a : ℝ × ℝ) : ℝ :=
  if a.1 < T then
    min (y a.2) (R a.1) + (y a.2-1)*tailFactor (τ a.1) (y a.2)
  else y a.2

private def terminal (x : ℝ) : ℝ := 3 * max 0 (1-x)
private def traceCost (x : ℝ) : ℝ := min (max 0 (2-x)) (terminal x)

private def P : Data ℝ where
  T := T
  D := Ioi 0
  K := Ici 0
  f := drift
  g := fun _ => 1
  h := terminal
  cost := fun _ _ r => 1+r

private def ordinary (a : ℝ × ℝ) : ℝ := τ a.1 + traceCost a.2
private def fromInfinity (a : ℝ × ℝ) : ℝ :=
  if a.1 < T then
    τ a.1 + min (traceCost a.2) (C a.1 + profile (τ a.1*y a.2) - a.2)
  else ordinary a


private theorem y_lip : LipschitzWith 1 y := by
  have hl : LipschitzWith 1 (fun x : ℝ => x - 1) := by
    simpa using LipschitzWith.id.sub (LipschitzWith.const (1 : ℝ))
  change LipschitzWith 1 (fun x : ℝ => max 0 (x-1))
  simpa using (LipschitzWith.const (0:ℝ)).max hl

private theorem y_nonneg (x : ℝ) : 0 ≤ y x := le_max_left _ _
private theorem y_zero {x : ℝ} (hx : x ≤ 1) : y x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)
private theorem y_of_ge {x : ℝ} (hx : 1 ≤ x) : y x = x-1 :=
  max_eq_right (sub_nonneg.mpr hx)

private theorem R_pos {t : ℝ} (ht : t < T) : 0 < R t :=
  inv_pos.mpr (sub_pos.mpr ht)

private theorem drift_small {t x : ℝ} (hx : x ≤ 1) : drift (t,x) = 0 := by
  by_cases ht : t < T
  · simp [drift, ht, y_zero hx, tailFactor, slope_zero_of_left (by norm_num : (0:ℝ) ≤ 2),
      min_eq_left (R_pos ht).le]
  · simp [drift, ht, y_zero hx]

private theorem drift_lip {t : ℝ} (ht₀ : 0 ≤ t) (x z : ℝ) :
    |drift (t,x)-drift (t,z)| ≤ 31*|x-z| := by
  have hy := y_lip.dist_le_mul x z
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hy
  by_cases ht : t < T
  · simp only [drift, ht, if_true]
    have hmin : |min (y x) (R t) - min (y z) (R t)| ≤ |y x-y z| := by
      simpa [Real.dist_eq] using
        (LipschitzWith.id.min (LipschitzWith.const (R t))).dist_le_mul (y x) (y z)
    have hc := correction_lip (s := τ t) (sub_pos.mpr ht) (sub_le_self T ht₀)
      (y_nonneg x) (y_nonneg z)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)
  · simp only [drift, ht, if_false]
    linarith [abs_nonneg (x-z)]

private theorem drift_cont : Continuous drift := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  have hy : Continuous y := y_lip.continuous
  by_cases ht : t < T
  · apply ContinuousAt.congr (f := fun a : ℝ × ℝ =>
      min (y a.2) (R a.1) + (y a.2-1)*tailFactor (τ a.1) (y a.2))
    · unfold tailFactor
      have hR : ContinuousAt (fun a : ℝ × ℝ => R a.1) (t,x) := by
        apply ContinuousAt.inv₀
        · unfold τ; fun_prop
        · exact ne_of_gt (sub_pos.mpr ht)
      have hb : ContinuousAt (fun a : ℝ × ℝ => slope (τ a.1*y a.2)) (t,x) := by
        unfold slope ramp τ
        fun_prop
      have : ContinuousAt (fun a : ℝ × ℝ =>
          slope (τ a.1*y a.2)/(1+τ a.1*slope (τ a.1*y a.2))) (t,x) := by
        apply hb.div
        · unfold τ; fun_prop
        · exact ne_of_gt (by
            change 0 < 1+τ t*slope (τ t*y x)
            have hs : 0 ≤ τ t := sub_nonneg.mpr ht.le
            linarith [mul_nonneg hs (slope_nonneg (τ t*y x))])
      exact ((hy.continuousAt.comp continuousAt_snd).min hR).add
        (((hy.continuousAt.comp continuousAt_snd).sub continuousAt_const).mul this)
    · filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (t,x)).eventually
        (gt_mem_nhds ht)] with a ha
      exact (if_pos ha).symm
  · apply ContinuousAt.congr (f := fun a : ℝ × ℝ => y a.2)
      (hy.continuousAt.comp continuousAt_snd)
    have hl : τ t*y x < 1 := by
      have hnon : τ t ≤ 0 := sub_nonpos.mpr (le_of_not_gt ht)
      linarith [mul_nonpos_of_nonpos_of_nonneg hnon (y_nonneg x)]
    have hcont : ContinuousAt (fun a : ℝ × ℝ => τ a.1*y a.2) (t,x) := by unfold τ; fun_prop
    filter_upwards [hcont.eventually (gt_mem_nhds hl)] with a ha
    by_cases h : a.1 < T
    · have hτ := sub_pos.mpr h
      have hmin : y a.2 ≤ R a.1 := by
        rw [R, ← one_div]
        apply (le_div_iff₀ hτ).2
        simpa [τ, mul_comm] using ha.le
      simp [drift, h, min_eq_left hmin, tailFactor, slope_zero_of_left (ha.le.trans (by norm_num))]
    · simp [drift,h]

private theorem terminal_lip : LipschitzWith 3 terminal := by
  unfold terminal
  have h := (LipschitzWith.const (0:ℝ)).max
    ((LipschitzWith.const (1:ℝ)).sub LipschitzWith.id)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hh := h.dist_le_mul x y
  simp [Real.dist_eq] at hh
  simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  linarith

private theorem trace_zero {x : ℝ} (hx : 1 ≤ x) : traceCost x = 0 := by
  simp [traceCost, terminal, max_eq_left (sub_nonpos.mpr hx)]

private theorem trace_nonneg (x : ℝ) : 0 ≤ traceCost x :=
  le_min (le_max_left _ _) (mul_nonneg (by norm_num) (le_max_left _ _))

private theorem trace_lower (x : ℝ) : 1 ≤ traceCost x + x := by
  by_cases h : x ≤ 1
  · have h₁ : 0 ≤ 2-x := by linarith
    have h₂ : 0 ≤ 1-x := by linarith
    simp only [traceCost, terminal, max_eq_right h₁, max_eq_right h₂]
    rw [← min_add_add_right]
    apply le_min <;> linarith
  · rw [trace_zero (by linarith), zero_add]
    linarith

private theorem trace_upper {x : ℝ} (hx : x ≤ 1) : traceCost x + x ≤ 2 := by
  have h : traceCost x ≤ 2-x := by
    unfold traceCost
    rw [max_eq_right (by linarith : 0 ≤ 2-x)]
    exact min_le_left _ _
  linarith

private theorem implicit_scale {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < T) :
    3 ≤ C t ∧ C t ≤ R t := by
  have hτ : 0 < τ t := sub_pos.mpr ht
  have hτ₁ : τ t ≤ 1/8 := by unfold τ T; linarith
  have hlog := Real.log_nonpos (by positivity : 0 ≤ 8*τ t) (by linarith : 8*τ t ≤ 1)
  have hinv : 0 < (8*τ t)⁻¹ := inv_pos.mpr (by positivity)
  have hbound := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hbound
  have heq : (8*τ t)⁻¹ = R t / 8 := by rw [mul_inv, R, div_eq_mul_inv, mul_comm]
  rw [heq] at hbound
  have hR : 8 ≤ R t := by
    rw [R, ← one_div]
    exact (le_div_iff₀ hτ).2 (by linarith)
  unfold C
  constructor <;> linarith


private theorem data_admissible : Admissible P := by
  refine ⟨by norm_num [P,T], isOpen_Ioi, convex_Ioi _, ⟨1, by norm_num [P]⟩,
    ?_, isClosed_Ici, convex_Ici _, by norm_num [P], ?_, Or.inr ?_, ?_,
    drift_cont.continuousOn, continuous_const.continuousOn, terminal_lip.continuous,
    ?_, ?_, ?_⟩
  · intro h
    have : (0:ℝ) ∈ P.D := h.symm ▸ mem_univ _
    change 0 < (0:ℝ) at this
    exact lt_irrefl 0 this
  · intro r hr x hx
    exact mul_nonneg hr.le hx
  · intro r hr x hx
    exact mul_pos hr hx
  · intro x
    refine ⟨max 0 (1-x), by change 0 ≤ max 0 (1-x); exact le_max_left _ _, ?_⟩
    have h := le_max_right 0 (1-x)
    change 0 < x + max 0 (1-x)
    linarith
  · change ContinuousOn (fun a : ℝ×ℝ×ℝ => 1+a.2.2) _
    fun_prop
  · intro x hx
    have hx' : x ≤ 0 := le_of_not_gt hx
    refine ⟨1-x, by change 0 ≤ 1-x; linarith, ?_, ?_⟩
    · change 0 < x + (1-x)
      linarith
    · change terminal (x+(1-x))+(1+(1-x)) < terminal x
      rw [show x+(1-x)=1 by ring]
      simp [terminal, max_eq_right (show 0 ≤ 1-x by linarith)]
      linarith
  · refine ⟨40,1,1,1,1,1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, fun _ => 1, fun _ => 1,
      continuous_const.continuousOn, continuous_const.continuousOn,
      fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
      fun _ _ => ⟨zero_lt_one,zero_lt_one⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      norm_num [P, drift_small (by norm_num : (0:ℝ) ≤ 1)]
    · intro t ht x z
      change ‖drift (t,x)-drift (t,z)‖ ≤ 40*‖x-z‖
      simp only [Real.norm_eq_abs]
      exact (drift_lip ht.1 x z).trans (by linarith [abs_nonneg (x-z)])
    · intro t _ x
      have hsq : 0 ≤ x^2 := sq_nonneg x
      have hle : 1-x ≤ 2*(1+x^2) := by nlinarith [sq_nonneg (x+1)]
      have hm : max 0 (1-x) ≤ 2*(1+x^2) := max_le (by positivity) hle
      have hterm : 3*max 0 (1-x) ≤ 40*(1+x^2) := by linarith
      change 0 ≤ (1:ℝ) ∧ 1 ≤ 40*(1+‖x‖^((1:ℝ)+1)) ∧
        0 ≤ 3*max 0 (1-x) ∧ 3*max 0 (1-x) ≤ 40*(1+‖x‖^((1:ℝ)+1))
      norm_num [show (1:ℝ)+1=2 by norm_num, Real.rpow_two, Real.norm_eq_abs]
      exact ⟨by linarith,hterm⟩
    · intro t _ x z
      have hh := terminal_lip.dist_le_mul x z
      simp only [Real.dist_eq, NNReal.coe_ofNat] at hh
      simp only [P, sub_self, abs_zero, Real.rpow_one, Real.norm_eq_abs]
      have hM : 0 ≤ max |x| |z| := le_trans (abs_nonneg x) (le_max_left _ _)
      have hD := abs_nonneg (x-z)
      constructor
      · positivity
      · nlinarith [mul_nonneg hM hD]
    · intro t _ x r hr
      change 1+1*‖r‖^(1:ℝ) ≤ 1+r ∧ 1+r ≤ 40+1*‖r‖^(1:ℝ)
      have hr' : 0 ≤ r := hr
      simp [Real.norm_eq_abs, abs_of_nonneg hr']
    · intro t _ x z r hr
      simp only [P, sub_self, abs_zero, Real.norm_eq_abs, Real.rpow_one]
      positivity
    · intro t _ x r s hr hs
      simp only [P]
      have he : 1+r+(1+s)=1+s+(1+r) := by ring
      rw [he,min_self]
      linarith
    · intro t _ t' _ _ x r hr
      simp only [P, le_refl, and_true]
      linarith [abs_nonneg (t-t')]

private theorem terminal_minimum (x : ℝ) : IsLeast (terminalCosts P x) (traceCost x) := by
  have hclosure : closure P.D = Ici (0:ℝ) := by simp [P,closure_Ioi]
  constructor
  · by_cases hx : x ≤ 1
    · have hcap : traceCost x = min (2-x) (terminal x) := by
        simp [traceCost, max_eq_right (show 0 ≤ 2-x by linarith)]
      by_cases h : 2-x ≤ terminal x
      · left
        refine ⟨1-x, ⟨by change 0 ≤ 1-x; linarith, ?_⟩, ?_⟩
        · rw [hclosure]
          change 0 ≤ x+(1-x)
          linarith
        · change terminal (x+(1-x))+(1+(1-x))=traceCost x
          rw [show x+(1-x)=1 by ring, hcap, min_eq_left h]
          norm_num [terminal]
          ring
      · right
        have hx₀ : 0 ≤ x := by
          contrapose! h
          simp only [terminal,max_eq_right (show 0 ≤ 1-x by linarith)]
          linarith
        exact ⟨hclosure.symm ▸ hx₀, hcap.trans (min_eq_right (le_of_not_ge h))⟩
    · right
      exact ⟨hclosure.symm ▸ (show 0≤x by linarith), by
        rw [trace_zero (by linarith)]
        simp [P,terminal,max_eq_left (show 1-x≤0 by linarith)]⟩
  · rintro v (⟨r, ⟨hr, hx⟩, rfl⟩ | ⟨hx,rfl⟩)
    · change traceCost x ≤ terminal (x+r)+(1+r)
      have hr₀ : 0 ≤ r := hr
      by_cases h : x ≤ 1
      · have htrace := trace_upper h
        by_cases hz : x+r ≤ 1
        · simp only [terminal, max_eq_right (show 0≤1-(x+r) by linarith)]
          linarith
        · simp [terminal, max_eq_left (show 1-(x+r)≤0 by linarith)]
          linarith
      · rw [trace_zero (by linarith)]
        unfold terminal
        positivity
    · exact min_le_right _ _


private theorem fake_formula {t x : ℝ} (ht : t < T) :
    fromInfinity (t,x) =
      τ t + min (traceCost x) (C t + profile (τ t*y x) - x) := if_pos ht

private theorem fake_small {t x : ℝ} (ht₀ : 0 ≤ t) (ht : t < T) (hx : x ≤ 1) :
    fromInfinity (t,x) = ordinary (t,x) := by
  rw [fake_formula ht]
  have hc := (implicit_scale ht₀ ht).1
  rw [min_eq_left (by linarith [trace_upper hx, (profile_bounds (τ t*y x)).1])]
  rfl

private theorem ordinary_impulse (t x : ℝ) :
    IsLeast (impulseCosts P ordinary (t,x)) (τ t + 1 - x + max 1 x) := by
  constructor
  · refine ⟨max 1 x - x, by change 0 ≤ max 1 x-x; exact sub_nonneg.mpr (le_max_right _ _), ?_⟩
    change τ t + traceCost (x + (max 1 x - x)) + (1 + (max 1 x - x)) = _
    rw [show x + (max 1 x - x) = max 1 x by ring, trace_zero (le_max_left _ _)]
    ring
  · rintro v ⟨a, ha, rfl⟩
    have ha' : 0 ≤ a := ha
    have h₁ := trace_nonneg (x+a)
    have h₂ := trace_lower (x+a)
    change _ ≤ τ t + traceCost (x+a) + (1+a)
    rcases le_or_gt x 1 with hx | hx
    · rw [max_eq_left hx]
      linarith
    · rw [max_eq_right hx.le]
      linarith

private theorem ordinary_obstacle (t x : ℝ) :
    0 ≤ sInf (impulseCosts P ordinary (t,x)) - ordinary (t,x) := by
  rw [(ordinary_impulse t x).csInf_eq]
  change 0 ≤ τ t + 1 - x + max 1 x - (τ t + traceCost x)
  by_cases hx : x ≤ 1
  · rw [max_eq_left hx]
    linarith [trace_upper hx]
  · rw [max_eq_right (le_of_not_ge hx), trace_zero (le_of_not_ge hx)]
    linarith

private theorem fake_impulse_small {t x : ℝ} (ht₀ : 0 ≤ t) (ht : t < T) (hx : x ≤ 1) :
    IsLeast (impulseCosts P fromInfinity (t,x)) (τ t + 2 - x) := by
  constructor
  · refine ⟨1-x, sub_nonneg.mpr hx, ?_⟩
    change fromInfinity (t,x+(1-x)) + (1+(1-x)) = _
    rw [show x+(1-x)=1 by ring, fake_small ht₀ ht le_rfl]
    simp [ordinary, trace_zero (le_rfl : (1:ℝ) ≤ 1)]
    ring
  · rintro v ⟨a, ha, rfl⟩
    change _ ≤ fromInfinity (t,x+a)+(1+a)
    rw [fake_formula ht]
    rw [show τ t + min (traceCost (x+a)) (C t+profile (τ t*y (x+a))-(x+a)) + (1+a) =
      min (τ t + traceCost (x+a) + (1+a))
        (τ t + (C t+profile (τ t*y (x+a))-(x+a)) + (1+a)) by
      rcases le_total (traceCost (x+a)) (C t+profile (τ t*y (x+a))-(x+a)) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]]
    rw [le_min_iff]
    exact ⟨by linarith [trace_lower (x+a)],
      by linarith [(implicit_scale ht₀ ht).1, (profile_bounds (τ t*y (x+a))).1]⟩

private theorem fake_impulse_large {t x : ℝ} (ht₀ : 0 ≤ t) (ht : t < T) (hx : 1 < x) :
    IsLeast (impulseCosts P fromInfinity (t,x)) (τ t + 1 - x + min x (C t)) := by
  have hc := (implicit_scale ht₀ ht).1
  have hτ : 0 < τ t := sub_pos.mpr ht
  constructor
  · by_cases h : x ≤ C t
    · refine ⟨0, by norm_num [P], ?_⟩
      change fromInfinity (t,x+0)+(1+0) = _
      rw [add_zero, add_zero, fake_formula ht, trace_zero hx.le, min_eq_left h,
        min_eq_left (by linarith [(profile_bounds (τ t*y x)).1])]
      ring
    · let z := max x (1+3*R t)
      refine ⟨z-x, by change 0 ≤ z-x; exact sub_nonneg.mpr (le_max_left _ _), ?_⟩
      change fromInfinity (t,x+(z-x))+(1+(z-x)) = _
      have hz : x ≤ z := le_max_left _ _
      have hR : 1+3*R t ≤ z := le_max_right _ _
      have htR : τ t * R t = 1 := mul_inv_cancel₀ hτ.ne'
      have hlarge : 3 ≤ τ t * y z := by
        rw [y_of_ge (hx.le.trans hz)]
        nlinarith [mul_le_mul_of_nonneg_left hR hτ.le]
      rw [show x+(z-x)=z by ring, fake_formula ht, trace_zero (hx.le.trans hz),
        profile_right hlarge, add_zero, min_eq_right (by linarith),
        min_eq_right (le_of_not_ge h)]
      ring
  · rintro v ⟨a, ha, rfl⟩
    have ha' : 0 ≤ a := ha
    have hx' : 1 ≤ x+a := by linarith
    change _ ≤ fromInfinity (t,x+a)+(1+a)
    rw [fake_formula ht, trace_zero hx']
    have h₁ := min_le_left x (C t)
    have h₂ := min_le_right x (C t)
    have h₃ := (profile_bounds (τ t*y (x+a))).1
    rcases le_total 0 (C t+profile (τ t*y (x+a))-(x+a)) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith

private theorem fake_obstacle {t x : ℝ} (ht₀ : 0 ≤ t) (ht : t < T) :
    0 ≤ sInf (impulseCosts P fromInfinity (t,x)) - fromInfinity (t,x) := by
  by_cases hx : x ≤ 1
  · rw [(fake_impulse_small ht₀ ht hx).csInf_eq, fake_small ht₀ ht hx]
    change 0 ≤ τ t+2-x-(τ t+traceCost x)
    linarith [trace_upper hx]
  · have hx' : 1 < x := lt_of_not_ge hx
    rw [(fake_impulse_large ht₀ ht hx').csInf_eq, fake_formula ht, trace_zero hx'.le]
    by_cases hc : x ≤ C t
    · rw [min_eq_left hc]
      linarith [min_le_left 0 (C t+profile (τ t*y x)-x)]
    · rw [min_eq_right (le_of_not_ge hc)]
      linarith [min_le_right 0 (C t+profile (τ t*y x)-x), (profile_bounds (τ t*y x)).2]

private theorem fake_active {t x : ℝ} (ht₀ : 0 ≤ t) (ht : t < T) (hx : 1 < x)
    (hφ : profile (τ t*y x) = 1) (hmin : C t+1-x ≤ 0) :
    sInf (impulseCosts P fromInfinity (t,x)) - fromInfinity (t,x) = 0 := by
  rw [(fake_impulse_large ht₀ ht hx).csInf_eq, fake_formula ht, trace_zero hx.le, hφ,
    min_eq_right hmin, min_eq_right (by linarith : C t ≤ x)]
  ring

private def cubic (w : ℝ) : ℝ := 1 - 3*(w-2)^2 + 2*(w-2)^3

private theorem cubic_eq {w : ℝ} (hw : w ∈ Icc (2:ℝ) 3) : profile w = cubic w := by
  simp [profile, cubic, ramp, max_eq_right (show 0 ≤ w-2 by linarith [hw.1]),
    min_eq_right (show w-2 ≤ 1 by linarith [hw.2])]

private theorem cubic_deriv (w : ℝ) :
    HasDerivAt cubic (-6*(w-2)+6*(w-2)^2) w := by
  have h := (hasDerivAt_id w).sub_const (2:ℝ)
  have H := ((hasDerivAt_const w (1:ℝ)).sub ((h.pow 2).const_mul 3)).add ((h.pow 3).const_mul 2)
  apply H.congr_of_eventuallyEq (Eventually.of_forall fun z => by rfl) |>.congr_deriv
  norm_num
  ring

private theorem profile_deriv (w : ℝ) : HasDerivAt profile (-slope w) w := by
  have hmid : ∀ w ∈ Icc (2:ℝ) 3, HasDerivWithinAt profile (-slope w) (Icc 2 3) w := by
    intro v hv
    have hs : -slope v = -6*(v-2)+6*(v-2)^2 := by
      simp [slope,ramp,max_eq_right (show 0 ≤ v-2 by linarith [hv.1]),
        min_eq_right (show v-2 ≤ 1 by linarith [hv.2])]
      ring
    rw [hs]
    exact (cubic_deriv v).hasDerivWithinAt.congr (fun x hx => cubic_eq hx) (cubic_eq hv)
  have hl : ∀ w ≤ 2, HasDerivWithinAt profile (-slope w) (Iic 2) w := by
    intro v hv
    rw [slope_zero_of_left hv, neg_zero]
    exact (hasDerivAt_const v (1:ℝ)).hasDerivWithinAt.congr
      (fun x hx => profile_left hx) (profile_left hv)
  have hr : ∀ w ≥ 3, HasDerivWithinAt profile (-slope w) (Ici 3) w := by
    intro v hv
    rw [slope_zero_of_right hv, neg_zero]
    exact (hasDerivAt_const v (0:ℝ)).hasDerivWithinAt.congr
      (fun x hx => profile_right hx) (profile_right hv)
  have hm (s : Set ℝ) (hs : s ∈ 𝓝 w)
      (h : HasDerivWithinAt profile (-slope w) s w) : HasDerivAt profile (-slope w) w :=
    h.hasDerivAt hs
  rcases lt_trichotomy w 2 with h | rfl | h
  · exact hm _ (Iic_mem_nhds h) (hl _ h.le)
  · have h := (hl 2 le_rfl).union (hmid 2 (by norm_num))
    exact hm _ (mem_of_superset (Iic_mem_nhds (show (2:ℝ)<3 by norm_num)) (by
      intro x hx
      by_cases h : x ≤ 2
      · exact Or.inl h
      · exact Or.inr ⟨le_of_not_ge h, hx⟩)) h
  · rcases lt_trichotomy w 3 with h' | rfl | h'
    · exact hm _ (Icc_mem_nhds h h') (hmid _ ⟨h.le,h'.le⟩)
    · have hd := (hmid 3 (by norm_num)).union (hr 3 le_rfl)
      exact hm _ (mem_of_superset (Ici_mem_nhds (show (2:ℝ)<3 by norm_num)) (by
        intro x hx
        by_cases h : 3 ≤ x
        · exact Or.inr h
        · exact Or.inl ⟨hx,le_of_not_ge h⟩)) hd
    · exact hm _ (Ici_mem_nhds h') (hr _ h'.le)

private theorem scale_deriv {t : ℝ} (ht : t < T) : HasDerivAt C (R t) t := by
  have hτ : HasDerivAt τ (-1) t := by
    have H := (hasDerivAt_const t T).sub (hasDerivAt_id t)
    exact (H.congr_of_eventuallyEq (Eventually.of_forall fun z => by rfl)).congr_deriv (by norm_num)
  have hh := (hτ.const_mul 8).log (show 8*τ t ≠ 0 by exact ne_of_gt (by
    have hs : 0 < τ t := sub_pos.mpr ht
    positivity))
  have H := (hasDerivAt_const t (3:ℝ)).sub hh
  apply (H.congr_of_eventuallyEq (Eventually.of_forall fun z => by rfl)).congr_deriv
  field_simp [ne_of_gt (show 0 < τ t from sub_pos.mpr ht)]
  have he : τ t * R t = 1 := mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr ht))
  simpa using he.symm

private def ray (t x b h : ℝ) : ℝ × ℝ := (t+h,x+h*b)
private def tailBranch (a : ℝ × ℝ) : ℝ :=
  τ a.1 + (C a.1 + profile (τ a.1*y a.2) - a.2)

private theorem ordinary_along (t x : ℝ) :
    HasDerivAt (ordinary ∘ ray t x (drift (t,x))) (-1) 0 := by
  let b := drift (t,x)
  have he : (ordinary ∘ ray t x b) =ᶠ[𝓝 (0:ℝ)] (fun h => τ (t+h) + traceCost x) := by
    by_cases hx : x ≤ 1
    · exact Eventually.of_forall (fun h => by simp [ordinary,ray,b,drift_small hx])
    · have hc : ContinuousAt (fun h : ℝ => x+h*b) 0 := by fun_prop
      filter_upwards [hc.eventually (p := fun v => 1 < v) (by simpa using lt_mem_nhds (lt_of_not_ge hx))] with h hh
      simp [ordinary,ray,trace_zero hh.le,trace_zero (le_of_not_ge hx)]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have h := (hasDerivAt_const (0:ℝ) T).sub ((hasDerivAt_id 0).const_add t)
  simpa [τ] using h.add_const (traceCost x)

private def excess (t x : ℝ) : ℝ :=
  R t - drift (t,x) - slope (τ t*y x) * (-y x + τ t*drift (t,x))

private theorem tail_along {t x : ℝ} (ht : t < T) :
    HasDerivAt (tailBranch ∘ ray t x (drift (t,x))) (-1 + excess t x) 0 := by
  let b := drift (t,x)
  have htime : HasDerivAt (fun h : ℝ => t+h) 1 0 := (hasDerivAt_id 0).const_add t
  have hspace : HasDerivAt (fun h : ℝ => x+h*b) b 0 := by simpa using (hasDerivAt_id 0).mul_const b |>.const_add x
  have hy : HasDerivAt (fun h => y (x+h*b)) b 0 := by
    by_cases hx : x ≤ 1
    · simpa [b, drift_small hx] using hasDerivAt_const (0:ℝ) (y x)
    · have hcont := hspace.continuousAt
      apply HasDerivAt.congr_of_eventuallyEq (hspace.sub_const 1)
      filter_upwards [hcont.eventually (p := fun v => 1 < v) (by simpa using lt_mem_nhds (lt_of_not_ge hx))] with h hh
      exact y_of_ge hh.le
  have hs : HasDerivAt (fun h => τ (t+h)) (-1) 0 := by
    exact (((hasDerivAt_const (0:ℝ) T).sub htime).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by rfl)).congr_deriv (by norm_num)
  have hC : HasDerivAt (fun h => C (t+h)) (R t) 0 := by
    have h := (scale_deriv ht).comp_of_eq 0 htime (by simp)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => by rfl)).congr_deriv (by ring)
  have hw : HasDerivAt (fun h => τ (t+h)*y (x+h*b)) (-y x+τ t*b) 0 := by
    apply ((hs.mul hy).congr_of_eventuallyEq (Eventually.of_forall fun z => by rfl)).congr_deriv
    simp
  have hφ := (profile_deriv (τ t*y x)).comp_of_eq 0 hw (by simp)
  apply ((hs.add ((hC.add hφ).sub hspace)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => by rfl)).congr_deriv
  simp [excess,b]
  ring

private theorem excess_properties {t x : ℝ} (ht : t < T) :
    0 ≤ excess t x ∧ (profile (τ t*y x) ≠ 1 → excess t x = 0) := by
  have hs : 0 < τ t := sub_pos.mpr ht
  have hR : τ t * R t = 1 := mul_inv_cancel₀ hs.ne'
  by_cases hy : y x ≤ R t
  · have hw : τ t*y x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hy hs.le]
    have hleft : τ t*y x ≤ 2 := by linarith
    simp [excess,drift,ht,tailFactor,slope_zero_of_left hleft,profile_left hleft,hy]
  · have hy' : R t ≤ y x := le_of_not_ge hy
    have he : 0 < 1+τ t*slope (τ t*y x) := by positivity [slope_nonneg (τ t*y x)]
    have hz : excess t x = 0 := by
      simp only [excess,drift,ht,if_true,min_eq_right hy',tailFactor]
      let u := slope (τ t*y x)
      change R t - (R t + (y x - 1) * (u / (1 + τ t * u))) -
        u * (-y x + τ t * (R t + (y x - 1) * (u / (1 + τ t * u)))) = 0
      have hne : 1 + τ t*u ≠ 0 := he.ne'
      have hd : u / (1+τ t*u) * (1+τ t*u) = u := div_mul_cancel₀ u hne
      linear_combination -u*hR - (y x-1)*hd
    simp [hz]

private theorem derivative_order {A B : ℝ → ℝ} {a b : ℝ}
    (hA : HasDerivAt A a 0) (hB : HasDerivAt B b 0)
    (hle : ∃ᶠ h in 𝓝[>] (0:ℝ), A h - B h ≤ A 0 - B 0) : a ≤ b := by
  let S : Set ℝ := {h | A h - B h ≤ A 0 - B 0}
  have hmax : IsLocalMaxOn (fun h => A h - B h) S 0 := by
    change ∀ᶠ h in 𝓝[S] (0:ℝ), A h-B h ≤ A 0-B 0
    exact self_mem_nhdsWithin
  have hc : (1:ℝ) ∈ posTangentConeAt S 0 := one_mem_posTangentConeAt_iff_frequently.2 hle
  have hh := hmax.hasFDerivWithinAt_nonpos (hA.sub hB).hasFDerivAt.hasFDerivWithinAt hc
  simpa using (sub_nonpos.mp (show a-b ≤ 0 by simpa using hh))

private theorem ray_deriv (t x b : ℝ) : HasDerivAt (ray t x b) (1,b) 0 := by
  change HasDerivAt (fun h : ℝ => (t+h,x+h*b)) (1,b) 0
  simpa using ((hasDerivAt_id (0:ℝ)).const_add t).prodMk
    (((hasDerivAt_id (0:ℝ)).mul_const b).const_add x)

private theorem ray_tends {t x : ℝ} (ht₀ : 0 ≤ t) (ht : t < T) (b : ℝ) :
    Tendsto (ray t x b) (𝓝[>] (0:ℝ)) (𝓝[P.interiorTime] (t,x)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (ray_deriv t x b).continuousAt
    simpa [ray] using h.mono_left nhdsWithin_le_nhds
  · have ht' : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h < T-t :=
      nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr ht))
    filter_upwards [self_mem_nhdsWithin,ht'] with h hh hh'
    change (t+h,x+h*b) ∈ Ico 0 T ×ˢ univ
    refine ⟨⟨?_, by linarith⟩,trivial⟩
    have hh₀ : 0 < h := hh
    linarith

private theorem test_along {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t x : ℝ) :
    HasDerivAt (φ ∘ ray t x (drift (t,x)))
      (fderiv ℝ φ (t,x) (1,drift (t,x))) 0 := by
  have h := (hφ.differentiable one_ne_zero (t,x)).hasFDerivAt
  exact h.comp_hasDerivAt_of_eq 0 (ray_deriv _ _ _) (by simp [ray])

private theorem fake_min {t x : ℝ} (ht : t < T) :
    fromInfinity (t,x) = min (ordinary (t,x)) (tailBranch (t,x)) := by
  rw [fake_formula ht]
  simp only [ordinary,tailBranch]
  exact (min_add_add_left _ _ _).symm

private theorem ordinary_viscosity {t x : ℝ} (ht₀ : 0 ≤ t) (ht : t < T)
    (φ : ℝ×ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (IsLocalMaxOn (ordinary - φ) P.interiorTime (t,x) →
      0 ≤ testValue P ordinary φ (t,x)) ∧
    (IsLocalMinOn (ordinary - φ) P.interiorTime (t,x) →
      testValue P ordinary φ (t,x) ≤ 0) := by
  have hr := ray_tends (x := x) ht₀ ht (drift (t,x))
  have he := test_along hφ t x
  have hv := ordinary_along t x
  constructor
  · intro hm
    have h := hr.eventually hm
    have h' : ∃ᶠ s in 𝓝[>] (0:ℝ),
        (ordinary ∘ ray t x (drift (t,x))) s - (φ ∘ ray t x (drift (t,x))) s ≤
        (ordinary ∘ ray t x (drift (t,x))) 0 - (φ ∘ ray t x (drift (t,x))) 0 := by
      simpa [ray] using h.frequently
    have hder := derivative_order hv he h'
    exact le_min (by change 0 ≤ fderiv ℝ φ (t,x) (1,drift (t,x)) + 1; linarith) (ordinary_obstacle t x)
  · intro hm
    have h := hr.eventually hm
    have h' : ∃ᶠ s in 𝓝[>] (0:ℝ),
        (φ ∘ ray t x (drift (t,x))) s - (ordinary ∘ ray t x (drift (t,x))) s ≤
        (φ ∘ ray t x (drift (t,x))) 0 - (ordinary ∘ ray t x (drift (t,x))) 0 := by
      refine (h.mono fun s hs => ?_).frequently
      simp only [Pi.sub_apply] at hs
      change φ (ray t x (drift (t,x)) s) - ordinary (ray t x (drift (t,x)) s) ≤
        φ (ray t x (drift (t,x)) 0) - ordinary (ray t x (drift (t,x)) 0)
      rw [show ray t x (drift (t,x)) 0 = (t,x) by simp [ray]]
      linarith
    have hder := derivative_order he hv h'
    refine (min_le_left _ _).trans ?_
    change fderiv ℝ φ (t,x) (1,drift (t,x)) + 1 ≤ 0
    linarith

private theorem fake_viscosity {t x : ℝ} (ht₀ : 0 ≤ t) (ht : t < T)
    (φ : ℝ×ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (IsLocalMaxOn (fromInfinity - φ) P.interiorTime (t,x) →
      0 ≤ testValue P fromInfinity φ (t,x)) ∧
    (IsLocalMinOn (fromInfinity - φ) P.interiorTime (t,x) →
      testValue P fromInfinity φ (t,x) ≤ 0) := by
  let r := ray t x (drift (t,x))
  let A := ordinary ∘ r
  let B := tailBranch ∘ r
  let Z := fromInfinity ∘ r
  let F := φ ∘ r
  have hr := ray_tends (x := x) ht₀ ht (drift (t,x))
  have hr0 : r 0 = (t,x) := by simp [r,ray]
  have hA : HasDerivAt A (-1) 0 := ordinary_along t x
  have hB : HasDerivAt B (-1 + excess t x) 0 := tail_along ht
  have hF : HasDerivAt F (fderiv ℝ φ (t,x) (1,drift (t,x))) 0 := test_along hφ t x
  have hZ : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), Z s = min (A s) (B s) := by
    refine (tendsto_nhdsWithin_iff.mp hr).2.mono ?_
    intro s hs
    exact fake_min hs.1.2
  have hZ0 : Z 0 = min (A 0) (B 0) := by simpa [Z,A,B,hr0] using (fake_min (x := x) ht)
  have hP := excess_properties (x := x) ht
  constructor
  · intro hm
    have hm' : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), Z s - F s ≤ Z 0 - F 0 := by
      simpa [Z,F,hr0] using hr.eventually hm
    refine le_min ?_ (fake_obstacle ht₀ ht)
    change 0 ≤ fderiv ℝ φ (t,x) (1,drift (t,x)) + 1
    rcases lt_trichotomy (A 0) (B 0) with hab | hab | hab
    · have hc : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), A s ≤ B s :=
        nhdsWithin_le_nhds ((hA.continuousAt.eventually_lt hB.continuousAt hab).mono fun _ h => h.le)
      have hh : ∃ᶠ s in 𝓝[>] (0:ℝ), A s - F s ≤ A 0 - F 0 := by
        refine ((hm'.and (hZ.and hc)).mono fun s ⟨hs, hsZ, hAB⟩ => ?_).frequently
        simpa [hsZ,hZ0,min_eq_left hAB,min_eq_left hab.le] using hs
      linarith [derivative_order hA hF hh]
    · have hh : ∃ᶠ s in 𝓝[>] (0:ℝ),
          A s - F s ≤ A 0 - F 0 ∨ B s - F s ≤ B 0 - F 0 := by
        refine ((hm'.and hZ).mono fun s ⟨hs, hsZ⟩ => ?_).frequently
        rw [hsZ, hZ0, min_eq_left hab.le] at hs
        rcases le_total (A s) (B s) with h | h
        · exact Or.inl (by simpa [min_eq_left h] using hs)
        · exact Or.inr (by simpa [min_eq_right h, hab] using hs)
      rcases frequently_or_distrib.mp hh with h | h
      · linarith [derivative_order hA hF h]
      · linarith [derivative_order hB hF h, hP.1]
    · have hc : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), B s ≤ A s :=
        nhdsWithin_le_nhds ((hB.continuousAt.eventually_lt hA.continuousAt hab).mono fun _ h => h.le)
      have hh : ∃ᶠ s in 𝓝[>] (0:ℝ), B s - F s ≤ B 0 - F 0 := by
        refine ((hm'.and (hZ.and hc)).mono fun s ⟨hs,hsZ,hBA⟩ => ?_).frequently
        simpa [hsZ,hZ0,min_eq_right hBA,min_eq_right hab.le] using hs
      linarith [derivative_order hB hF hh,hP.1]
  · intro hm
    have hm' : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), Z 0 - F 0 ≤ Z s - F s := by
      simpa [Z,F,hr0] using hr.eventually hm
    by_cases hab : A 0 ≤ B 0
    · have hh : ∃ᶠ s in 𝓝[>] (0:ℝ), F s - A s ≤ F 0 - A 0 := by
        refine ((hm'.and hZ).mono fun s ⟨hs, hsZ⟩ => ?_).frequently
        rw [hsZ, hZ0, min_eq_left hab] at hs
        linarith [min_le_left (A s) (B s)]
      refine (min_le_left _ _).trans ?_
      change fderiv ℝ φ (t,x) (1,drift (t,x)) + 1 ≤ 0
      linarith [derivative_order hF hA hh]
    · have hBA : B 0 ≤ A 0 := le_of_not_ge hab
      by_cases hp : profile (τ t*y x) = 1
      · have hmin : C t + profile (τ t*y x) - x < traceCost x := by
          have hs : B 0 < A 0 := lt_of_not_ge hab
          simp only [B,A,Function.comp_apply,hr0,tailBranch,ordinary] at hs
          linarith
        have hx : 1 < x := by
          by_contra! h
          linarith [trace_upper h, (implicit_scale ht₀ ht).1, (profile_bounds (τ t*y x)).1]
        have hz := fake_active ht₀ ht hx hp (by simpa [hp,trace_zero hx.le] using hmin.le)
        exact (min_le_right _ _).trans_eq hz
      · have hh : ∃ᶠ s in 𝓝[>] (0:ℝ), F s - B s ≤ F 0 - B 0 := by
          refine ((hm'.and hZ).mono fun s ⟨hs,hsZ⟩ => ?_).frequently
          rw [hsZ,hZ0,min_eq_right hBA] at hs
          linarith [min_le_right (A s) (B s)]
        refine (min_le_left _ _).trans ?_
        change fderiv ℝ φ (t,x) (1,drift (t,x)) + 1 ≤ 0
        linarith [derivative_order hF hB hh, hP.2 hp]

private theorem τ_lip : LocallyLipschitz (fun a : ℝ × ℝ => τ a.1) := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  unfold τ
  fun_prop

private theorem trace_lip : LocallyLipschitz traceCost := by
  have h : LocallyLipschitz (fun x : ℝ => 2-x) := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  exact (h.const_max 0).min terminal_lip.locallyLipschitz

private theorem ordinary_lip : LocallyLipschitz ordinary :=
  τ_lip.add (trace_lip.comp LipschitzWith.prod_snd.locallyLipschitz)

private theorem tail_rest_lip :
    LocallyLipschitz (fun a : ℝ×ℝ => τ a.1 + profile (τ a.1*y a.2) - a.2) := by
  have hp : LocallyLipschitz profile := by
    let polynomial : ℝ → ℝ := fun z => 1-3*z^2+2*z^3
    have h : LocallyLipschitz polynomial := by
      apply ContDiff.locallyLipschitz (𝕂 := ℝ)
      dsimp [polynomial]
      fun_prop
    exact h.comp ramp_lip.locallyLipschitz
  have hy := y_lip.locallyLipschitz.comp (LipschitzWith.prod_snd.locallyLipschitz :
    LocallyLipschitz (Prod.snd : ℝ×ℝ → ℝ))
  have hmul : LocallyLipschitz (fun a : ℝ×ℝ => a.1*a.2) := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  exact (τ_lip.add (hp.comp (hmul.comp (τ_lip.prodMk hy)))).sub
    LipschitzWith.prod_snd.locallyLipschitz

private theorem fake_lip : LocallyLipschitz fromInfinity := by
  rintro ⟨t,x⟩
  by_cases ht : t < T
  · have hC : ContDiffAt ℝ 1 (fun a : ℝ×ℝ => C a.1) (t,x) := by
      unfold C
      apply contDiffAt_const.sub
      apply ContDiffAt.log
      · unfold τ; fun_prop
      · have hs : 0 < τ t := sub_pos.mpr ht
        positivity
    obtain ⟨K₁,S₁,hS₁,h₁⟩ := hC.exists_lipschitzOnWith
    obtain ⟨K₂,S₂,hS₂,h₂⟩ := tail_rest_lip (t,x)
    obtain ⟨K₃,S₃,hS₃,h₃⟩ := ordinary_lip (t,x)
    let S := (S₁ ∩ S₂) ∩ (S₃ ∩ {a : ℝ×ℝ | a.1 < T})
    have hS : S ∈ 𝓝 (t,x) := by
      exact inter_mem (inter_mem hS₁ hS₂) (inter_mem hS₃ (continuousAt_fst (gt_mem_nhds ht)))
    have htail : LipschitzOnWith (K₁+K₂) tailBranch S := by
      have ha := h₁.mono (show S ⊆ S₁ from fun a h => h.1.1)
      have hb := h₂.mono (show S ⊆ S₂ from fun a h => h.1.2)
      have he : tailBranch = fun a => C a.1 + (τ a.1 + profile (τ a.1*y a.2) - a.2) := by
        funext a
        unfold tailBranch
        ring
      rw [he]
      exact ha.add hb
    have hbase : LipschitzOnWith K₃ ordinary S := h₃.mono fun _ h => h.2.1
    have hm : LipschitzOnWith (max K₃ (K₁+K₂)) (fun a => min (ordinary a) (tailBranch a)) S := by
      simpa only [Function.comp_def, one_mul] using lipschitzWith_min.comp_lipschitzOnWith (hbase.prodMk htail)
    refine ⟨max K₃ (K₁+K₂),S,hS,?_⟩
    rintro ⟨t',x'⟩ ha ⟨t'',x''⟩ hb
    change edist (fromInfinity (t',x')) (fromInfinity (t'',x'')) ≤ _
    rw [fake_min ha.2.2,fake_min hb.2.2]
    exact hm ha hb
  · let M := max 3 (x+1)
    have hx : x < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hs : 8 * τ t < Real.exp (3-M) := by
      have hτ : τ t ≤ 0 := sub_nonpos.mpr (le_of_not_gt ht)
      linarith [Real.exp_pos (3-M)]
    have hcont : ContinuousAt (fun a : ℝ×ℝ => 8*τ a.1) (t,x) := by unfold τ; fun_prop
    have he : fromInfinity =ᶠ[𝓝 (t,x)] ordinary := by
      filter_upwards [hcont.eventually (gt_mem_nhds hs),
        (continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually (gt_mem_nhds hx)] with a ha hb
      by_cases ht' : a.1 < T
      · rw [fake_formula ht']
        have hτ : 0 < τ a.1 := sub_pos.mpr ht'
        have hC : M < C a.1 := by
          unfold C
          have hlog := (Real.log_lt_iff_lt_exp (show 0 < 8*τ a.1 by positivity)).2 ha
          linarith
        have htCost : traceCost a.2 + a.2 ≤ M := by
          by_cases h : a.2 ≤ 1
          · exact (trace_upper h).trans (by have := le_max_left (3:ℝ) (x+1); linarith)
          · rw [trace_zero (le_of_not_ge h),zero_add]
            exact hb.le
        rw [min_eq_left (by linarith [(profile_bounds (τ a.1*y a.2)).1])]
        rfl
      · exact if_neg ht'
    obtain ⟨K,S,hS,h⟩ := ordinary_lip (t,x)
    refine ⟨K,S ∩ {a | fromInfinity a = ordinary a},inter_mem hS he,?_⟩
    intro a ha b hb
    change edist (fromInfinity a) (fromInfinity b) ≤ (K:ℝ≥0∞) * edist a b
    rw [show fromInfinity a = ordinary a from ha.2,show fromInfinity b = ordinary b from hb.2]
    exact h ha.1 hb.1

private theorem ordinary_solution : IsSolution P ordinary := by
  refine ⟨ordinary_lip.continuous.continuousOn,ordinary_lip.locallyLipschitzOn,?_,?_⟩
  · intro x
    have h : ordinary (P.T,x) = traceCost x := by simp [P,ordinary,τ]
    rw [h]
    exact terminal_minimum x
  · rintro ⟨t,x⟩ ht
    exact ⟨⟨_,ordinary_impulse t x⟩, ordinary_viscosity ht.1.1 ht.1.2⟩

private theorem fake_solution : IsSolution P fromInfinity := by
  refine ⟨fake_lip.continuous.continuousOn,fake_lip.locallyLipschitzOn,?_,?_⟩
  · intro x
    have h : fromInfinity (P.T,x) = traceCost x := by simp [P,fromInfinity,ordinary,τ]
    rw [h]
    exact terminal_minimum x
  · rintro ⟨t,x⟩ ht
    have h₀ : 0 ≤ t := ht.1.1
    have hT : t < T := ht.1.2
    refine ⟨?_,fake_viscosity h₀ hT⟩
    by_cases hx : x ≤ 1
    · exact ⟨_,fake_impulse_small h₀ hT hx⟩
    · exact ⟨_,fake_impulse_large h₀ hT (lt_of_not_ge hx)⟩

theorem nonunique : ¬ Uniqueness := by
  intro h
  have hh := h ℝ P data_admissible ordinary fromInfinity ordinary_solution fake_solution
  have hT : (0:ℝ) < T := by norm_num [T]
  have hm : ((0:ℝ),(32:ℝ)) ∈ P.timeSpace := ⟨⟨le_rfl,hT.le⟩,trivial⟩
  have he := hh hm
  have hφ : profile (τ 0*y 32) = 0 := by
    apply profile_right
    norm_num [τ,T,y]
  rw [fake_formula hT, hφ,add_zero, trace_zero (by norm_num : (1:ℝ) ≤ 32)] at he
  norm_num [ordinary,trace_zero (by norm_num : (1:ℝ) ≤ 32),C,τ,T] at he

end

end ImpulseControlCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2005_09989.main) :=
  ImpulseControlCounterexample.nonunique
