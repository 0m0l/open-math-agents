import OMAStatements.S_mo_231062
import Mathlib

namespace OMA.S_mo_231062

open scoped RealInnerProductSpace

section VesicaPiscis

private noncomputable def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := rfl
private lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma pt_neg (x y : ℝ) : -pt x y = pt (-x) (-y) := by
  ext i; fin_cases i <;> rfl

private lemma pt_inj {x1 y1 x2 y2 : ℝ} (h : pt x1 y1 = pt x2 y2) : x1 = x2 ∧ y1 = y2 :=
  ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h,
   congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h⟩

private lemma dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma inner_pt (p : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ⟪p, pt x y⟫ = p 0 * x + p 1 * y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [pt_apply_zero, pt_apply_one, mul_comm]

private noncomputable def cL : EuclideanSpace ℝ (Fin 2) := pt (-1 / 2) 0
private noncomputable def cR : EuclideanSpace ℝ (Fin 2) := pt (1 / 2) 0

private def vesica : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall cL 1 ∩ Metric.closedBall cR 1

private noncomputable def T0 : ℝ := 4 * Real.pi / 3

private lemma T0_pos : 0 < T0 := by unfold T0; positivity

private noncomputable def γR (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (-1 / 2 + Real.cos (t - Real.pi / 3)) (Real.sin (t - Real.pi / 3))

private noncomputable def γL (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (1 / 2 - Real.cos (Real.pi - t)) (Real.sin (Real.pi - t))

private noncomputable def γ0 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 2 * Real.pi / 3 then γR t else γL t

private noncomputable def γ (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ0 (t - (⌊t / T0⌋ : ℤ) * T0)

private lemma rem_mem (t : ℝ) : 0 ≤ t - (⌊t / T0⌋ : ℤ) * T0 ∧ t - (⌊t / T0⌋ : ℤ) * T0 < T0 := by
  have h1 := Int.floor_le (t / T0)
  have h2 := Int.lt_floor_add_one (t / T0)
  have h1' := mul_le_mul_of_nonneg_right h1 T0_pos.le
  have h2' := mul_lt_mul_of_pos_right h2 T0_pos
  rw [div_mul_cancel₀ _ T0_pos.ne'] at h1' h2'
  exact ⟨by linarith, by linarith⟩

private lemma γ_eq_γ0 {t : ℝ} (h0 : 0 ≤ t) (h1 : t < T0) : γ t = γ0 t := by
  have hfl : ⌊t / T0⌋ = 0 := by
    rw [Int.floor_eq_iff]
    exact ⟨by simp only [Int.cast_zero]; exact div_nonneg h0 T0_pos.le,
      by simp only [Int.cast_zero, zero_add]; rwa [div_lt_iff₀ T0_pos, one_mul]⟩
  simp [γ, hfl]

private lemma γ_periodic : Function.Periodic γ T0 := by
  intro t
  have hfl : ⌊(t + T0) / T0⌋ = ⌊t / T0⌋ + 1 := by
    rw [add_div, div_self T0_pos.ne', Int.floor_add_one]
  unfold γ
  rw [hfl]
  congr 1
  push_cast
  ring

private lemma γ0_eq_at_mid : γR (2 * Real.pi / 3) = γL (2 * Real.pi / 3) := by
  unfold γR γL
  have h1 : 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
  have h2 : Real.pi - 2 * Real.pi / 3 = Real.pi / 3 := by ring
  rw [h1, h2, Real.cos_pi_div_three]
  congr 1
  norm_num

private lemma γ0_eq_γR {t : ℝ} (h : t ≤ 2 * Real.pi / 3) : γ0 t = γR t := by
  simp [γ0, h]

private lemma γ0_eq_γL {t : ℝ} (h : 2 * Real.pi / 3 ≤ t) : γ0 t = γL t := by
  by_cases hlt : t ≤ 2 * Real.pi / 3
  · have heq : t = 2 * Real.pi / 3 := le_antisymm hlt h
    subst heq
    rw [γ0_eq_γR le_rfl, γ0_eq_at_mid]
  · simp [γ0, hlt]

private lemma γ_half_period (t : ℝ) : γ (t + 2 * Real.pi / 3) = -γ t := by
  set r := t - (⌊t / T0⌋ : ℤ) * T0
  have hr := rem_mem t
  have hr0 : 0 ≤ r := hr.1
  have hr_lt : r < 4 * Real.pi / 3 := hr.2
  have hγt : γ t = γ0 r := rfl
  have hshift : γ (t + 2 * Real.pi / 3) = γ (r + 2 * Real.pi / 3) := by
    have heq : t + 2 * Real.pi / 3 = (r + 2 * Real.pi / 3) + (⌊t / T0⌋ : ℤ) * T0 := by
      dsimp [r]; ring
    rw [heq]
    exact γ_periodic.int_mul (⌊t / T0⌋) (r + 2 * Real.pi / 3)
  rw [hshift, hγt]
  by_cases hle : r ≤ 2 * Real.pi / 3
  · by_cases heq : r = 2 * Real.pi / 3
    · rw [heq]
      have hT : 2 * Real.pi / 3 + 2 * Real.pi / 3 = T0 := by unfold T0; ring
      rw [hT, show T0 = 0 + T0 by ring, γ_periodic 0, γ_eq_γ0 le_rfl T0_pos,
        γ0_eq_γR (by positivity), γ0_eq_γR le_rfl]
      unfold γR
      rw [pt_neg]
      have h1' : 0 - Real.pi / 3 = -(Real.pi / 3) := by ring
      have h2' : 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
      rw [h1', h2', Real.cos_neg, Real.cos_pi_div_three, Real.sin_neg]
      congr 1; norm_num
    · have hlt : r + 2 * Real.pi / 3 < T0 := by
        unfold T0; exact lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
      rw [γ_eq_γ0 (by linarith [Real.pi_pos]) hlt, γ0_eq_γL (by linarith), γ0_eq_γR hle]
      unfold γR γL
      rw [pt_neg]
      have hang : Real.pi - (r + 2 * Real.pi / 3) = -(r - Real.pi / 3) := by ring
      rw [hang, Real.cos_neg, Real.sin_neg]
      congr 1; ring
  · push Not at hle
    have hsub : r + 2 * Real.pi / 3 = (r - 2 * Real.pi / 3) + T0 := by unfold T0; ring
    rw [hsub, γ_periodic, γ_eq_γ0 (by linarith) (by unfold T0; linarith),
      γ0_eq_γR (by linarith), γ0_eq_γL hle.le]
    unfold γR γL
    rw [pt_neg]
    have hang : r - 2 * Real.pi / 3 - Real.pi / 3 = -(Real.pi - r) := by ring
    rw [hang, Real.cos_neg, Real.sin_neg]
    congr 1; ring

private lemma continuous_pt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => pt (f t) (g t)) := by
  have heq : (fun t => pt (f t) (g t)) =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘ (fun t => ![f t, g t]) := rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

private lemma continuous_γ0 : Continuous γ0 := by
  have hR : Continuous γR :=
    continuous_pt (by fun_prop) (by fun_prop)
  have hL : Continuous γL :=
    continuous_pt (by fun_prop) (by fun_prop)
  have h1 : ContinuousOn γ0 (Set.Iic (2 * Real.pi / 3)) :=
    hR.continuousOn.congr (fun t ht => γ0_eq_γR ht)
  have h2 : ContinuousOn γ0 (Set.Ici (2 * Real.pi / 3)) :=
    hL.continuousOn.congr (fun t ht => γ0_eq_γL ht)
  rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic (2 * Real.pi / 3) ∪ Set.Ici (2 * Real.pi / 3) by
    ext x; simp]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

private lemma continuous_γ : Continuous γ := by
  have hopen : ∀ t₀ : ℝ, 0 < t₀ → t₀ < T0 → ContinuousAt γ t₀ := by
    intro t₀ h0 h1
    have hev : γ =ᶠ[nhds t₀] γ0 := by
      have hmem : Set.Ioo 0 T0 ∈ nhds t₀ := Ioo_mem_nhds h0 h1
      filter_upwards [hmem] with t ht
      exact γ_eq_γ0 ht.1.le ht.2
    rw [continuousAt_congr hev]
    exact continuous_γ0.continuousAt
  rw [continuous_iff_continuousAt]
  intro t₀
  set m : ℤ := ⌊t₀ / T0⌋
  set r : ℝ := t₀ - m * T0
  have hr := rem_mem t₀
  have hshift : γ = (fun t => γ (t - m * T0)) := by
    funext t
    have heq : t = (t - m * T0) + m * T0 := by ring
    conv_lhs => rw [heq]
    exact γ_periodic.int_mul m (t - m * T0)
  rw [hshift]
  have hsub_cont : ContinuousAt (fun t => t - m * T0) t₀ :=
    (continuous_id.sub continuous_const).continuousAt
  by_cases hr0 : 0 < r
  · exact ContinuousAt.comp (g := γ) (f := fun t => t - m * T0) (hopen r hr0 hr.2) hsub_cont
  · have hr_eq : r = 0 := le_antisymm (not_lt.mp hr0) hr.1
    have hcont0 : ContinuousAt γ 0 := by
      have heq : γ = fun t => -γ (t + 2 * Real.pi / 3) := by
        funext t; rw [γ_half_period, neg_neg]
      rw [heq]
      have h1 : ContinuousAt γ (0 + 2 * Real.pi / 3) :=
        hopen (0 + 2 * Real.pi / 3) (by positivity) (by unfold T0; linarith [Real.pi_pos])
      exact (ContinuousAt.comp (g := γ) (f := fun t => t + 2 * Real.pi / 3) h1
        (continuous_id.add continuous_const).continuousAt).neg
    have hcont_r : ContinuousAt γ r := by rwa [hr_eq]
    exact ContinuousAt.comp (g := γ) (f := fun t => t - m * T0) hcont_r hsub_cont

private lemma cos_ge_half_of_abs_le {x : ℝ} (h : |x| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_pi_div_three, ← Real.cos_abs x]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    h

private lemma cos_gt_half_of_abs_lt {x : ℝ} (h : |x| < Real.pi / 3) : 1 / 2 < Real.cos x := by
  rw [← Real.cos_pi_div_three, ← Real.cos_abs x]
  exact Real.strictAntiOn_cos
    ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    h

private lemma γ_injOn : Set.InjOn γ (Set.Ico 0 T0) := by
  intro t1 ht1 t2 ht2 heq
  have ht1_lt : t1 < 4 * Real.pi / 3 := ht1.2
  have ht2_lt : t2 < 4 * Real.pi / 3 := ht2.2
  rw [γ_eq_γ0 ht1.1 ht1.2, γ_eq_γ0 ht2.1 ht2.2] at heq
  by_cases h1 : t1 ≤ 2 * Real.pi / 3 <;> by_cases h2 : t2 ≤ 2 * Real.pi / 3
  · rw [γ0_eq_γR h1, γ0_eq_γR h2] at heq
    have ⟨_, hsin⟩ := pt_inj heq
    have h1' : t1 - Real.pi / 3 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht1.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2' : t2 - Real.pi / 3 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht2.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hinj := Real.strictMonoOn_sin.injOn h1' h2' hsin
    linarith
  · push Not at h2
    rw [γ0_eq_γR h1, γ0_eq_γL h2.le] at heq
    have ⟨hcos, _⟩ := pt_inj heq
    have hc1 : 1 / 2 ≤ Real.cos (t1 - Real.pi / 3) :=
      cos_ge_half_of_abs_le (abs_le.mpr ⟨by linarith [ht1.1], by linarith⟩)
    have hc2 : 1 / 2 < Real.cos (Real.pi - t2) :=
      cos_gt_half_of_abs_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    linarith
  · push Not at h1
    rw [γ0_eq_γL h1.le, γ0_eq_γR h2] at heq
    have ⟨hcos, _⟩ := pt_inj heq
    have hc1 : 1 / 2 < Real.cos (Real.pi - t1) :=
      cos_gt_half_of_abs_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hc2 : 1 / 2 ≤ Real.cos (t2 - Real.pi / 3) :=
      cos_ge_half_of_abs_le (abs_le.mpr ⟨by linarith [ht2.1], by linarith⟩)
    linarith
  · push Not at h1 h2
    rw [γ0_eq_γL h1.le, γ0_eq_γL h2.le] at heq
    have ⟨_, hsin⟩ := pt_inj heq
    have h1' : Real.pi - t1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2' : Real.pi - t2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hinj := Real.strictMonoOn_sin.injOn h1' h2' hsin
    linarith

private lemma frontier_vesica_eq :
    frontier vesica = {p | dist p cL ≤ 1 ∧ dist p cR ≤ 1 ∧ (dist p cL = 1 ∨ dist p cR = 1)} := by
  have hcl : IsClosed vesica := Metric.isClosed_closedBall.inter Metric.isClosed_closedBall
  have hint : interior vesica = Metric.ball cL 1 ∩ Metric.ball cR 1 := by
    unfold vesica
    rw [interior_inter, interior_closedBall cL one_ne_zero, interior_closedBall cR one_ne_zero]
  rw [hcl.frontier_eq, hint]
  ext p
  simp only [Set.mem_sdiff, vesica, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_ball,
    Set.mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact ⟨h1, h2, Or.inl (le_antisymm h1 h3)⟩
    · exact ⟨h1, h2, Or.inr (le_antisymm h2 h3)⟩
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨⟨h1, h2⟩, Or.inl h3.ge⟩
    · exact ⟨⟨h1, h2⟩, Or.inr h3.ge⟩

private lemma γ_image_eq_frontier : γ '' Set.Ico 0 T0 = frontier vesica := by
  rw [frontier_vesica_eq]
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht_lt : t < 4 * Real.pi / 3 := ht.2
    rw [γ_eq_γ0 ht.1 ht.2]
    by_cases hle : t ≤ 2 * Real.pi / 3
    · rw [γ0_eq_γR hle]
      have hcos : 1 / 2 ≤ Real.cos (t - Real.pi / 3) :=
        cos_ge_half_of_abs_le (abs_le.mpr ⟨by linarith [ht.1], by linarith⟩)
      have hdL : dist (γR t) cL = 1 := by
        have hsq : dist (γR t) cL ^ 2 = 1 := by
          rw [dist_sq_eq]; simp [γR, cL, pt_apply_zero, pt_apply_one, Real.cos_sq_add_sin_sq]
        nlinarith [dist_nonneg (x := γR t) (y := cL)]
      have hdR : dist (γR t) cR ≤ 1 := by
        have hsq : dist (γR t) cR ^ 2 ≤ 1 := by
          rw [dist_sq_eq]; simp only [γR, cR, pt_apply_zero, pt_apply_one, sub_zero]
          have h1 : (-1 / 2 + Real.cos (t - Real.pi / 3) - 1 / 2) ^ 2 +
              Real.sin (t - Real.pi / 3) ^ 2 = 2 - 2 * Real.cos (t - Real.pi / 3) := by
            linear_combination Real.cos_sq_add_sin_sq (t - Real.pi / 3)
          linarith
        nlinarith [dist_nonneg (x := γR t) (y := cR)]
      exact ⟨hdL.le, hdR, Or.inl hdL⟩
    · push Not at hle
      rw [γ0_eq_γL hle.le]
      have hcos : 1 / 2 ≤ Real.cos (Real.pi - t) :=
        cos_ge_half_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hdR : dist (γL t) cR = 1 := by
        have hsq : dist (γL t) cR ^ 2 = 1 := by
          rw [dist_sq_eq]; simp only [γL, cR, pt_apply_zero, pt_apply_one, sub_zero]
          linear_combination Real.cos_sq_add_sin_sq (Real.pi - t)
        nlinarith [dist_nonneg (x := γL t) (y := cR)]
      have hdL : dist (γL t) cL ≤ 1 := by
        have hsq : dist (γL t) cL ^ 2 ≤ 1 := by
          rw [dist_sq_eq]; simp only [γL, cL, pt_apply_zero, pt_apply_one, sub_zero]
          have h1 : (1 / 2 - Real.cos (Real.pi - t) - -1 / 2) ^ 2 +
              Real.sin (Real.pi - t) ^ 2 = 2 - 2 * Real.cos (Real.pi - t) := by
            linear_combination Real.cos_sq_add_sin_sq (Real.pi - t)
          linarith
        nlinarith [dist_nonneg (x := γL t) (y := cL)]
      exact ⟨hdL, hdR.le, Or.inr hdR⟩
  · rintro ⟨hdL, hdR, heq | heq⟩
    · have hsqL : (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 = 1 := by
        have h := congrArg (fun x : ℝ => x ^ 2) heq
        rw [dist_sq_eq] at h
        simp only [cL, pt_apply_zero, pt_apply_one, sub_zero, one_pow] at h
        linarith
      have hsqR : (p 0 - 1 / 2) ^ 2 + p 1 ^ 2 ≤ 1 := by
        have h : dist p cR ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := p) (y := cR)]
        rw [dist_sq_eq] at h
        simp only [cR, pt_apply_zero, pt_apply_one, sub_zero] at h
        linarith
      have hx : 0 ≤ p 0 := by nlinarith
      let θ : ℝ := Real.arcsin (p 1)
      have hsin : Real.sin θ = p 1 := Real.sin_arcsin (by nlinarith [sq_nonneg (p 0 + 1 / 2)])
        (by nlinarith [sq_nonneg (p 0 + 1 / 2)])
      have hcos : Real.cos θ = p 0 + 1 / 2 := by
        rw [Real.cos_arcsin]
        have h1 : 1 - p 1 ^ 2 = (p 0 + 1 / 2) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (by linarith)]
      have habsθ : |θ| ≤ Real.pi / 3 := by
        have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |θ| := by
          rw [Real.cos_abs, hcos, Real.cos_pi_div_three]; linarith
        by_contra hlt
        push Not at hlt
        have hlt' : Real.cos |θ| < Real.cos (Real.pi / 3) :=
          Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨abs_nonneg _, by
              have hb := Real.arcsin_mem_Icc (p 1)
              exact abs_le.mpr ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩⟩
            hlt
        linarith
      have hθ := abs_le.mp habsθ
      refine ⟨θ + Real.pi / 3, ⟨by linarith, by unfold T0; linarith [Real.pi_pos]⟩, ?_⟩
      rw [γ_eq_γ0 (by linarith) (by unfold T0; linarith [Real.pi_pos]), γ0_eq_γR (by linarith)]
      ext i; fin_cases i
      · change -1 / 2 + Real.cos (θ + Real.pi / 3 - Real.pi / 3) = p 0
        rw [add_sub_cancel_right, hcos]; ring
      · change Real.sin (θ + Real.pi / 3 - Real.pi / 3) = p 1
        rw [add_sub_cancel_right, hsin]
    · have hsqR : (p 0 - 1 / 2) ^ 2 + p 1 ^ 2 = 1 := by
        have h := congrArg (fun x : ℝ => x ^ 2) heq
        rw [dist_sq_eq] at h
        simp only [cR, pt_apply_zero, pt_apply_one, sub_zero, one_pow] at h
        linarith
      have hsqL : (p 0 + 1 / 2) ^ 2 + p 1 ^ 2 ≤ 1 := by
        have h : dist p cL ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := p) (y := cL)]
        rw [dist_sq_eq] at h
        simp only [cL, pt_apply_zero, pt_apply_one, sub_zero] at h
        linarith
      have hx : p 0 ≤ 0 := by nlinarith
      let φ : ℝ := Real.arcsin (p 1)
      have hsin : Real.sin φ = p 1 := Real.sin_arcsin (by nlinarith [sq_nonneg (p 0 - 1 / 2)])
        (by nlinarith [sq_nonneg (p 0 - 1 / 2)])
      have hcos : Real.cos φ = 1 / 2 - p 0 := by
        rw [Real.cos_arcsin]
        have h1 : 1 - p 1 ^ 2 = (1 / 2 - p 0) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (by linarith)]
      have habsφ : |φ| ≤ Real.pi / 3 := by
        have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |φ| := by
          rw [Real.cos_abs, hcos, Real.cos_pi_div_three]; linarith
        by_contra hlt
        push Not at hlt
        have hlt' : Real.cos |φ| < Real.cos (Real.pi / 3) :=
          Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨abs_nonneg _, by
              have hb := Real.arcsin_mem_Icc (p 1)
              exact abs_le.mpr ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩⟩
            hlt
        linarith
      have hφ := abs_le.mp habsφ
      by_cases hbot : φ = -(Real.pi / 3)
      · refine ⟨0, ⟨le_rfl, T0_pos⟩, ?_⟩
        rw [γ_eq_γ0 le_rfl T0_pos, γ0_eq_γR (by positivity)]
        ext i; fin_cases i
        · change -1 / 2 + Real.cos (0 - Real.pi / 3) = p 0
          rw [zero_sub, Real.cos_neg, Real.cos_pi_div_three]
          rw [hbot, Real.cos_neg, Real.cos_pi_div_three] at hcos
          linarith
        · change Real.sin (0 - Real.pi / 3) = p 1
          rw [zero_sub, ← hbot, hsin]
      · have hφ_gt : -(Real.pi / 3) < φ := lt_of_le_of_ne hφ.1 (Ne.symm hbot)
        refine ⟨Real.pi - φ, ⟨by linarith [Real.pi_pos], by unfold T0; linarith⟩, ?_⟩
        rw [γ_eq_γ0 (by linarith [Real.pi_pos]) (by unfold T0; linarith), γ0_eq_γL (by linarith)]
        ext i; fin_cases i
        · change 1 / 2 - Real.cos (Real.pi - (Real.pi - φ)) = p 0
          rw [sub_sub_cancel, hcos]; ring
        · change Real.sin (Real.pi - (Real.pi - φ)) = p 1
          rw [sub_sub_cancel, hsin]

private lemma monotoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : MonotoneOn f (Set.Icc a b)) (h2 : MonotoneOn f (Set.Icc b c))
    (hab : a ≤ b) (hbc : b ≤ c) : MonotoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total x b with hxb | hbx
  · rcases le_total y b with hyb | hby
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · exact (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb).trans (h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby)
  · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy

private lemma antitoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : AntitoneOn f (Set.Icc a b)) (h2 : AntitoneOn f (Set.Icc b c))
    (hab : a ≤ b) (hbc : b ≤ c) : AntitoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total x b with hxb | hbx
  · rcases le_total y b with hyb | hby
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · exact (h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb)
  · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy

private lemma dist_sq_γR_γR (t1 t2 : ℝ) :
    dist (γR t1) (γR t2) ^ 2 = 2 - 2 * Real.cos (t2 - t1) := by
  rw [dist_sq_eq]
  simp only [γR, pt_apply_zero, pt_apply_one]
  have h1 : Real.cos (t2 - t1) = Real.cos ((t2 - Real.pi / 3) - (t1 - Real.pi / 3)) := by
    congr 1; ring
  rw [h1, Real.cos_sub (t2 - Real.pi / 3) (t1 - Real.pi / 3)]
  linear_combination Real.cos_sq_add_sin_sq (t1 - Real.pi / 3) +
    Real.cos_sq_add_sin_sq (t2 - Real.pi / 3)

private lemma dist_sq_γR_γL (t1 t2 : ℝ) :
    dist (γR t1) (γL t2) ^ 2 =
      (1 - Real.cos (t1 - Real.pi / 3)) ^ 2 + Real.sin (t1 - Real.pi / 3) ^ 2 + 1 -
        4 * Real.sin ((t1 - Real.pi / 3) / 2) *
          Real.sin ((Real.pi - t2) + (t1 - Real.pi / 3) / 2) := by
  rw [dist_sq_eq]
  simp only [γR, γL, pt_apply_zero, pt_apply_one]
  set θ := t1 - Real.pi / 3
  set φ := Real.pi - t2
  have hsin_dbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have hcos_dbl : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linear_combination -this - Real.cos_sq_add_sin_sq (θ / 2)
  rw [Real.sin_add]
  linear_combination Real.cos_sq_add_sin_sq φ -
    2 * Real.cos φ * hcos_dbl - 2 * Real.sin φ * hsin_dbl

private lemma unimodal_right_arc {t0 : ℝ} (ht0 : t0 ∈ Set.Icc 0 (2 * Real.pi / 3)) :
    UnimodalOn (fun s => dist (γ t0) (γ (t0 + s))) 0 T0 := by
  have hγt0 : γ t0 = γR t0 := by
    rw [γ_eq_γ0 ht0.1 (by unfold T0; linarith [ht0.2, Real.pi_pos]), γ0_eq_γR ht0.2]
  have hsq_mono : ∀ {a b : ℝ},
      MonotoneOn (fun s => dist (γ t0) (γ (t0 + s)) ^ 2) (Set.Icc a b) →
      MonotoneOn (fun s => dist (γ t0) (γ (t0 + s))) (Set.Icc a b) := by
    intro a b hm x hx y hy hxy
    have h1 := hm hx hy hxy
    nlinarith [dist_nonneg (x := γ t0) (y := γ (t0 + x)),
      dist_nonneg (x := γ t0) (y := γ (t0 + y))]
  have hsq_anti : ∀ {a b : ℝ},
      AntitoneOn (fun s => dist (γ t0) (γ (t0 + s)) ^ 2) (Set.Icc a b) →
      AntitoneOn (fun s => dist (γ t0) (γ (t0 + s))) (Set.Icc a b) := by
    intro a b ha x hx y hy hxy
    have h1 := ha hx hy hxy
    nlinarith [dist_nonneg (x := γ t0) (y := γ (t0 + x)),
      dist_nonneg (x := γ t0) (y := γ (t0 + y))]
  -- Interval 1: [0, 2π/3 - t0] monotone
  have hI1 : MonotoneOn (fun s => dist (γ t0) (γ (t0 + s))) (Set.Icc 0 (2 * Real.pi / 3 - t0)) := by
    apply hsq_mono
    intro s1 hs1 s2 hs2 h12
    dsimp only
    have hγ1 : γ (t0 + s1) = γR (t0 + s1) := by
      rw [γ_eq_γ0 (by linarith [ht0.1, hs1.1]) (by unfold T0; linarith [hs1.2, Real.pi_pos]),
        γ0_eq_γR (by linarith [hs1.2])]
    have hγ2 : γ (t0 + s2) = γR (t0 + s2) := by
      rw [γ_eq_γ0 (by linarith [ht0.1, hs2.1]) (by unfold T0; linarith [hs2.2, Real.pi_pos]),
        γ0_eq_γR (by linarith [hs2.2])]
    rw [hγt0, hγ1, hγ2, dist_sq_γR_γR, dist_sq_γR_γR]
    have hcos : Real.cos s2 ≤ Real.cos s1 :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hs1.1, by linarith [hs1.2, ht0.1, Real.pi_pos]⟩
        ⟨hs2.1, by linarith [hs2.2, ht0.1, Real.pi_pos]⟩
        h12
    have heq1 : t0 + s1 - t0 = s1 := by ring
    have heq2 : t0 + s2 - t0 = s2 := by ring
    rw [heq1, heq2]
    linarith
  -- Interval 3: [4π/3 - t0, 4π/3] antitone
  have hI3 : AntitoneOn (fun s => dist (γ t0) (γ (t0 + s))) (Set.Icc (4 * Real.pi / 3 - t0) T0) := by
    apply hsq_anti
    intro s1 hs1 s2 hs2 h12
    dsimp only
    have hγ_wrap : ∀ s ∈ Set.Icc (4 * Real.pi / 3 - t0) T0,
        γ (t0 + s) = γR (t0 + s - T0) := by
      intro s hs
      have hper : γ (t0 + s) = γ (t0 + s - T0) := by
        conv_lhs => rw [show t0 + s = (t0 + s - T0) + T0 by ring]
        exact γ_periodic _
      rw [hper, γ_eq_γ0 (by unfold T0; linarith [hs.1])
        (by unfold T0 at hs ⊢; linarith [hs.2, ht0.2, Real.pi_pos]),
        γ0_eq_γR (by unfold T0 at hs ⊢; linarith [hs.2, ht0.2])]
    rw [hγt0, hγ_wrap s1 hs1, hγ_wrap s2 hs2, dist_sq_γR_γR, dist_sq_γR_γR]
    have heq1 : Real.cos (t0 + s1 - T0 - t0) = Real.cos (T0 - s1) := by
      rw [← Real.cos_neg]; congr 1; ring
    have heq2 : Real.cos (t0 + s2 - T0 - t0) = Real.cos (T0 - s2) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [heq1, heq2]
    have hcos : Real.cos (T0 - s1) ≤ Real.cos (T0 - s2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hs2.2], by unfold T0 at hs2 ⊢; linarith [hs2.1, ht0.2, Real.pi_pos]⟩
        ⟨by linarith [hs1.2], by unfold T0 at hs1 ⊢; linarith [hs1.1, ht0.2, Real.pi_pos]⟩
        (by linarith)
    linarith
  -- Helper on Interval 2: [2π/3 - t0, 4π/3 - t0]
  have hγ_mid : ∀ s ∈ Set.Icc (2 * Real.pi / 3 - t0) (4 * Real.pi / 3 - t0),
      γ (t0 + s) = γL (t0 + s) := by
    intro s hs
    by_cases htop : t0 + s = T0
    · rw [htop]
      conv_lhs => rw [show T0 = 0 + T0 by ring]
      rw [γ_periodic 0, γ_eq_γ0 le_rfl T0_pos, γ0_eq_γR (by positivity)]
      unfold γR γL T0
      have h1 : 0 - Real.pi / 3 = -(Real.pi / 3) := by ring
      have h2 : Real.pi - 4 * Real.pi / 3 = -(Real.pi / 3) := by ring
      rw [h1, h2, Real.cos_neg, Real.cos_pi_div_three]
      congr 1; norm_num
    · have hlt : t0 + s < T0 := lt_of_le_of_ne (by unfold T0; linarith [hs.2]) htop
      rw [γ_eq_γ0 (by linarith [hs.1, Real.pi_pos]) hlt, γ0_eq_γL (by linarith [hs.1])]
  by_cases hθ : Real.pi / 3 ≤ t0
  · -- Maximum at m = 4π/3 - t0
    have hI2 : MonotoneOn (fun s => dist (γ t0) (γ (t0 + s)))
        (Set.Icc (2 * Real.pi / 3 - t0) (4 * Real.pi / 3 - t0)) := by
      apply hsq_mono
      intro s1 hs1 s2 hs2 h12
      dsimp only
      rw [hγt0, hγ_mid s1 hs1, hγ_mid s2 hs2, dist_sq_γR_γL, dist_sq_γR_γL]
      have hsin_nonneg : 0 ≤ Real.sin ((t0 - Real.pi / 3) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht0.2, Real.pi_pos])
      have hsin_le : Real.sin (Real.pi - (t0 + s2) + (t0 - Real.pi / 3) / 2) ≤
          Real.sin (Real.pi - (t0 + s1) + (t0 - Real.pi / 3) / 2) :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hs2.2, ht0.1], by linarith [hs2.1, ht0.2]⟩
          ⟨by linarith [hs1.2, ht0.1], by linarith [hs1.1, ht0.2]⟩
          (by linarith)
      nlinarith
    refine ⟨4 * Real.pi / 3 - t0, ⟨by linarith [ht0.2, Real.pi_pos], by unfold T0; linarith [ht0.1]⟩,
      monotoneOn_Icc_union hI1 hI2 (by linarith [ht0.2]) (by linarith [Real.pi_pos]), hI3⟩
  · -- Maximum at m = 2π/3 - t0
    push Not at hθ
    have hI2 : AntitoneOn (fun s => dist (γ t0) (γ (t0 + s)))
        (Set.Icc (2 * Real.pi / 3 - t0) (4 * Real.pi / 3 - t0)) := by
      apply hsq_anti
      intro s1 hs1 s2 hs2 h12
      dsimp only
      rw [hγt0, hγ_mid s1 hs1, hγ_mid s2 hs2, dist_sq_γR_γL, dist_sq_γR_γL]
      have hsin_nonpos : Real.sin ((t0 - Real.pi / 3) / 2) ≤ 0 := by
        have hpos : 0 ≤ Real.sin ((Real.pi / 3 - t0) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht0.1, Real.pi_pos])
        have hneg : Real.sin ((t0 - Real.pi / 3) / 2) = -Real.sin ((Real.pi / 3 - t0) / 2) := by
          rw [← Real.sin_neg]; congr 1; ring
        linarith
      have hsin_le : Real.sin (Real.pi - (t0 + s2) + (t0 - Real.pi / 3) / 2) ≤
          Real.sin (Real.pi - (t0 + s1) + (t0 - Real.pi / 3) / 2) :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hs2.2, ht0.1], by linarith [hs2.1, ht0.2]⟩
          ⟨by linarith [hs1.2, ht0.1], by linarith [hs1.1, ht0.2]⟩
          (by linarith)
      nlinarith
    refine ⟨2 * Real.pi / 3 - t0, ⟨by linarith [ht0.2], by unfold T0; linarith [ht0.1, Real.pi_pos]⟩,
      hI1, antitoneOn_Icc_union hI2 hI3 (by linarith [Real.pi_pos]) (by unfold T0; linarith [ht0.1])⟩

private lemma vesica_isUnimodal : IsUnimodalCurve vesica := by
  refine ⟨γ, T0, ⟨T0_pos, continuous_γ, γ_periodic, γ_injOn, γ_image_eq_frontier⟩, ?_⟩
  intro t0
  set m : ℤ := ⌊t0 / T0⌋
  set r : ℝ := t0 - m * T0
  have hr := rem_mem t0
  have hr0 : 0 ≤ r := hr.1
  have hr_lt : r < 4 * Real.pi / 3 := hr.2
  have hshift : (fun s => dist (γ t0) (γ (t0 + s))) = (fun s => dist (γ r) (γ (r + s))) := by
    funext s
    have h1 : γ t0 = γ r := by
      conv_lhs => rw [show t0 = r + m * T0 by dsimp [r]; ring]
      exact γ_periodic.int_mul m r
    have h2 : γ (t0 + s) = γ (r + s) := by
      conv_lhs => rw [show t0 + s = (r + s) + m * T0 by dsimp [r]; ring]
      exact γ_periodic.int_mul m (r + s)
    rw [h1, h2]
  rw [hshift]
  by_cases hle : r ≤ 2 * Real.pi / 3
  · exact unimodal_right_arc ⟨hr0, hle⟩
  · push Not at hle
    have hhalf : (fun s => dist (γ r) (γ (r + s))) =
        (fun s => dist (γ (r - 2 * Real.pi / 3)) (γ ((r - 2 * Real.pi / 3) + s))) := by
      funext s
      have h1 : γ r = -γ (r - 2 * Real.pi / 3) := by
        conv_lhs => rw [show r = (r - 2 * Real.pi / 3) + 2 * Real.pi / 3 by ring]
        exact γ_half_period _
      have h2 : γ (r + s) = -γ ((r - 2 * Real.pi / 3) + s) := by
        conv_lhs => rw [show r + s = ((r - 2 * Real.pi / 3) + s) + 2 * Real.pi / 3 by ring]
        exact γ_half_period _
      rw [h1, h2, dist_neg_neg]
    rw [hhalf]
    exact unimodal_right_arc ⟨by linarith, by linarith⟩

private lemma disproof_aux :
    ¬ (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
        IsUnimodalCurve K → maxWidth K / Real.sqrt 2 ≤ minWidth K) := by
  intro hall
  have hcomp : IsCompact vesica :=
    (isCompact_closedBall cL 1).inter_right Metric.isClosed_closedBall
  have hconv : Convex ℝ vesica :=
    (convex_closedBall cL 1).inter (convex_closedBall cR 1)
  have hint : (interior vesica).Nonempty := by
    refine ⟨0, ?_⟩
    unfold vesica
    rw [interior_inter, interior_closedBall cL one_ne_zero, interior_closedBall cR one_ne_zero]
    constructor <;> rw [Metric.mem_ball]
    · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) cL ^ 2 = 1 / 4 := by
        rw [dist_sq_eq]; simp [cL, pt_apply_zero, pt_apply_one]; norm_num
      nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := cL)]
    · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) cR ^ 2 = 1 / 4 := by
        rw [dist_sq_eq]; simp [cR, pt_apply_zero, pt_apply_one]; norm_num
      nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := cR)]
  have hineq := hall vesica hcomp hconv hint vesica_isUnimodal
  -- Unit vectors e1 = (1, 0), e2 = (0, 1)
  let e1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨pt 1 0, by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖pt 1 0‖ ^ 2 = 1 := by
        rw [← dist_zero_right, dist_sq_eq]; simp [pt_apply_zero, pt_apply_one]
      nlinarith [norm_nonneg (pt 1 0)]⟩
  let e2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨pt 0 1, by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖pt 0 1‖ ^ 2 = 1 := by
        rw [← dist_zero_right, dist_sq_eq]; simp [pt_apply_zero, pt_apply_one]
      nlinarith [norm_nonneg (pt 0 1)]⟩
  -- Boundedness of width for ciInf_le and le_ciSup
  have hwidth_bdd_below : BddBelow (Set.range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      width vesica u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    unfold width
    have hne : ((fun x => ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫) '' vesica).Nonempty :=
      ⟨⟪0, (u : EuclideanSpace ℝ (Fin 2))⟫, 0, interior_subset hint.some_mem |> fun _ => by
        have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ vesica := by
          constructor <;> rw [Metric.mem_closedBall]
          · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) cL ^ 2 = 1 / 4 := by
              rw [dist_sq_eq]; simp [cL, pt_apply_zero, pt_apply_one]; norm_num
            nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := cL)]
          · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) cR ^ 2 = 1 / 4 := by
              rw [dist_sq_eq]; simp [cR, pt_apply_zero, pt_apply_one]; norm_num
            nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := cR)]
        exact h0, rfl⟩
    have hcomp_im : IsCompact ((fun x => ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) :=
      hcomp.image (continuous_id.inner continuous_const)
    obtain ⟨v, hv⟩ := hne
    have hle : sInf ((fun x => ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) ≤
        sSup ((fun x => ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) :=
      (csInf_le hcomp_im.bddBelow hv).trans (le_csSup hcomp_im.bddAbove hv)
    linarith
  have hwidth_bdd_above : BddAbove (Set.range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      width vesica u) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      have := u.2; rwa [Metric.mem_sphere, dist_zero_right] at this
    have hmem_bound : ∀ x ∈ vesica, |⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫| ≤ 2 := by
      intro x hx
      have hxn : ‖x‖ ≤ 2 := by
        have h1 : dist x cL ≤ 1 := hx.1
        have h2 : ‖cL‖ ≤ 1 := by
          have hsq : ‖cL‖ ^ 2 = 1 / 4 := by
            rw [← dist_zero_right, dist_sq_eq]; simp [cL, pt_apply_zero, pt_apply_one]; norm_num
          nlinarith [norm_nonneg cL]
        calc ‖x‖ = dist x 0 := (dist_zero_right x).symm
          _ ≤ dist x cL + dist cL 0 := dist_triangle _ _ _
          _ = dist x cL + ‖cL‖ := by rw [dist_zero_right]
          _ ≤ 2 := by linarith
      calc |⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫|
          ≤ ‖x‖ * ‖(u : EuclideanSpace ℝ (Fin 2))‖ := abs_real_inner_le_norm _ _
        _ ≤ 2 := by rw [hu_norm, mul_one]; exact hxn
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ vesica := by
      constructor <;> rw [Metric.mem_closedBall]
      · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) cL ^ 2 = 1 / 4 := by
          rw [dist_sq_eq]; simp [cL, pt_apply_zero, pt_apply_one]; norm_num
        nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := cL)]
      · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) cR ^ 2 = 1 / 4 := by
          rw [dist_sq_eq]; simp [cR, pt_apply_zero, pt_apply_one]; norm_num
        nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := cR)]
    have hne : ((fun x => ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫) '' vesica).Nonempty :=
      ⟨⟪0, (u : EuclideanSpace ℝ (Fin 2))⟫, 0, h0, rfl⟩
    have hsup : sSup ((fun x => ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) ≤ 2 :=
      csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hmem_bound x hx)).2)
    have hinf : -2 ≤ sInf ((fun x => ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) :=
      le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hmem_bound x hx)).1)
    unfold width
    linarith
  -- Bound minWidth ≤ width vesica e1 ≤ 1
  have hmin : minWidth vesica ≤ 1 := by
    have hle : minWidth vesica ≤ width vesica e1 := ciInf_le hwidth_bdd_below e1
    have hbound : ∀ x ∈ vesica, -1 / 2 ≤ ⟪x, (e1 : EuclideanSpace ℝ (Fin 2))⟫ ∧
        ⟪x, (e1 : EuclideanSpace ℝ (Fin 2))⟫ ≤ 1 / 2 := by
      intro x hx
      have h1 : (x 0 + 1 / 2) ^ 2 + x 1 ^ 2 ≤ 1 := by
        have hd : dist x cL ≤ 1 := Metric.mem_closedBall.mp hx.1
        have h : dist x cL ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := cL)]
        rw [dist_sq_eq] at h; simp [cL, pt_apply_zero, pt_apply_one] at h; linarith
      have h2 : (x 0 - 1 / 2) ^ 2 + x 1 ^ 2 ≤ 1 := by
        have hd : dist x cR ≤ 1 := Metric.mem_closedBall.mp hx.2
        have h : dist x cR ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := cR)]
        rw [dist_sq_eq] at h; simp [cR, pt_apply_zero, pt_apply_one] at h; linarith
      have hinner : ⟪x, (e1 : EuclideanSpace ℝ (Fin 2))⟫ = x 0 := by
        change ⟪x, pt 1 0⟫ = x 0; rw [inner_pt]; ring
      rw [hinner]
      exact ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ vesica := by
      constructor <;> rw [Metric.mem_closedBall]
      · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) cL ^ 2 = 1 / 4 := by
          rw [dist_sq_eq]; simp [cL, pt_apply_zero, pt_apply_one]; norm_num
        nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := cL)]
      · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) cR ^ 2 = 1 / 4 := by
          rw [dist_sq_eq]; simp [cR, pt_apply_zero, pt_apply_one]; norm_num
        nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := cR)]
    have hne : ((fun x => ⟪x, (e1 : EuclideanSpace ℝ (Fin 2))⟫) '' vesica).Nonempty :=
      ⟨⟪0, (e1 : EuclideanSpace ℝ (Fin 2))⟫, 0, h0, rfl⟩
    have hsup : sSup ((fun x => ⟪x, (e1 : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) ≤ 1 / 2 :=
      csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact (hbound x hx).2)
    have hinf : -1 / 2 ≤ sInf ((fun x => ⟪x, (e1 : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) :=
      le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact (hbound x hx).1)
    unfold width at hle
    linarith
  -- Bound maxWidth ≥ width vesica e2 ≥ √3
  have hmax : Real.sqrt 3 ≤ maxWidth vesica := by
    have hge : width vesica e2 ≤ maxWidth vesica := le_ciSup hwidth_bdd_above e2
    have htop : pt 0 (Real.sqrt 3 / 2) ∈ vesica := by
      constructor <;> rw [Metric.mem_closedBall]
      · have hsq : dist (pt 0 (Real.sqrt 3 / 2)) cL ^ 2 = 1 := by
          rw [dist_sq_eq]; simp [cL, pt_apply_zero, pt_apply_one]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        nlinarith [dist_nonneg (x := pt 0 (Real.sqrt 3 / 2)) (y := cL)]
      · have hsq : dist (pt 0 (Real.sqrt 3 / 2)) cR ^ 2 = 1 := by
          rw [dist_sq_eq]; simp [cR, pt_apply_zero, pt_apply_one]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        nlinarith [dist_nonneg (x := pt 0 (Real.sqrt 3 / 2)) (y := cR)]
    have hbot : pt 0 (-(Real.sqrt 3 / 2)) ∈ vesica := by
      constructor <;> rw [Metric.mem_closedBall]
      · have hsq : dist (pt 0 (-(Real.sqrt 3 / 2))) cL ^ 2 = 1 := by
          rw [dist_sq_eq]; simp [cL, pt_apply_zero, pt_apply_one]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        nlinarith [dist_nonneg (x := pt 0 (-(Real.sqrt 3 / 2))) (y := cL)]
      · have hsq : dist (pt 0 (-(Real.sqrt 3 / 2))) cR ^ 2 = 1 := by
          rw [dist_sq_eq]; simp [cR, pt_apply_zero, pt_apply_one]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        nlinarith [dist_nonneg (x := pt 0 (-(Real.sqrt 3 / 2))) (y := cR)]
    have hcomp_im : IsCompact ((fun x => ⟪x, (e2 : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) :=
      hcomp.image (continuous_id.inner continuous_const)
    have hsup : Real.sqrt 3 / 2 ≤ sSup ((fun x => ⟪x, (e2 : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) := by
      refine le_csSup hcomp_im.bddAbove ⟨pt 0 (Real.sqrt 3 / 2), htop, ?_⟩
      change ⟪pt 0 (Real.sqrt 3 / 2), pt 0 1⟫ = Real.sqrt 3 / 2
      rw [inner_pt]; simp [pt_apply_zero, pt_apply_one]
    have hinf : sInf ((fun x => ⟪x, (e2 : EuclideanSpace ℝ (Fin 2))⟫) '' vesica) ≤ -(Real.sqrt 3 / 2) := by
      refine csInf_le hcomp_im.bddBelow ⟨pt 0 (-(Real.sqrt 3 / 2)), hbot, ?_⟩
      change ⟪pt 0 (-(Real.sqrt 3 / 2)), pt 0 1⟫ = -(Real.sqrt 3 / 2)
      rw [inner_pt]; simp [pt_apply_zero, pt_apply_one]
    unfold width at hge
    linarith
  -- Contradiction: √3 / √2 ≤ 1 implies 3 ≤ 2
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 3 / Real.sqrt 2 ≤ 1 := by
    have : Real.sqrt 3 / Real.sqrt 2 ≤ maxWidth vesica / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hmax hsqrt2.le
    linarith
  have h2 : Real.sqrt 3 ≤ Real.sqrt 2 := (div_le_one hsqrt2).mp h1
  have h3 : (3 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  norm_num at h3

end VesicaPiscis

end OMA.S_mo_231062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231062.main) := OMA.S_mo_231062.disproof_aux
