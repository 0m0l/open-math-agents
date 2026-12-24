import OMAStatements.S_mo_363550

/-! Proof idea (Schur test with weight y^(-1/2) plus decay of J₁) follows Giorgio Metafune,
https://mathoverflow.net/a/363574 . The decay |J₁(x)| = O(x^(-1/2)) is proved via a Sonine-type
monotone energy function. -/

namespace OMA.S_mo_363550.Aux

open MeasureTheory

lemma ps_summable (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1 / (k.factorial : ℝ)) (t : ℝ) :
    Summable (fun k => c k * t ^ k) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h1 := hc k
  have : |c k| * |t| ^ k ≤ 1 / (k.factorial : ℝ) * |t| ^ k :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  calc _ ≤ _ := this
    _ = _ := by ring

lemma ps_hasDerivAt (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1 / (k.factorial : ℝ)) (t : ℝ) :
    HasDerivAt (fun x => ∑' k, c k * x ^ k) (∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * t ^ k) t := by
  set R := |t| + 1 with hR
  have hu : Summable (fun n : ℕ => R ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa using Real.summable_pow_div_factorial R
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0:ℝ) R →
      ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ R ^ (n - 1) / ((n - 1).factorial : ℝ) := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    rcases n with _ | n
    · simp <;> positivity
    · have h1 := hc (n + 1)
      simp only [Nat.add_sub_cancel]
      have hy' : |y| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg _) hy.le n
      rw [Nat.factorial_succ, Nat.cast_mul] at h1
      have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have : |c (n+1)| * ((n+1:ℕ):ℝ) ≤ 1 / (n.factorial : ℝ) := by
        rw [le_div_iff₀ hf]
        rw [le_div_iff₀ (by positivity)] at h1
        push_cast at h1 ⊢; nlinarith
      calc |c (n + 1)| * (((n + 1 : ℕ) : ℝ) * |y| ^ n)
          = (|c (n+1)| * ((n+1:ℕ):ℝ)) * |y| ^ n := by ring
        _ ≤ 1 / (n.factorial : ℝ) * R ^ n := by
          apply mul_le_mul this hy' (by positivity) (by positivity)
        _ = _ := by ring
  have hmain := hasDerivAt_tsum_of_isPreconnected (g := fun n x => c n * x ^ n)
    (g' := fun n x => c n * ((n : ℝ) * x ^ (n - 1))) hu Metric.isOpen_ball
    (convex_ball (0:ℝ) R).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (c n)) hbound
    (y₀ := 0) (Metric.mem_ball_self (by positivity)) (by simpa using ps_summable c hc 0)
    (y := t) (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hR]; linarith)
  have hs : Summable (fun n : ℕ => c n * ((n : ℝ) * t ^ (n - 1))) := by
    refine Summable.of_norm_bounded hu (fun n => hbound n t ?_)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hR]; linarith
  have heq : ∑' n : ℕ, c n * ((n : ℝ) * t ^ (n - 1)) = ∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * t ^ k := by
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; ext k; push_cast; ring
  rw [← heq]; exact hmain

/-- the family b_j(t) = ∑ (-1)^k t^k / (k! (k+1+j)!) -/
noncomputable def bc (j k : ℕ) : ℝ := (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1 + j).factorial : ℝ))

noncomputable def bf (j : ℕ) (t : ℝ) : ℝ := ∑' k, bc j k * t ^ k

lemma bc_bound (j k : ℕ) : |bc j k| ≤ 1 / (k.factorial : ℝ) := by
  unfold bc
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  have h1 : (1:ℝ) ≤ ((k + 1 + j).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ (by positivity) hf]; nlinarith

lemma bf_hasDerivAt (j : ℕ) (t : ℝ) : HasDerivAt (bf j) (-(bf (j+1) t)) t := by
  have h := ps_hasDerivAt (bc j) (bc_bound j) t
  unfold bf
  convert h using 1
  rw [← tsum_neg]
  congr 1; ext k
  unfold bc
  have e : k + 1 + 1 + j = k + 1 + (j + 1) := by omega
  rw [e, Nat.factorial_succ k, pow_succ]
  push_cast
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hf2 : (0:ℝ) < (k + 1 + (j+1)).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

lemma bf_ode (t : ℝ) : t * bf 2 t - 2 * bf 1 t + bf 0 t = 0 := by
  unfold bf
  have s0 := ps_summable (bc 0) (bc_bound 0) t
  have s1 := ps_summable (bc 1) (bc_bound 1) t
  have s2 := ps_summable (bc 2) (bc_bound 2) t
  rw [s0.tsum_eq_zero_add, s1.tsum_eq_zero_add]
  have s0' := (summable_nat_add_iff 1).mpr s0
  have s1' := (summable_nat_add_iff 1).mpr s1
  have s2' := s2.mul_left t
  have : ∀ k : ℕ, t * (bc 2 k * t ^ k) - 2 * (bc 1 (k+1) * t ^ (k+1)) + bc 0 (k+1) * t ^ (k+1) = 0 := by
    intro k
    unfold bc
    have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have e1 : k + 2 + 1 = k + 3 := by omega
    have e2 : k + 1 + 1 + 1 = k + 3 := by omega
    have e3 : k + 1 + 1 + 0 = k + 2 := by omega
    have e4 : k + 1 + 2 = k + 3 := by omega
    rw [e3, e4, Nat.factorial_succ (k+2), Nat.factorial_succ (k+1), Nat.factorial_succ k]
    push_cast
    field_simp
    ring
  have hsum : ∑' k : ℕ, (t * (bc 2 k * t ^ k) - 2 * (bc 1 (k+1) * t ^ (k+1)) + bc 0 (k+1) * t ^ (k+1)) = 0 := by
    simp [this]
  rw [(s2'.sub (s1'.mul_left 2)).tsum_add s0', s2'.tsum_sub (s1'.mul_left 2)] at hsum
  simp only [tsum_mul_left] at hsum
  simp only [pow_zero, mul_one, zero_add] at hsum ⊢
  have : bc 0 0 = 1 := by simp [bc]
  have : bc 1 0 = 1/2 := by simp [bc, Nat.factorial]
  linarith


noncomputable def Sf (t : ℝ) : ℝ :=
  8*t*bf 0 t^2 + 3*bf 0 t^2 - 12*t*bf 0 t*bf 1 t + 8*t^2*bf 1 t^2

noncomputable def Ef (t : ℝ) : ℝ := t^3 * Sf t^2 / (16*t-3)^2

lemma Sf_hasDerivAt (t : ℝ) : HasDerivAt Sf
    (8*bf 0 t^2 - 16*bf 0 t*bf 1 t*t - 18*bf 0 t*bf 1 t + 12*bf 0 t*bf 2 t*t
      + 28*bf 1 t^2*t - 16*bf 1 t*bf 2 t*t^2) t := by
  have ha := bf_hasDerivAt 0 t
  have hb := bf_hasDerivAt 1 t
  have hi := hasDerivAt_id t
  have h := ((((hi.const_mul 8).mul (ha.pow 2)).add ((ha.pow 2).const_mul 3)).sub
    (((hi.const_mul 12).mul ha).mul hb)).add (((hi.pow 2).const_mul 8).mul (hb.pow 2))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp [Sf]
  · simp; ring

lemma Sf_nonneg_aux (t : ℝ) (ht : 1 ≤ t) : (16*t-3) * bf 0 t^2 ≤ 2 * Sf t := by
  unfold Sf
  nlinarith [sq_nonneg (3*bf 0 t - 4*t*bf 1 t)]

lemma Ef_hasDerivAt (t : ℝ) (ht : 1 < t) : ∃ d, HasDerivAt Ef d t ∧ d ≤ 0 := by
  have hS := Sf_hasDerivAt t
  have hode := bf_ode t
  have hpos : 0 < 16*t-3 := by linarith
  have hD : (16*t-3)^2 ≠ 0 := ne_of_gt (by positivity)
  have hN := ((hasDerivAt_id t).pow 3).mul (hS.pow 2)
  have hDn := (((hasDerivAt_id t).const_mul 16).sub_const 3).pow 2
  have h := hN.div hDn hD
  have e : Ef = id ^ 3 * Sf ^ 2 / (fun x => 16 * id x - 3) ^ 2 := by funext x; simp [Ef]
  refine ⟨_, e ▸ h, ?_⟩
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  set a := bf 0 t
  set b := bf 1 t
  set c := bf 2 t
  have hS0 : 0 ≤ Sf t := by nlinarith [Sf_nonneg_aux t ht.le, sq_nonneg a]
  have hP : 0 ≤ 3*t^2*(4*b*t-3*a)^2*(16*t-3)*Sf t := by positivity
  unfold Sf at hP ⊢
  linear_combination (-8*t^3*(-3*a + 4*b*t)*(16*t - 3)^2*(8*a^2*t + 3*a^2 - 12*a*b*t + 8*b^2*t^2)) * hode + hP

lemma Ef_anti : AntitoneOn Ef (Set.Ici 1) := by
  have hcont : ∀ t, 1 ≤ t → ContinuousAt Ef t := by
    intro t ht
    have hS := (Sf_hasDerivAt t).continuousAt
    have : (16*t-3)^2 ≠ 0 := by
      have : 0 < 16*t-3 := by linarith
      positivity
    unfold Ef
    exact ((continuousAt_id.pow 3).mul (hS.pow 2)).div
      (((continuousAt_id.const_mul 16).sub continuousAt_const).pow 2) this
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => if h : 1 < t then
      Classical.choose (Ef_hasDerivAt t h) else 0) (convex_Ici 1)
  · intro t ht; exact (hcont t ht).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    simp only [dif_pos (show 1 < t from ht)]
    exact (Classical.choose_spec (Ef_hasDerivAt t ht)).1.hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    simp only [dif_pos (show 1 < t from ht)]
    exact (Classical.choose_spec (Ef_hasDerivAt t ht)).2

lemma decay (t : ℝ) (ht : 1 ≤ t) : t^3 * bf 0 t^4 ≤ 4 * Ef 1 := by
  have h1 := Ef_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hS := Sf_nonneg_aux t ht
  have hpos : 0 < 16*t-3 := by linarith
  have hS0 : 0 ≤ (16*t-3) * bf 0 t^2 := by positivity
  have h2 : ((16*t-3) * bf 0 t^2)^2 ≤ (2 * Sf t)^2 := pow_le_pow_left₀ hS0 hS 2
  have h3 : t^3 * ((16*t-3) * bf 0 t^2)^2 ≤ t^3 * (2*Sf t)^2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : t^3 * bf 0 t^4 ≤ 4 * Ef t := by
    unfold Ef
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  linarith

lemma bf0_cont : Continuous (bf 0) :=
  continuous_iff_continuousAt.mpr fun t => (bf_hasDerivAt 0 t).continuousAt

lemma kernel_eq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : besselKernel x y = bf 0 (x * y) := by
  have hxy : 0 < x * y := mul_pos hx hy
  unfold besselKernel
  rw [if_neg hxy.ne']
  set s := Real.sqrt (x * y) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hxy
  have hss : s ^ 2 = x * y := Real.sq_sqrt hxy.le
  rw [← hss]
  unfold besselJ1 bf bc
  rw [div_eq_iff hs0.ne', ← tsum_mul_right]
  congr 1; ext k
  rw [show 2 * s / 2 = s by ring]
  simp only [add_zero]
  rw [pow_succ, ← pow_mul]
  ring

lemma bf0_bound_small : ∃ B, ∀ s ∈ Set.Icc (0:ℝ) 1, |bf 0 s| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    bf0_cont.continuousOn
  exact ⟨C, fun s hs => by simpa [Real.norm_eq_abs] using hC s hs⟩

lemma integ_small : IntegrableOn (fun s : ℝ => |bf 0 s| * s ^ (-(1/2):ℝ)) (Set.Ioc 0 1) := by
  obtain ⟨B, hB⟩ := bf0_bound_small
  have hr : IntegrableOn (fun s : ℝ => s ^ (-(1/2):ℝ)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine Integrable.mono' (hr.const_mul B) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (bf0_cont.abs.continuousOn).mul ?_
    intro s hs
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hs.1.ne')).continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have h1 := hB s ⟨hs.1.le, hs.2⟩
    have h2 : 0 ≤ s ^ (-(1/2):ℝ) := Real.rpow_nonneg hs.1.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right h1 h2

lemma Ef1_nonneg : 0 ≤ Ef 1 := by unfold Ef; positivity

lemma large_bound (s : ℝ) (hs : 1 ≤ s) :
    |bf 0 s| * s ^ (-(1/2):ℝ) ≤ (4 * Ef 1 + 1) * s ^ (-(5/4):ℝ) := by
  set M := 4 * Ef 1 + 1
  have hM : 1 ≤ M := by have := Ef1_nonneg; simp only [M]; linarith
  have hd := decay s hs
  have hs0 : 0 < s := by linarith
  set q := s ^ ((1/4):ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hs0 _
  have hq4 : q ^ 4 = s := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have e1 : s ^ (-(1/2):ℝ) = (q^2)⁻¹ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_neg hs0.le]; norm_num
  have e2 : s ^ (-(5/4):ℝ) = (q^5)⁻¹ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_neg hs0.le]; norm_num
  rw [e1, e2]
  have key : |bf 0 s| * q^3 ≤ M := by
    have h4 : (|bf 0 s| * q^3)^4 ≤ M^4 := by
      have : (|bf 0 s| * q^3)^4 = (q^4)^3 * bf 0 s^4 := by
        rw [mul_pow, ← pow_mul, pow_abs, abs_of_nonneg (by positivity : 0 ≤ bf 0 s ^ 4)]; ring
      rw [this, hq4]
      have : M ≤ M^4 := by nlinarith [pow_le_pow_right₀ hM (show 1 ≤ 4 by norm_num)]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) h4
  rw [mul_inv_le_iff₀ (by positivity)]
  calc |bf 0 s| = |bf 0 s| * q^3 * (q^5)⁻¹ * q^2 := by field_simp
    _ ≤ M * (q^5)⁻¹ * q^2 := by gcongr

lemma integ_large : IntegrableOn (fun s : ℝ => |bf 0 s| * s ^ (-(1/2):ℝ)) (Set.Ioi 1) := by
  have hr : IntegrableOn (fun s : ℝ => s ^ (-(5/4):ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  refine Integrable.mono' (hr.const_mul (4 * Ef 1 + 1)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (bf0_cont.abs.continuousOn).mul ?_
    intro s hs
    exact (Real.continuousAt_rpow_const _ _
      (Or.inl (ne_of_gt (lt_trans one_pos hs)))).continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
    have h2 : 0 ≤ s ^ (-(1/2):ℝ) := Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hs]) _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact large_bound s (le_of_lt hs)

lemma integ_all : IntegrableOn (fun s : ℝ => |bf 0 s| * s ^ (-(1/2):ℝ)) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact integ_small.union integ_large

noncomputable def Gk (s : ℝ) : ENNReal := ‖bf 0 s‖ₑ
noncomputable def wt (s : ℝ) : ENNReal := ENNReal.ofReal (s ^ (-(1/2):ℝ))
noncomputable def vt (s : ℝ) : ENNReal := ENNReal.ofReal (s ^ ((1/2):ℝ))
noncomputable def Cst : ENNReal := ∫⁻ s, Gk s * wt s ∂muPos

lemma Gk_meas : Measurable Gk := bf0_cont.measurable.enorm
lemma wt_meas : Measurable wt := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
lemma vt_meas : Measurable vt := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)

lemma wt_vt (y : ℝ) (hy : 0 < y) : wt y * vt y = 1 := by
  unfold wt vt
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _), ← Real.rpow_add hy]
  norm_num

lemma Cst_lt_top : Cst < ⊤ := by
  have h := integ_all.hasFiniteIntegral
  unfold HasFiniteIntegral at h
  unfold Cst
  have e : (∫⁻ s, Gk s * wt s ∂muPos) =
      ∫⁻ a in Set.Ioi 0, ‖|bf 0 a| * a ^ (-(1/2):ℝ)‖ₑ := by
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    have hs : (0:ℝ) < s := hs
    beta_reduce
    rw [enorm_mul, Real.enorm_abs, Real.enorm_of_nonneg (Real.rpow_nonneg hs.le _)]
    rfl
  rw [e]; exact h

lemma scale (x : ℝ) (hx : 0 < x) (h : ℝ → ENNReal) :
    ∫⁻ y, h (x*y) ∂muPos = ENNReal.ofReal x⁻¹ * ∫⁻ s, h s ∂muPos := by
  simp only [muPos]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have : (Set.Ioi (0:ℝ)).indicator (fun y => h (x*y)) = fun y => (Set.Ioi 0).indicator h (x*y) := by
    funext y
    simp only [Set.indicator, Set.mem_Ioi]
    have : (0 < x*y ↔ 0 < y) := ⟨fun h => pos_of_mul_pos_right h hx.le, fun h => mul_pos hx h⟩
    simp only [this]
  rw [this, ← (measurableEmbedding_mulLeft₀ hx.ne').lintegral_map, Real.map_volume_mul_left hx.ne',
    lintegral_smul_measure, abs_of_pos (inv_pos.mpr hx), smul_eq_mul]

lemma Aint (x : ℝ) (hx : 0 < x) : ∫⁻ y, Gk (x*y) * wt y ∂muPos = wt x * Cst := by
  have h := scale x hx (fun s => Gk s * wt (x⁻¹ * s))
  simp only [inv_mul_cancel_left₀ hx.ne'] at h
  rw [h]
  have h2 : ∫⁻ s, Gk s * wt (x⁻¹ * s) ∂muPos = ∫⁻ s, ENNReal.ofReal (x ^ ((1/2):ℝ)) * (Gk s * wt s) ∂muPos := by
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    have hs : (0:ℝ) < s := hs
    unfold wt
    beta_reduce
    rw [Real.mul_rpow (inv_nonneg.mpr hx.le) hs.le, Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv,
      ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    ring
  rw [h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
  unfold wt
  congr 2
  rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
  norm_num

lemma Gx_meas (x : ℝ) : Measurable fun y => Gk (x*y) :=
  Gk_meas.comp (measurable_const.mul measurable_id)

lemma half_sq (a : ENNReal) : (a ^ ((1/2):ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma cs (x : ℝ) (hx : 0 < x) (φ : ℝ → ENNReal) (hφ : AEMeasurable φ muPos) :
    (∫⁻ y, Gk (x*y) * φ y ∂muPos)^2 ≤
      (∫⁻ y, Gk (x*y) * wt y ∂muPos) * ∫⁻ y, Gk (x*y) * vt y * φ y^2 ∂muPos := by
  have hf : AEMeasurable (fun y => Gk (x*y) * wt y) muPos :=
    ((Gx_meas x).mul wt_meas).aemeasurable
  have hg : AEMeasurable (fun y => Gk (x*y) * vt y * φ y^2) muPos :=
    (((Gx_meas x).mul vt_meas).aemeasurable).mul (hφ.pow_const 2)
  have h := ENNReal.lintegral_mul_norm_pow_le hf hg (p := 1/2) (q := 1/2) (by norm_num) (by norm_num)
    (by norm_num)
  have heq : ∫⁻ y, Gk (x*y) * φ y ∂muPos =
      ∫⁻ y, (Gk (x*y) * wt y) ^ ((1/2):ℝ) * (Gk (x*y) * vt y * φ y^2) ^ ((1/2):ℝ) ∂muPos := by
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
    have hy : (0:ℝ) < y := hy
    beta_reduce
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    have : Gk (x*y) * wt y * (Gk (x*y) * vt y * φ y^2) = (Gk (x*y) * φ y)^2 := by
      calc _ = (Gk (x*y) * φ y)^2 * (wt y * vt y) := by ring
        _ = _ := by rw [wt_vt y hy, mul_one]
    rw [this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [heq]
  calc _ ≤ ((∫⁻ y, Gk (x*y) * wt y ∂muPos) ^ ((1/2):ℝ) *
        (∫⁻ y, Gk (x*y) * vt y * φ y^2 ∂muPos) ^ ((1/2):ℝ))^2 := by gcongr
    _ = _ := by rw [mul_pow, half_sq, half_sq]

lemma schur (φ : ℝ → ENNReal) (hφ : AEMeasurable φ muPos) :
    ∫⁻ x, (∫⁻ y, Gk (x*y) * φ y ∂muPos)^2 ∂muPos ≤ Cst^2 * ∫⁻ y, φ y^2 ∂muPos := by
  have hC := Cst_lt_top.ne
  calc ∫⁻ x, (∫⁻ y, Gk (x*y) * φ y ∂muPos)^2 ∂muPos
      ≤ ∫⁻ x, Cst * ∫⁻ y, wt x * (Gk (x*y) * vt y * φ y^2) ∂muPos ∂muPos := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
        have hx : (0:ℝ) < x := hx
        refine (cs x hx φ hφ).trans (le_of_eq ?_)
        rw [Aint x hx, lintegral_const_mul' (wt x) _ (by simp [wt])]
        ring
    _ = Cst * ∫⁻ y, ∫⁻ x, wt x * (Gk (x*y) * vt y * φ y^2) ∂muPos ∂muPos := by
        rw [lintegral_const_mul' _ _ hC, lintegral_lintegral_swap]
        have h1 : AEMeasurable (fun p : ℝ × ℝ => wt p.1 * (Gk (p.1*p.2) * vt p.2))
            (muPos.prod muPos) :=
          (wt_meas.comp measurable_fst).mul ((Gk_meas.comp (measurable_fst.mul measurable_snd)).mul
            (vt_meas.comp measurable_snd)) |>.aemeasurable
        have h2 : AEMeasurable (fun p : ℝ × ℝ => φ p.2 ^ 2) (muPos.prod muPos) :=
          (hφ.pow_const 2).comp_snd
        have := h1.mul h2
        refine this.congr (Filter.Eventually.of_forall fun p => ?_)
        simp only [Function.uncurry, Pi.mul_apply]
        ring
    _ = Cst * ∫⁻ y, (wt y * Cst) * (vt y * φ y^2) ∂muPos := by
        congr 1
        refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
        have hy : (0:ℝ) < y := hy
        beta_reduce
        rw [← Aint y hy, ← lintegral_mul_const (vt y * φ y ^ 2)
          (f := fun x => Gk (y*x) * wt x) ((Gx_meas y).mul wt_meas)]
        congr 1; funext x
        rw [mul_comm y x]; ring
    _ = Cst * ∫⁻ y, Cst * φ y^2 ∂muPos := by
        congr 1
        refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
        have hy : (0:ℝ) < y := hy
        calc wt y * Cst * (vt y * φ y^2) = (wt y * vt y) * (Cst * φ y^2) := by ring
          _ = _ := by rw [wt_vt y hy, one_mul]
    _ = _ := by rw [lintegral_const_mul' _ _ hC]; ring

lemma eLp2 (g : ℝ → ℝ) : eLpNorm g 2 muPos ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂muPos := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

noncomputable def Top (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, bf 0 (x*y) * f y ∂muPos

lemma bfx_cont (x : ℝ) : Continuous fun y => bf 0 (x*y) :=
  bf0_cont.comp (continuous_const.mul continuous_id)

lemma bfprod_cont : Continuous fun p : ℝ × ℝ => bf 0 (p.1*p.2) :=
  bf0_cont.comp (continuous_fst.mul continuous_snd)

lemma I_eq (f : ℝ → ℝ) (x : ℝ) :
    ∫⁻ y, ‖bf 0 (x*y) * f y‖ₑ ∂muPos = ∫⁻ y, Gk (x*y) * ‖f y‖ₑ ∂muPos := by
  simp only [enorm_mul, Gk]

lemma key_bound (f : ℝ → ℝ) (hf : MemLp f 2 muPos) :
    ∫⁻ x, (∫⁻ y, ‖bf 0 (x*y) * f y‖ₑ ∂muPos)^2 ∂muPos ≤ (Cst * eLpNorm f 2 muPos)^2 := by
  simp_rw [I_eq]
  refine (schur _ hf.1.enorm).trans ?_
  rw [mul_pow, eLp2]

lemma ae_integrable (f : ℝ → ℝ) (hf : MemLp f 2 muPos) :
    ∀ᵐ x ∂muPos, Integrable (fun y => bf 0 (x*y) * f y) muPos := by
  have hmeas : AEMeasurable (fun x => (∫⁻ y, ‖bf 0 (x*y) * f y‖ₑ ∂muPos)^2) muPos := by
    refine (AEMeasurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => ‖bf 0 (p.1*p.2) * f p.2‖ₑ) ?_).pow_const 2
    exact (bfprod_cont.aestronglyMeasurable.mul hf.1.comp_snd).enorm
  have hfin : ∫⁻ x, (∫⁻ y, ‖bf 0 (x*y) * f y‖ₑ ∂muPos)^2 ∂muPos ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top Cst_lt_top.ne hf.eLpNorm_ne_top))
      (key_bound f hf)
  filter_upwards [ae_lt_top' hmeas hfin] with x hx
  refine ⟨(bfx_cont x).aestronglyMeasurable.mul hf.1, ?_⟩
  unfold HasFiniteIntegral
  have : (∫⁻ y, ‖bf 0 (x*y) * f y‖ₑ ∂muPos) ≠ ⊤ := by
    intro h; rw [h] at hx; simp at hx
  exact this.lt_top

lemma top_memLp (f : ℝ → ℝ) (hf : MemLp f 2 muPos) :
    MemLp (Top f) 2 muPos ∧ eLpNorm (Top f) 2 muPos ≤ Cst * eLpNorm f 2 muPos := by
  have hm : AEStronglyMeasurable (Top f) muPos :=
    (bfprod_cont.aestronglyMeasurable.mul hf.1.comp_snd).integral_prod_right'
  have hle : eLpNorm (Top f) 2 muPos ≤ Cst * eLpNorm f 2 muPos := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLp2]
    refine le_trans (lintegral_mono fun x => ?_) (key_bound f hf)
    gcongr
    exact enorm_integral_le_lintegral_enorm _
  exact ⟨⟨hm, lt_of_le_of_lt hle (ENNReal.mul_lt_top Cst_lt_top hf.eLpNorm_lt_top)⟩, hle⟩

lemma Top_add (f g : Lp ℝ 2 muPos) : Top ⇑(f+g) =ᵐ[muPos] Top ⇑f + Top ⇑g := by
  filter_upwards [ae_integrable f (Lp.memLp f), ae_integrable g (Lp.memLp g)] with x hfx hgx
  simp only [Top, Pi.add_apply]
  rw [← integral_add hfx hgx]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, mul_add]

lemma Top_smul (c : ℝ) (f : Lp ℝ 2 muPos) : Top ⇑(c • f) =ᵐ[muPos] c • Top ⇑f := by
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Top, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]; ring

noncomputable def Tlin : Lp ℝ 2 muPos →ₗ[ℝ] Lp ℝ 2 muPos where
  toFun f := (top_memLp f (Lp.memLp f)).1.toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (top_memLp _ (Lp.memLp (f+g))).1,
      Lp.coeFn_add ((top_memLp f (Lp.memLp f)).1.toLp _) ((top_memLp g (Lp.memLp g)).1.toLp _),
      MemLp.coeFn_toLp (top_memLp f (Lp.memLp f)).1, MemLp.coeFn_toLp (top_memLp g (Lp.memLp g)).1,
      Top_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (top_memLp _ (Lp.memLp (c • f))).1,
      Lp.coeFn_smul c ((top_memLp f (Lp.memLp f)).1.toLp _),
      MemLp.coeFn_toLp (top_memLp f (Lp.memLp f)).1, Top_smul c f] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]

lemma Tlin_bound (f : Lp ℝ 2 muPos) : ‖Tlin f‖ ≤ Cst.toReal * ‖f‖ := by
  show ‖(top_memLp f (Lp.memLp f)).1.toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top Cst_lt_top.ne (Lp.eLpNorm_ne_top f))
    (top_memLp f (Lp.memLp f)).2

end OMA.S_mo_363550.Aux

theorem OMA.solution : type_of% @OMA.S_mo_363550.main := by
  open OMA.S_mo_363550 OMA.S_mo_363550.Aux MeasureTheory in
  refine ⟨Tlin.mkContinuous Cst.toReal Tlin_bound, fun f => ?_⟩
  have h1 : (Tlin.mkContinuous Cst.toReal Tlin_bound f) =ᵐ[muPos] Top f :=
    MemLp.coeFn_toLp (top_memLp f (Lp.memLp f)).1
  filter_upwards [h1, ae_integrable f (Lp.memLp f), ae_restrict_mem measurableSet_Ioi]
    with x hx hint hxpos
  have hk : ∀ᵐ y ∂muPos, besselKernel x y * f y = bf 0 (x*y) * f y :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by rw [kernel_eq x y hxpos hy]
  exact ⟨hint.congr (hk.mono fun y h => h.symm), by rw [hx, Aux.Top]; exact (integral_congr_ae hk).symm⟩
