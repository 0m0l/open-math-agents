import OMAStatements.S_mo_226422

open Complex Filter Topology Metric Set Polynomial
open scoped Real

namespace OMA.P_mo_226422

/-- One quadratic iteration `z ↦ z^2 + c`. -/
def P (c z : ℂ) : ℂ := z ^ 2 + c

/-- Two quadratic iterations `z ↦ (z^2 + c)^2 + c`. -/
def Q (c z : ℂ) : ℂ := P c (P c z)

lemma P_iterate_two (c : ℂ) (n : ℕ) (z : ℂ) :
    (P c)^[2 * n] z = (Q c)^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hmul : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [hmul, Function.iterate_add_apply, Function.iterate_succ_apply]
    simpa [Q] using ih (Q c z)

lemma differentiable_P (c : ℂ) : Differentiable ℂ (P c) :=
  (differentiable_pow 2).add (differentiable_const c)

lemma differentiable_P_iterate (c : ℂ) (n : ℕ) : Differentiable ℂ ((P c)^[n]) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (differentiable_P c).comp ih

lemma differentiable_Q (c : ℂ) : Differentiable ℂ (Q c) :=
  (differentiable_P c).comp (differentiable_P c)

lemma differentiable_Q_iterate (c : ℂ) (n : ℕ) : Differentiable ℂ ((Q c)^[n]) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (differentiable_Q c).comp ih

lemma hasDerivAt_P (c z : ℂ) : HasDerivAt (P c) (2 * z) z := by
  have h := (hasDerivAt_pow 2 z).add_const c
  have hval : ((2 : ℕ) : ℂ) * z ^ (2 - 1) = 2 * z := by norm_num
  rw [hval] at h
  exact h

lemma norm_one_add_pow_sub_one_le (h : ℂ) (n : ℕ) :
    ‖(1 + h) ^ n - 1‖ ≤ (n : ℝ) * (1 + ‖h‖) ^ n * ‖h‖ := by
  induction n with
  | zero => simp
  | succ n ihn =>
    have h1h : ‖1 + h‖ ≤ 1 + ‖h‖ := by simpa using norm_add_le (1 : ℂ) h
    have hge1 : (1 : ℝ) ≤ (1 + ‖h‖) ^ (n + 1) := one_le_pow₀ (by linarith [norm_nonneg h])
    have hstep1 : ‖(1 + h) ^ n - 1‖ * ‖1 + h‖ ≤ ((n : ℝ) * (1 + ‖h‖) ^ n * ‖h‖) * (1 + ‖h‖) :=
      mul_le_mul ihn h1h (norm_nonneg _) (by positivity)
    have hstep2 : ‖h‖ ≤ 1 * (1 + ‖h‖) ^ (n + 1) * ‖h‖ := by
      have := mul_le_mul_of_nonneg_right hge1 (norm_nonneg h)
      linarith
    calc ‖(1 + h) ^ (n + 1) - 1‖
        = ‖((1 + h) ^ n - 1) * (1 + h) + h‖ := by ring_nf
      _ ≤ ‖(1 + h) ^ n - 1‖ * ‖1 + h‖ + ‖h‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ((n : ℝ) * (1 + ‖h‖) ^ n * ‖h‖) * (1 + ‖h‖) + 1 * (1 + ‖h‖) ^ (n + 1) * ‖h‖ :=
          add_le_add hstep1 hstep2
      _ = ((n + 1 : ℕ) : ℝ) * (1 + ‖h‖) ^ (n + 1) * ‖h‖ := by push_cast; rw [pow_succ]; ring

/-! ### Module 1: Escape Criterion and Basic Properties of the Mandelbrot Set -/

lemma norm_P_ge_add {c z : ℂ} {ε : ℝ} (_hε : 0 < ε) (h2 : 2 ≤ ‖z‖) (hc : ‖c‖ + ε ≤ ‖z‖) :
    ‖z‖ + ε ≤ ‖P c z‖ := by
  have h1 : ‖z‖ ^ 2 - ‖c‖ ≤ ‖z ^ 2 + c‖ := by
    have := norm_sub_norm_le (z ^ 2) (-c)
    simpa [sub_neg_eq_add, norm_neg, norm_pow] using this
  have hsq : ‖z‖ + ‖c‖ + ε ≤ ‖z‖ ^ 2 := by nlinarith
  simp only [P]; linarith [h1, hsq]

lemma norm_P_iterate_ge {c z : ℂ} {ε : ℝ} (hε : 0 < ε) (h2 : 2 ≤ ‖z‖) (hc : ‖c‖ + ε ≤ ‖z‖) :
    ∀ k : ℕ, ‖z‖ + (k : ℝ) * ε ≤ ‖(P c)^[k] z‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hzk2 : 2 ≤ ‖(P c)^[k] z‖ := by
      have : 0 ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg k) hε.le
      linarith
    have hzkc : ‖c‖ + ε ≤ ‖(P c)^[k] z‖ := by
      have : 0 ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg k) hε.le
      linarith
    have hstep := norm_P_ge_add hε hzk2 hzkc
    push_cast
    linarith

lemma norm_le_two_of_mem_mandelbrot {c : ℂ} (hc : c ∈ OMA.S_mo_226422.mandelbrot) :
    ∀ n : ℕ, ‖(P c)^[n] 0‖ ≤ 2 := by
  rcases hc with ⟨R, hR⟩
  have hnormc : ‖c‖ ≤ 2 := by
    by_contra hgt
    push Not at hgt
    set ε : ℝ := ‖c‖ - 2
    have hε : 0 < ε := by linarith
    have hz1 : (P c)^[1] 0 = c := by simp [P]
    have hz2_ge : ‖c‖ + ε ≤ ‖(P c)^[2] 0‖ := by
      have hsub : ‖c‖ ^ 2 - ‖c‖ ≤ ‖c ^ 2 + c‖ := by
        have := norm_sub_norm_le (c ^ 2) (-c)
        simpa [sub_neg_eq_add, norm_neg, norm_pow] using this
      have h2 : (P c)^[2] 0 = c ^ 2 + c := by simp [P]
      rw [h2]
      nlinarith
    have h2ge : 2 ≤ ‖(P c)^[2] 0‖ := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((R - ‖(P c)^[2] 0‖) / ε)
    have hgrow := norm_P_iterate_ge hε h2ge hz2_ge k
    have hcomb : (P c)^[k] ((P c)^[2] 0) = (P c)^[k + 2] 0 := by
      rw [← Function.iterate_add_apply]
    rw [hcomb] at hgrow
    have hbound : ‖(P c)^[k + 2] 0‖ ≤ R := hR (k + 2)
    have : R < ‖(P c)^[2] 0‖ + (k : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hk
      linarith
    linarith
  intro n
  by_contra hgt
  push Not at hgt
  set ε : ℝ := ‖(P c)^[n] 0‖ - 2
  have hε : 0 < ε := by linarith
  have h2ge : 2 ≤ ‖(P c)^[n] 0‖ := by linarith
  have hcge : ‖c‖ + ε ≤ ‖(P c)^[n] 0‖ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((R - ‖(P c)^[n] 0‖) / ε)
  have hgrow := norm_P_iterate_ge hε h2ge hcge k
  have hcomb : (P c)^[k] ((P c)^[n] 0) = (P c)^[k + n] 0 := by
    rw [← Function.iterate_add_apply]
  rw [hcomb] at hgrow
  have hbound : ‖(P c)^[k + n] 0‖ ≤ R := hR (k + n)
  have : R < ‖(P c)^[n] 0‖ + (k : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hk
    linarith
  linarith

lemma mem_mandelbrot_iff (c : ℂ) :
    c ∈ OMA.S_mo_226422.mandelbrot ↔ ∀ n : ℕ, ‖(P c)^[n] 0‖ ≤ 2 :=
  ⟨norm_le_two_of_mem_mandelbrot, fun h => ⟨2, h⟩⟩

lemma continuous_P_iterate_zero (n : ℕ) : Continuous (fun c : ℂ => (P c)^[n] 0) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hEq : (fun c : ℂ => (P c)^[n + 1] 0) = fun c => ((P c)^[n] 0) ^ 2 + c := by
      ext c
      rw [Function.iterate_succ_apply']
      rfl
    rw [hEq]
    exact (ih.pow 2).add continuous_id

lemma isClosed_mandelbrot : IsClosed OMA.S_mo_226422.mandelbrot := by
  have hEq : OMA.S_mo_226422.mandelbrot = ⋂ n : ℕ, {c : ℂ | ‖(P c)^[n] 0‖ ≤ 2} := by
    ext c
    simp [mem_mandelbrot_iff]
  rw [hEq]
  exact isClosed_iInter fun n => isClosed_le (continuous_P_iterate_zero n).norm continuous_const

lemma isOpen_compl_mandelbrot : IsOpen (OMA.S_mo_226422.mandelbrotᶜ) :=
  isClosed_mandelbrot.isOpen_compl

lemma tendsto_norm_P_iterate_of_not_mem {c : ℂ} (hc : c ∉ OMA.S_mo_226422.mandelbrot) :
    Tendsto (fun n : ℕ => ‖(P c)^[n] 0‖) atTop atTop := by
  rw [mem_mandelbrot_iff] at hc
  push Not at hc
  have hex : ∃ n₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧ 2 ≤ ‖(P c)^[n₀] 0‖ ∧ ‖c‖ + ε ≤ ‖(P c)^[n₀] 0‖ := by
    by_cases hle : ‖c‖ ≤ 2
    · rcases hc with ⟨n₀, hn₀⟩
      exact ⟨n₀, ‖(P c)^[n₀] 0‖ - 2, by linarith, by linarith, by linarith⟩
    · push Not at hle
      refine ⟨2, ‖c‖ - 2, by linarith, ?_, ?_⟩
      · have hsub : ‖c‖ ^ 2 - ‖c‖ ≤ ‖c ^ 2 + c‖ := by
          have := norm_sub_norm_le (c ^ 2) (-c)
          simpa [sub_neg_eq_add, norm_neg, norm_pow] using this
        have h2 : (P c)^[2] 0 = c ^ 2 + c := by simp [P]
        rw [h2]; nlinarith
      · have hsub : ‖c‖ ^ 2 - ‖c‖ ≤ ‖c ^ 2 + c‖ := by
          have := norm_sub_norm_le (c ^ 2) (-c)
          simpa [sub_neg_eq_add, norm_neg, norm_pow] using this
        have h2 : (P c)^[2] 0 = c ^ 2 + c := by simp [P]
        rw [h2]; nlinarith
  rcases hex with ⟨n₀, ε, hε, h2, hcε⟩
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt ((B - ‖(P c)^[n₀] 0‖) / ε)
  refine ⟨n₀ + K, fun n hn => ?_⟩
  have hsub : n = (n - n₀) + n₀ := by omega
  rw [hsub, Function.iterate_add_apply]
  have hgrow := norm_P_iterate_ge hε h2 hcε (n - n₀)
  have hKne : (K : ℝ) ≤ ((n - n₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ n - n₀)
  have hB : B < ‖(P c)^[n₀] 0‖ + (K : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hK
    linarith
  have hmul : (K : ℝ) * ε ≤ ((n - n₀ : ℕ) : ℝ) * ε := mul_le_mul_of_nonneg_right hKne hε.le
  linarith

/-! ### Module 2: Holomorphic Square Root on a Disk & Elementary Fatou's Theorem -/

lemma exists_holomorphic_sqrt_on_ball {z₀ b : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball z₀ δ))
    (hFne : ∀ w ∈ ball z₀ δ, F w ≠ 0) (hb : b ^ 2 = F z₀) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (ball z₀ δ) ∧ S z₀ = b ∧
      ∀ w ∈ ball z₀ δ, (S w) ^ 2 = F w := by
  let G : ℂ → ℂ := fun w => deriv F w / F w
  have hG : DifferentiableOn ℂ G (ball z₀ δ) :=
    (hF.deriv isOpen_ball).div hF hFne
  let a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G z₀
  let L : ℂ → ℂ := fun w => ∑' n : ℕ, (a n / ((n : ℂ) + 1)) * (w - z₀) ^ (n + 1)
  have hL0 : L z₀ = 0 := by simp [L]
  have hLderiv : ∀ w ∈ ball z₀ δ, HasDerivAt L (G w) w := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    set r₁ : ℝ := (‖w - z₀‖ + δ) / 2 with hr₁_def
    set r₂ : ℝ := (r₁ + δ) / 2 with hr₂_def
    have hr₁_pos : 0 < r₁ := by have := norm_nonneg (w - z₀); linarith
    have hr₁_lt_r₂ : r₁ < r₂ := by linarith
    have hr₂_pos : 0 < r₂ := by linarith
    have hr₂_lt_δ : r₂ < δ := by linarith
    have hw_r₁ : w ∈ ball z₀ r₁ := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hcl_sub : closedBall z₀ r₂ ⊆ ball z₀ δ := closedBall_subset_ball hr₂_lt_δ
    have hG_diff : DiffContOnCl ℂ G (ball z₀ r₂) := by
      have hsub : closure (ball z₀ r₂) ⊆ ball z₀ δ :=
        closure_ball_subset_closedBall.trans hcl_sub
      exact (hG.mono hsub).diffContOnCl
    have hG_cont_sph : ContinuousOn (fun z => ‖G z‖) (sphere z₀ r₂) :=
      (hG.continuousOn.mono (sphere_subset_closedBall.trans hcl_sub)).norm
    obtain ⟨M, hM⟩ := (isCompact_sphere z₀ r₂).exists_bound_of_continuousOn
      (hG.continuousOn.mono (sphere_subset_closedBall.trans hcl_sub))
    set M' : ℝ := max M 0
    have hM'_nonneg : 0 ≤ M' := le_max_right M 0
    have hG_sph : ∀ z ∈ sphere z₀ r₂, ‖G z‖ ≤ M' := fun z hz => (hM z hz).trans (le_max_left M 0)
    have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ M' / r₂ ^ n := by
      intro n
      have hcb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr₂_pos hG_diff hG_sph
      have hfact : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hnorm : ‖a n‖ = (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n G z₀‖ := by
        simp [a, norm_inv]
      rw [hnorm]
      calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n G z₀‖
          ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * M' / r₂ ^ n) := by
            exact mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr hfact.le)
        _ = M' / r₂ ^ n := by field_simp [hfact.ne']
    let u : ℕ → ℝ := fun n => M' * (r₁ / r₂) ^ n
    have hu : Summable u := by
      have hlt : r₁ / r₂ < 1 := (div_lt_one hr₂_pos).mpr hr₁_lt_r₂
      have hnn : 0 ≤ r₁ / r₂ := div_nonneg hr₁_pos.le hr₂_pos.le
      exact (summable_geometric_of_lt_one hnn hlt).mul_left M'
    have hterm : HasDerivAt L (∑' n : ℕ, a n * (w - z₀) ^ n) w := by
      change HasDerivAt (fun z => ∑' n : ℕ, (a n / ((n : ℂ) + 1)) * (z - z₀) ^ (n + 1)) _ w
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun n z => (a n / ((n : ℂ) + 1)) * (z - z₀) ^ (n + 1))
        (g' := fun n y => a n * (y - z₀) ^ n)
        hu isOpen_ball (convex_ball z₀ r₁).isPreconnected
        (fun n y _ => ?_) (fun n y hy => ?_) (mem_ball_self hr₁_pos) ?_ hw_r₁
      · have hd1 : HasDerivAt (fun z : ℂ => (z - z₀) ^ (n + 1))
            (((n + 1 : ℕ) : ℂ) * (y - z₀) ^ n * 1) y :=
          ((hasDerivAt_id y).sub_const z₀).pow (n + 1)
        have hd2 := hd1.const_mul (a n / ((n : ℂ) + 1))
        have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hval : a n / ((n : ℂ) + 1) * (((n + 1 : ℕ) : ℂ) * (y - z₀) ^ n * 1) = a n * (y - z₀) ^ n := by
          push_cast; field_simp [hne]
        rw [hval] at hd2
        exact hd2
      · rw [mem_ball, dist_eq_norm] at hy
        rw [norm_mul, norm_pow]
        calc ‖a n‖ * ‖y - z₀‖ ^ n
            ≤ (M' / r₂ ^ n) * r₁ ^ n := by
              exact mul_le_mul (ha_bound n) (pow_le_pow_left₀ (norm_nonneg _) hy.le n)
                (pow_nonneg (norm_nonneg _) n) (div_nonneg hM'_nonneg (pow_nonneg hr₂_pos.le n))
          _ = M' * (r₁ / r₂) ^ n := by rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
      · simp only [sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero
    have hsum : ∑' n : ℕ, a n * (w - z₀) ^ n = G w :=
      Complex.taylorSeries_eq_on_ball' (by rw [mem_ball, dist_eq_norm]; exact hw) hG
    rw [hsum] at hterm
    exact hterm
  let H : ℂ → ℂ := fun w => F w * Complex.exp (-L w)
  have hHderiv : ∀ w ∈ ball z₀ δ, HasDerivAt H 0 w := by
    intro w hw
    have hFw : HasDerivAt F (deriv F w) w := (hF.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hLw : HasDerivAt L (G w) w := hLderiv w hw
    have hEw : HasDerivAt (fun z => Complex.exp (-L z)) (Complex.exp (-L w) * (-G w)) w :=
      (hLw.neg).cexp
    have hmul := hFw.fun_mul hEw
    have hFne_w : F w ≠ 0 := hFne w hw
    have hzero : deriv F w * Complex.exp (-L w) + F w * (Complex.exp (-L w) * (-G w)) = 0 := by
      simp only [G]; field_simp [hFne_w]; ring
    rw [hzero] at hmul
    exact hmul
  have hHdiff : DifferentiableOn ℂ H (ball z₀ δ) :=
    fun w hw => (hHderiv w hw).differentiableAt.differentiableWithinAt
  have hHeq : ∀ w ∈ ball z₀ δ, H w = F z₀ := by
    intro w hw
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ δ).isPreconnected hHdiff
      (fun y hy => (hHderiv y hy).deriv) hw (mem_ball_self hδ)
    simpa [H, hL0] using hconst
  let S : ℂ → ℂ := fun w => b * Complex.exp (L w / 2)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro w hw
    exact (((hLderiv w hw).div_const 2).cexp.const_mul b).differentiableAt.differentiableWithinAt
  · simp [S, hL0]
  · intro w hw
    have hFexp : F w = F z₀ * Complex.exp (L w) := by
      have h1 := hHeq w hw
      have h2 : F w * Complex.exp (-L w) * Complex.exp (L w) = F z₀ * Complex.exp (L w) :=
        congrArg (· * Complex.exp (L w)) h1
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h2
      exact h2
    calc (S w) ^ 2
        = b ^ 2 * (Complex.exp (L w / 2) * Complex.exp (L w / 2)) := by simp [S]; ring
      _ = F z₀ * Complex.exp (L w / 2 + L w / 2) := by rw [hb, ← Complex.exp_add]
      _ = F z₀ * Complex.exp (L w) := by ring_nf
      _ = F w := hFexp.symm

lemma hasDerivAt_iterate_periodic {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ}
    (hfix : f z₀ = z₀) :
    ∀ n : ℕ, HasDerivAt (f^[n]) ((deriv f z₀) ^ n) z₀ := by
  intro n
  induction n with
  | zero => simpa using hasDerivAt_id z₀
  | succ n ih =>
    have hfixn : f^[n] z₀ = z₀ := Function.IsFixedPt.iterate hfix n
    have h1 : HasDerivAt f (deriv f z₀) (f^[n] z₀) := by
      rw [hfixn]; exact (hf z₀).hasDerivAt
    have hcomp := HasDerivAt.comp z₀ h1 ih
    rw [Function.iterate_succ', pow_succ']
    exact hcomp

theorem fatou_attracting_mem_mandelbrot {c z₀ : ℂ} {m : ℕ} (hm : 0 < m)
    (hfix : (P c)^[m] z₀ = z₀) (hattr : ‖deriv ((P c)^[m]) z₀‖ < 1) :
    c ∈ OMA.S_mo_226422.mandelbrot := by
  by_contra hnot
  have hinf := tendsto_norm_P_iterate_of_not_mem hnot
  have hne_orbit : ∀ k : ℕ, 1 ≤ k → (P c)^[k] 0 ≠ z₀ := by
    intro k hk heq
    have hper : ∀ j : ℕ, (P c)^[k + j * m] 0 = z₀ := by
      intro j
      rw [add_comm, Function.iterate_add_apply, heq]
      rw [mul_comm, Function.iterate_mul]
      exact Function.IsFixedPt.iterate hfix j
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hinf (‖z₀‖ + 1)
    have hge := hN (k + N * m) (by
      have : N ≤ N * m := Nat.le_mul_of_pos_right N hm
      omega)
    rw [hper N] at hge
    linarith
  have hne_zero : ∀ r : ℕ, (P c)^[r] z₀ ≠ 0 := by
    intro r hr
    have hbd : c ∈ OMA.S_mo_226422.mandelbrot := by
      let S : Finset ℝ := (Finset.range m).image (fun j => ‖(P c)^[j] z₀‖)
      have hSne : S.Nonempty := ⟨‖(P c)^[0] z₀‖, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩⟩
      refine ⟨S.max' hSne, fun n => ?_⟩
      change ‖(P c)^[n] 0‖ ≤ S.max' hSne
      have h1 : (P c)^[n] 0 = (P c)^[n + r] z₀ := by
        rw [← hr, ← Function.iterate_add_apply]
      rw [h1]
      have hmod : (P c)^[n + r] z₀ = (P c)^[(n + r) % m] z₀ := by
        have hdiv : n + r = (n + r) % m + ((n + r) / m) * m := by
          have := Nat.mod_add_div (n + r) m
          linarith
        conv_lhs => rw [hdiv]
        rw [Function.iterate_add_apply, mul_comm, Function.iterate_mul,
          Function.IsFixedPt.iterate hfix]
      rw [hmod]
      exact Finset.le_max' S _ (Finset.mem_image.mpr
        ⟨(n + r) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), rfl⟩)
    exact hnot hbd
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hinf (‖z₀‖ + 1)
  let K' : ℕ := max K 1
  have hK' : ∀ k ≥ K', 1 ≤ ‖(P c)^[k] 0 - z₀‖ := by
    intro k hk
    have hk' : ‖z₀‖ + 1 ≤ ‖(P c)^[k] 0‖ := hK k (le_trans (le_max_left K 1) hk)
    have htri := norm_sub_norm_le ((P c)^[k] 0) z₀
    linarith
  let dists : Finset ℝ := insert 1 ((Finset.Ico 1 K').image (fun k => ‖(P c)^[k] 0 - z₀‖))
  have hne_d : dists.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set δ : ℝ := dists.min' hne_d
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_min'_iff dists hne_d).mpr ?_
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · positivity
    · rcases Finset.mem_image.mp hx' with ⟨k, hk, rfl⟩
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hne_orbit k (Finset.mem_Ico.mp hk).1))
  have hδ_le_one : δ ≤ 1 := Finset.min'_le dists 1 (Finset.mem_insert_self _ _)
  have hδ_avoid : ∀ k : ℕ, 1 ≤ k → δ ≤ ‖(P c)^[k] 0 - z₀‖ := by
    intro k hk
    by_cases hlt : k < K'
    · exact Finset.min'_le dists _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk, hlt⟩, rfl⟩))
    · push Not at hlt
      exact hδ_le_one.trans (hK' k hlt)
  let back : ℕ → ℂ := fun N => (P c)^[(m - N % m) % m] z₀
  have hback_zero : back 0 = z₀ := by simp [back]
  have hback_mul : ∀ n : ℕ, back (n * m) = z₀ := by
    intro n; simp [back]
  have hback_step : ∀ N : ℕ, P c (back (N + 1)) = back N := by
    intro N
    simp only [back]
    rw [← Function.iterate_succ_apply' (P c)]
    have hcase : ∀ a : ℕ, a < m → (P c)^[((m - (a + 1) % m) % m) + 1] z₀ = (P c)^[(m - a) % m] z₀ := by
      intro a ha
      by_cases h0 : a = 0
      · subst h0
        by_cases hm1 : m = 1
        · subst hm1; simpa using hfix
        · have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
          have hsub : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1m, hsub]
          have hadd : m - 1 + 1 = m := by omega
          rw [hadd, Nat.sub_zero, Nat.mod_self, Function.iterate_zero_apply]
          exact hfix
      · by_cases htop : a + 1 = m
        · have hmod : (a + 1) % m = 0 := by rw [htop, Nat.mod_self]
          rw [hmod, Nat.sub_zero, Nat.mod_self, zero_add]
          have hsub : m - a = 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega : 1 < m)]
        · have hlt : a + 1 < m := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : m - (a + 1) < m),
            Nat.mod_eq_of_lt (by omega : m - a < m)]
          have : m - (a + 1) + 1 = m - a := by omega
          rw [this]
    have hmod_eq : (N + 1) % m = (N % m + 1) % m := by
      simp [Nat.add_mod]
    rw [hmod_eq]
    exact hcase (N % m) (Nat.mod_lt N hm)
  have hlift : ∀ N : ℕ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball z₀ δ) ∧ h z₀ = back N ∧
      ∀ w ∈ ball z₀ δ, (P c)^[N] (h w) = w := by
    intro N
    induction N with
    | zero => exact ⟨id, differentiableOn_id, hback_zero.symm, fun _ _ => rfl⟩
    | succ N ih =>
      rcases ih with ⟨hN, hNdiff, hN0, hNinv⟩
      let F : ℂ → ℂ := fun w => hN w - c
      have hFdiff : DifferentiableOn ℂ F (ball z₀ δ) := hNdiff.sub (differentiableOn_const c)
      have hFne : ∀ w ∈ ball z₀ δ, F w ≠ 0 := by
        intro w hw h0
        have heq : hN w = c := sub_eq_zero.mp h0
        have hw_eq : w = (P c)^[N + 1] 0 := by
          have := hNinv w hw
          rw [heq] at this
          rw [← this, Function.iterate_succ_apply]
          simp [P]
        have hlt : ‖(P c)^[N + 1] 0 - z₀‖ < δ := by
          rw [← hw_eq]; simpa [mem_ball, dist_eq_norm] using hw
        linarith [hδ_avoid (N + 1) (Nat.succ_pos N)]
      have hb : (back (N + 1)) ^ 2 = F z₀ := by
        have hst := hback_step N
        simp only [P] at hst
        simp only [F, hN0]
        linear_combination hst
      obtain ⟨S, hSdiff, hS0, hSsq⟩ := exists_holomorphic_sqrt_on_ball hδ_pos hFdiff hFne hb
      refine ⟨S, hSdiff, hS0, fun w hw => ?_⟩
      rw [Function.iterate_succ_apply]
      have hPS : P c (S w) = hN w := by
        simp only [P, hSsq w hw, F, sub_add_cancel]
      rw [hPS]
      exact hNinv w hw
  set R_c : ℝ := max 2 ‖c‖ + 1 + ‖z₀‖ + δ with hRc_def
  have hRc_ge : max 2 ‖c‖ + 1 ≤ R_c := by
    have := norm_nonneg z₀; linarith
  have hball_Rc : ∀ w ∈ ball z₀ δ, ‖w‖ ≤ R_c := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
      have := norm_add_le (w - z₀) z₀
      simpa using this
    have : 0 ≤ max 2 ‖c‖ + 1 := by linarith [le_max_left (2 : ℝ) ‖c‖]
    linarith
  have hpre_bound : ∀ N : ℕ, ∀ z w : ℂ, (P c)^[N] z = w → ‖w‖ ≤ R_c → ‖z‖ ≤ R_c := by
    intro N z w heq hw
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ ‖z‖ := by linarith [le_max_left (2 : ℝ) ‖c‖]
    have hc1 : ‖c‖ + 1 ≤ ‖z‖ := by linarith [le_max_right (2 : ℝ) ‖c‖]
    have hgrow := norm_P_iterate_ge (by norm_num : (0 : ℝ) < 1) h2 hc1 N
    rw [heq] at hgrow
    have hnn : (0 : ℝ) ≤ (N : ℝ) * 1 := by positivity
    linarith
  let lam : ℂ := deriv ((P c)^[m]) z₀
  have hlam_lt : ‖lam‖ < 1 := hattr
  have hderiv_bound : ∀ n : ℕ, 1 ≤ ‖lam‖ ^ n * ((2 * R_c) / δ) := by
    intro n
    obtain ⟨g, hgdiff, hg0, hginv⟩ := hlift (n * m)
    rw [hback_mul] at hg0
    have hmaps : MapsTo g (ball z₀ δ) (closedBall (g z₀) (2 * R_c)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      have hgw : ‖g w‖ ≤ R_c := hpre_bound (n * m) (g w) w (hginv w hw) (hball_Rc w hw)
      have hgz : ‖g z₀‖ ≤ R_c := by
        rw [hg0]
        exact hball_Rc z₀ (mem_ball_self hδ_pos)
      calc ‖g w - g z₀‖ ≤ ‖g w‖ + ‖g z₀‖ := norm_sub_le _ _
        _ ≤ R_c + R_c := add_le_add hgw hgz
        _ = 2 * R_c := by ring
    have hschwarz : ‖deriv g z₀‖ ≤ (2 * R_c) / δ :=
      Complex.norm_deriv_le_div_of_mapsTo_ball hgdiff hmaps hδ_pos
    have hcomp_eq : ((P c)^[m])^[n] ∘ g =ᶠ[𝓝 z₀] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with w hw
      simp only [Function.comp_apply, id_eq]
      rw [← Function.iterate_mul, mul_comm]
      exact hginv w hw
    have hd_fn : HasDerivAt (((P c)^[m])^[n]) (lam ^ n) (g z₀) := by
      rw [hg0]
      exact hasDerivAt_iterate_periodic (differentiable_P_iterate c m) hfix n
    have hd_g : HasDerivAt g (deriv g z₀) z₀ :=
      (hgdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))).hasDerivAt
    have hd_comp : HasDerivAt ((((P c)^[m])^[n]) ∘ g) (lam ^ n * deriv g z₀) z₀ :=
      HasDerivAt.comp z₀ hd_fn hd_g
    have hd_id : HasDerivAt ((((P c)^[m])^[n]) ∘ g) 1 z₀ :=
      (hasDerivAt_id z₀).congr_of_eventuallyEq hcomp_eq
    have hprod : lam ^ n * deriv g z₀ = 1 := hd_comp.unique hd_id
    have hnorm1 : 1 = ‖lam‖ ^ n * ‖deriv g z₀‖ := by
      have := congrArg norm hprod
      simpa [norm_mul, norm_pow] using this.symm
    calc (1 : ℝ) = ‖lam‖ ^ n * ‖deriv g z₀‖ := hnorm1
      _ ≤ ‖lam‖ ^ n * ((2 * R_c) / δ) :=
          mul_le_mul_of_nonneg_left hschwarz (pow_nonneg (norm_nonneg _) n)
  have htend : Tendsto (fun n : ℕ => ‖lam‖ ^ n * ((2 * R_c) / δ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hlam_lt).mul_const ((2 * R_c) / δ)
  have hlt1 := (tendsto_order.mp htend).2 1 (by norm_num)
  rcases hlt1.exists with ⟨n, hn⟩
  linarith [hderiv_bound n]

/-! ### Module 3: Attracting Periodic Cycle Implies Interior of Mandelbrot Set & Period-2 Bulb -/

lemma continuous_deriv_P_iterate (m : ℕ) :
    Continuous (fun p : ℂ × ℂ => deriv ((P p.1)^[m]) p.2) := by
  induction m with
  | zero =>
    have hEq : (fun p : ℂ × ℂ => deriv ((P p.1)^[0]) p.2) = fun _ => 1 := by
      ext p; simp
    rw [hEq]; exact continuous_const
  | succ m ih =>
    have hEq : (fun p : ℂ × ℂ => deriv ((P p.1)^[m + 1]) p.2) =
        fun p => (2 * ((P p.1)^[m] p.2)) * deriv ((P p.1)^[m]) p.2 := by
      ext ⟨c, z⟩
      have hd1 : HasDerivAt (P c) (2 * ((P c)^[m] z)) ((P c)^[m] z) := hasDerivAt_P c _
      have hd2 : HasDerivAt ((P c)^[m]) (deriv ((P c)^[m]) z) z :=
        (differentiable_P_iterate c m z).hasDerivAt
      have hcomp := HasDerivAt.comp z hd1 hd2
      rw [Function.iterate_succ']
      exact hcomp.deriv
    rw [hEq]
    have hcont_it : Continuous (fun p : ℂ × ℂ => (P p.1)^[m] p.2) := by
      clear ih hEq
      induction m with
      | zero => exact continuous_snd
      | succ k ihk =>
        have hEq2 : (fun p : ℂ × ℂ => (P p.1)^[k + 1] p.2) =
            fun p => ((P p.1)^[k] p.2) ^ 2 + p.1 := by
          ext p; rw [Function.iterate_succ_apply']; rfl
        rw [hEq2]
        exact (ihk.pow 2).add continuous_fst
    exact ((continuous_const.mul hcont_it).mul ih)

lemma continuous_P_iterate_pair (m : ℕ) :
    Continuous (fun p : ℂ × ℂ => (P p.1)^[m] p.2) := by
  induction m with
  | zero => exact continuous_snd
  | succ k ih =>
    have hEq : (fun p : ℂ × ℂ => (P p.1)^[k + 1] p.2) =
        fun p => ((P p.1)^[k] p.2) ^ 2 + p.1 := by
      ext p; rw [Function.iterate_succ_apply']; rfl
    rw [hEq]
    exact (ih.pow 2).add continuous_fst

theorem attracting_mem_interior_mandelbrot {c₀ z₀ : ℂ} {m : ℕ} (hm : 0 < m)
    (hfix : (P c₀)^[m] z₀ = z₀) (hattr : ‖deriv ((P c₀)^[m]) z₀‖ < 1) :
    c₀ ∈ interior OMA.S_mo_226422.mandelbrot := by
  set q : ℝ := (1 + ‖deriv ((P c₀)^[m]) z₀‖) / 2 with hq_def
  have hq_nn : 0 ≤ q := by have := norm_nonneg (deriv ((P c₀)^[m]) z₀); linarith
  have hq_lt : q < 1 := by linarith
  have hlt_q : ‖deriv ((P c₀)^[m]) z₀‖ < q := by linarith
  have hcont_d : ContinuousAt (fun p : ℂ × ℂ => ‖deriv ((P p.1)^[m]) p.2‖) (c₀, z₀) :=
    (continuous_deriv_P_iterate m).norm.continuousAt
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, z₀), ‖deriv ((P p.1)^[m]) p.2‖ < q :=
    hcont_d.eventually (Iio_mem_nhds hlt_q)
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_iff] at hev
  rcases hev with ⟨U, hU, V, hV, hUV⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨η₁, hη₁, hη₁U⟩
  rcases Metric.mem_nhds_iff.mp hV with ⟨ρ₁, hρ₁, hρ₁V⟩
  set ρ : ℝ := ρ₁ / 2 with hρ_def
  have hρ_pos : 0 < ρ := by linarith
  have hcl_sub : closedBall z₀ ρ ⊆ V := (closedBall_subset_ball (by linarith)).trans hρ₁V
  have hcont_c : ContinuousAt (fun c : ℂ => (P c)^[m] z₀) c₀ :=
    ((continuous_P_iterate_pair m).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hsub_pos : 0 < (1 - q) * ρ := mul_pos (by linarith) hρ_pos
  have hev2 : ∀ᶠ c : ℂ in 𝓝 c₀, dist ((P c)^[m] z₀) z₀ < (1 - q) * ρ := by
    have h0 : dist ((P c₀)^[m] z₀) z₀ < (1 - q) * ρ := by rw [hfix, dist_self]; exact hsub_pos
    exact (hcont_c.dist continuousAt_const).eventually (Iio_mem_nhds h0)
  rcases Metric.mem_nhds_iff.mp hev2 with ⟨η₂, hη₂, hη₂sub⟩
  set η : ℝ := min η₁ η₂ with hη_def
  have hη_pos : 0 < η := lt_min hη₁ hη₂
  refine mem_interior.mpr ⟨ball c₀ η, ?_, isOpen_ball, mem_ball_self hη_pos⟩
  intro c hc
  have hcU : c ∈ U := hη₁U (ball_subset_ball (min_le_left _ _) hc)
  have hdisp : dist ((P c)^[m] z₀) z₀ ≤ (1 - q) * ρ :=
    (hη₂sub (ball_subset_ball (min_le_right _ _) hc)).le
  have hd_le : ∀ z ∈ closedBall z₀ ρ, ‖deriv ((P c)^[m]) z‖ ≤ q := by
    intro z hz
    have hmem : (c, z) ∈ U ×ˢ V := ⟨hcU, hcl_sub hz⟩
    exact (hUV hmem).le
  have hlip : ∀ z₁ ∈ closedBall z₀ ρ, ∀ z₂ ∈ closedBall z₀ ρ,
      ‖(P c)^[m] z₁ - (P c)^[m] z₂‖ ≤ q * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    exact (convex_closedBall z₀ ρ).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => differentiable_P_iterate c m z) hd_le hz₂ hz₁
  have hmaps : MapsTo ((P c)^[m]) (closedBall z₀ ρ) (closedBall z₀ ρ) := by
    intro z hz
    have hz_norm : ‖z - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
    rw [mem_closedBall, dist_eq_norm]
    calc ‖(P c)^[m] z - z₀‖
        = ‖((P c)^[m] z - (P c)^[m] z₀) + ((P c)^[m] z₀ - z₀)‖ := by ring_nf
      _ ≤ ‖(P c)^[m] z - (P c)^[m] z₀‖ + ‖(P c)^[m] z₀ - z₀‖ := norm_add_le _ _
      _ ≤ q * ‖z - z₀‖ + (1 - q) * ρ := by
          exact add_le_add (hlip z hz z₀ (mem_closedBall_self hρ_pos.le))
            (by simpa [dist_eq_norm] using hdisp)
      _ ≤ q * ρ + (1 - q) * ρ := by
          linarith [mul_le_mul_of_nonneg_left hz_norm hq_nn]
      _ = ρ := by ring
  let qnn : NNReal := ⟨q, hq_nn⟩
  have hcontr : ContractingWith qnn (hmaps.restrict ((P c)^[m]) _ _) :=
    ⟨hq_lt, LipschitzWith.of_dist_le_mul fun x y => by
      change dist ((P c)^[m] x.1) ((P c)^[m] y.1) ≤ q * dist x.1 y.1
      simpa [dist_eq_norm] using hlip x.1 x.2 y.1 y.2⟩
  have hex := ContractingWith.exists_fixedPoint' (isClosed_closedBall.isComplete) hmaps hcontr
    (mem_closedBall_self hρ_pos.le) (edist_ne_top z₀ ((P c)^[m] z₀))
  rcases hex with ⟨z_c, hz_c_mem, hz_c_fix, _, _⟩
  exact fatou_attracting_mem_mandelbrot hm hz_c_fix ((hd_le z_c hz_c_mem).trans_lt hq_lt)

lemma Q_fix_and_deriv_of_quad {w p : ℂ} (hp : p ^ 2 + p + w = 0) :
    Q (-1 + w) p = p ∧ deriv (Q (-1 + w)) p = 4 * w := by
  have hPp : P (-1 + w) p = -1 - p := by
    simp only [P]; linear_combination hp
  have hQp : Q (-1 + w) p = p := by
    rw [Q, hPp]; simp only [P]; linear_combination hp
  have hd1 : HasDerivAt (P (-1 + w)) (2 * p) p := hasDerivAt_P (-1 + w) p
  have hd2 : HasDerivAt (P (-1 + w)) (2 * (-1 - p)) (P (-1 + w) p) := by
    rw [hPp]; exact hasDerivAt_P (-1 + w) (-1 - p)
  have hcomp := HasDerivAt.comp p hd2 hd1
  have hderiv : deriv (Q (-1 + w)) p = 2 * (-1 - p) * (2 * p) := hcomp.deriv
  refine ⟨hQp, ?_⟩
  rw [hderiv]
  linear_combination -4 * hp

lemma exists_quad_root (w : ℂ) : ∃ p : ℂ, p ^ 2 + p + w = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * w) (by norm_num : 0 < 2)
  refine ⟨(-1 + s) / 2, ?_⟩
  have : s ^ 2 = 1 - 4 * w := hs
  linear_combination this / 4

theorem period2_bulb_subset_interior :
    ball (-1 : ℂ) (1 / 4) ⊆ interior OMA.S_mo_226422.mandelbrot := by
  intro c hc
  rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hc
  set w : ℂ := c + 1
  have hcw : c = -1 + w := by ring
  obtain ⟨p, hp⟩ := exists_quad_root w
  obtain ⟨hfix, hderiv⟩ := Q_fix_and_deriv_of_quad hp
  rw [hcw]
  have hfix2 : (P (-1 + w))^[2] p = p := by simpa [Q] using hfix
  have hderiv2 : deriv ((P (-1 + w))^[2]) p = 4 * w := by
    change deriv (Q (-1 + w)) p = 4 * w; exact hderiv
  refine attracting_mem_interior_mandelbrot (by norm_num : 0 < 2) hfix2 ?_
  rw [hderiv2, norm_mul]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  linarith

theorem closedBall_period2_subset_mandelbrot :
    closedBall (-1 : ℂ) (1 / 4) ⊆ OMA.S_mo_226422.mandelbrot := by
  have h1 : closure (ball (-1 : ℂ) (1 / 4)) ⊆ OMA.S_mo_226422.mandelbrot :=
    isClosed_mandelbrot.closure_subset_iff.mpr (period2_bulb_subset_interior.trans interior_subset)
  rw [closure_ball (-1 : ℂ) (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h1
  exact h1

/-! ### Module 4: Parabolic Ray Perturbation Into Attached Hyperbolic Bulbs -/

/-- A function `f : ℝ → ℂ` is Lipschitz at `0` on `[0, ε₁]`. -/
def LipAtZero (ε₁ : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ ε ∈ Icc (0 : ℝ) ε₁, ‖f ε - f 0‖ ≤ L * ε

lemma lipAtZero_const (ε₁ : ℝ) (a : ℂ) : LipAtZero ε₁ (fun _ => a) :=
  ⟨0, le_refl 0, fun _ _ => by simp⟩

lemma lipAtZero_ofReal (ε₁ : ℝ) : LipAtZero ε₁ (fun ε => (ε : ℂ)) :=
  ⟨1, by norm_num, fun ε hε => by simp [abs_of_nonneg hε.1]⟩

lemma lipAtZero_add {ε₁ : ℝ} {f g : ℝ → ℂ} (hf : LipAtZero ε₁ f) (hg : LipAtZero ε₁ g) :
    LipAtZero ε₁ (fun ε => f ε + g ε) := by
  rcases hf with ⟨Lf, hLf, hfb⟩
  rcases hg with ⟨Lg, hLg, hgb⟩
  refine ⟨Lf + Lg, by linarith, fun ε hε => ?_⟩
  calc ‖(f ε + g ε) - (f 0 + g 0)‖
      = ‖(f ε - f 0) + (g ε - g 0)‖ := by ring_nf
    _ ≤ ‖f ε - f 0‖ + ‖g ε - g 0‖ := norm_add_le _ _
    _ ≤ Lf * ε + Lg * ε := add_le_add (hfb ε hε) (hgb ε hε)
    _ = (Lf + Lg) * ε := by ring

lemma lipAtZero_sub {ε₁ : ℝ} {f g : ℝ → ℂ} (hf : LipAtZero ε₁ f) (hg : LipAtZero ε₁ g) :
    LipAtZero ε₁ (fun ε => f ε - g ε) := by
  rcases hf with ⟨Lf, hLf, hfb⟩
  rcases hg with ⟨Lg, hLg, hgb⟩
  refine ⟨Lf + Lg, by linarith, fun ε hε => ?_⟩
  calc ‖(f ε - g ε) - (f 0 - g 0)‖
      = ‖(f ε - f 0) - (g ε - g 0)‖ := by ring_nf
    _ ≤ ‖f ε - f 0‖ + ‖g ε - g 0‖ := norm_sub_le _ _
    _ ≤ Lf * ε + Lg * ε := add_le_add (hfb ε hε) (hgb ε hε)
    _ = (Lf + Lg) * ε := by ring

lemma lipAtZero_mul {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) {f g : ℝ → ℂ}
    (hf : LipAtZero ε₁ f) (hg : LipAtZero ε₁ g) :
    LipAtZero ε₁ (fun ε => f ε * g ε) := by
  rcases hf with ⟨Lf, hLf, hfb⟩
  rcases hg with ⟨Lg, hLg, hgb⟩
  set Bg : ℝ := ‖g 0‖ + Lg * ε₁
  have hBg_nn : 0 ≤ Bg := by positivity
  refine ⟨Lf * Bg + ‖f 0‖ * Lg, by positivity, fun ε hε => ?_⟩
  have hgε : ‖g ε‖ ≤ Bg := by
    have htri : ‖g ε‖ ≤ ‖g 0‖ + ‖g ε - g 0‖ := by
      have := norm_add_le (g 0) (g ε - g 0); simpa using this
    have hle : Lg * ε ≤ Lg * ε₁ := mul_le_mul_of_nonneg_left hε.2 hLg
    linarith [hgb ε hε]
  calc ‖f ε * g ε - f 0 * g 0‖
      = ‖(f ε - f 0) * g ε + f 0 * (g ε - g 0)‖ := by ring_nf
    _ ≤ ‖(f ε - f 0) * g ε‖ + ‖f 0 * (g ε - g 0)‖ := norm_add_le _ _
    _ = ‖f ε - f 0‖ * ‖g ε‖ + ‖f 0‖ * ‖g ε - g 0‖ := by rw [norm_mul, norm_mul]
    _ ≤ (Lf * ε) * Bg + ‖f 0‖ * (Lg * ε) := by
        exact add_le_add (mul_le_mul (hfb ε hε) hgε (norm_nonneg _) (mul_nonneg hLf hε.1))
          (mul_le_mul_of_nonneg_left (hgb ε hε) (norm_nonneg _))
    _ = (Lf * Bg + ‖f 0‖ * Lg) * ε := by ring

lemma lipAtZero_sum {ι : Type*} {ε₁ : ℝ} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, LipAtZero ε₁ (f i)) :
    LipAtZero ε₁ (fun ε => ∑ i ∈ s, f i ε) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using lipAtZero_const ε₁ 0
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using lipAtZero_add h1 h2

/-- A family of polynomials `P : ℝ → Polynomial ℂ` whose coefficients are Lipschitz at `0`. -/
def LipPoly (ε₁ : ℝ) (P : ℝ → Polynomial ℂ) : Prop :=
  (∃ D : ℕ, ∀ ε, (P ε).natDegree ≤ D) ∧ ∀ k : ℕ, LipAtZero ε₁ (fun ε => (P ε).coeff k)

lemma lipPoly_X (ε₁ : ℝ) : LipPoly ε₁ (fun _ => X) := by
  refine ⟨⟨1, fun _ => natDegree_X_le⟩, fun k => lipAtZero_const ε₁ _⟩

lemma lipPoly_C {ε₁ : ℝ} {f : ℝ → ℂ} (hf : LipAtZero ε₁ f) : LipPoly ε₁ (fun ε => C (f ε)) := by
  refine ⟨⟨0, fun _ => (natDegree_C _).le⟩, fun k => ?_⟩
  cases k with
  | zero => simpa using hf
  | succ k => simpa [coeff_C] using lipAtZero_const ε₁ 0

lemma lipPoly_add {ε₁ : ℝ} {A B : ℝ → Polynomial ℂ} (hA : LipPoly ε₁ A) (hB : LipPoly ε₁ B) :
    LipPoly ε₁ (fun ε => A ε + B ε) := by
  rcases hA with ⟨⟨DA, hDA⟩, hAc⟩
  rcases hB with ⟨⟨DB, hDB⟩, hBc⟩
  refine ⟨⟨max DA DB, fun ε => (natDegree_add_le _ _).trans (max_le_max (hDA ε) (hDB ε))⟩, ?_⟩
  intro k
  simpa [coeff_add] using lipAtZero_add (hAc k) (hBc k)

lemma lipPoly_sub {ε₁ : ℝ} {A B : ℝ → Polynomial ℂ} (hA : LipPoly ε₁ A) (hB : LipPoly ε₁ B) :
    LipPoly ε₁ (fun ε => A ε - B ε) := by
  rcases hA with ⟨⟨DA, hDA⟩, hAc⟩
  rcases hB with ⟨⟨DB, hDB⟩, hBc⟩
  refine ⟨⟨max DA DB, fun ε => (natDegree_sub_le _ _).trans (max_le_max (hDA ε) (hDB ε))⟩, ?_⟩
  intro k
  simpa [coeff_sub] using lipAtZero_sub (hAc k) (hBc k)

lemma lipPoly_mul {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) {A B : ℝ → Polynomial ℂ}
    (hA : LipPoly ε₁ A) (hB : LipPoly ε₁ B) :
    LipPoly ε₁ (fun ε => A ε * B ε) := by
  rcases hA with ⟨⟨DA, hDA⟩, hAc⟩
  rcases hB with ⟨⟨DB, hDB⟩, hBc⟩
  refine ⟨⟨DA + DB, fun ε => (natDegree_mul_le).trans (add_le_add (hDA ε) (hDB ε))⟩, ?_⟩
  intro k
  have hEq : (fun ε => (A ε * B ε).coeff k) =
      fun ε => ∑ j ∈ Finset.range (k + 1), (A ε).coeff j * (B ε).coeff (k - j) := by
    ext ε
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (A ε).coeff i * (B ε).coeff j)]
  rw [hEq]
  exact lipAtZero_sum (Finset.range (k + 1)) fun j _ => lipAtZero_mul hε₁ (hAc j) (hBc (k - j))

lemma lipPoly_pow {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) {A : ℝ → Polynomial ℂ} (hA : LipPoly ε₁ A) :
    ∀ n : ℕ, LipPoly ε₁ (fun ε => (A ε) ^ n) := by
  intro n
  induction n with
  | zero => simpa using lipPoly_C (lipAtZero_const ε₁ 1)
  | succ n ih => simpa [pow_succ] using lipPoly_mul hε₁ ih hA

lemma lipPoly_comp {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) {A B : ℝ → Polynomial ℂ}
    (hA : LipPoly ε₁ A) (hB : LipPoly ε₁ B) :
    LipPoly ε₁ (fun ε => (A ε).comp (B ε)) := by
  rcases hA with ⟨⟨DA, hDA⟩, hAc⟩
  have hEq : (fun ε => (A ε).comp (B ε)) =
      fun ε => ∑ j ∈ Finset.range (DA + 1), C ((A ε).coeff j) * (B ε) ^ j := by
    funext ε
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' (f := Polynomial.C) (x := B ε) (p := A ε) (n := DA + 1) (Nat.lt_succ_of_le (hDA ε))]
  rw [hEq]
  have hsum_lip : ∀ s : Finset ℕ, LipPoly ε₁ (fun ε => ∑ j ∈ s, C ((A ε).coeff j) * (B ε) ^ j) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => simpa using lipPoly_C (lipAtZero_const ε₁ 0)
    | insert a s ha ih =>
      simpa [Finset.sum_insert ha] using
        lipPoly_add (lipPoly_mul hε₁ (lipPoly_C (hAc a)) (lipPoly_pow hε₁ hB a)) ih
  exact hsum_lip _

/-- Polynomial representation of `Q c` and its iterates. -/
noncomputable def polyP (c : ℂ) : Polynomial ℂ := X ^ 2 + C c
noncomputable def polyQ (c : ℂ) : Polynomial ℂ := (polyP c).comp (polyP c)

noncomputable def polyQIter (c : ℂ) : ℕ → Polynomial ℂ
  | 0 => X
  | k + 1 => (polyQ c).comp (polyQIter c k)

lemma polyP_eval (c z : ℂ) : (polyP c).eval z = P c z := by simp [polyP, P]
lemma polyQ_eval (c z : ℂ) : (polyQ c).eval z = Q c z := by
  simp [polyQ, Q, polyP_eval, eval_comp]

lemma polyQIter_eval (c : ℂ) (k : ℕ) (z : ℂ) :
    (polyQIter c k).eval z = (Q c)^[k] z := by
  induction k with
  | zero => simp [polyQIter]
  | succ k ih =>
    rw [polyQIter, eval_comp, ih, polyQ_eval, Function.iterate_succ_apply']

lemma polyP_monic_deg (c : ℂ) : (polyP c).Monic ∧ (polyP c).natDegree = 2 := by
  have hX2 : (X ^ 2 : Polynomial ℂ).Monic := monic_X_pow 2
  have hdegC : (C c).natDegree < (X ^ 2 : Polynomial ℂ).natDegree := by
    simp [natDegree_C]
  have hdegC' : (C c).degree < (X ^ 2 : Polynomial ℂ).degree :=
    degree_C_le.trans_lt (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by norm_num))
  exact ⟨hX2.add_of_left hdegC', by simp [polyP, natDegree_add_eq_left_of_natDegree_lt hdegC]⟩

lemma polyQ_monic_deg (c : ℂ) : (polyQ c).Monic ∧ (polyQ c).natDegree = 4 := by
  obtain ⟨hm, hd⟩ := polyP_monic_deg c
  refine ⟨hm.comp hm (by simp [hd]), ?_⟩
  rw [polyQ, natDegree_comp, hd]

lemma polyQIter_monic_deg (c : ℂ) (k : ℕ) :
    (polyQIter c k).Monic ∧ (polyQIter c k).natDegree = 4 ^ k := by
  induction k with
  | zero => exact ⟨monic_X, natDegree_X⟩
  | succ k ih =>
    obtain ⟨hmQ, hdQ⟩ := polyQ_monic_deg c
    refine ⟨hmQ.comp ih.1 (by rw [ih.2]; exact pow_ne_zero k (by norm_num)), ?_⟩
    rw [polyQIter, natDegree_comp, hdQ, ih.2, pow_succ']

lemma lipPoly_polyQIter {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) {c : ℝ → ℂ} (hc : LipAtZero ε₁ c) :
    ∀ k : ℕ, LipPoly ε₁ (fun ε => polyQIter (c ε) k) := by
  have hP : LipPoly ε₁ (fun ε => polyP (c ε)) :=
    lipPoly_add (lipPoly_pow hε₁ (lipPoly_X ε₁) 2) (lipPoly_C hc)
  have hQ : LipPoly ε₁ (fun ε => polyQ (c ε)) := lipPoly_comp hε₁ hP hP
  intro k
  induction k with
  | zero => exact lipPoly_X ε₁
  | succ k ih => exact lipPoly_comp hε₁ hQ ih

lemma parabolic_Rval_Rder_bounds {M D : ℕ} (hM1 : 1 ≤ M) (hMD : M ≤ D)
    {C : ℂ} {a : ℕ → ℝ → ℂ} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (ha_zero : ∀ k, 1 ≤ k → k < M → a k 0 = 0)
    (haM : a M 0 = C)
    (ha_lip : ∀ k ≤ D, LipAtZero ε₁ (a k)) :
    ∃ K_const K_der : ℝ, 0 < K_const ∧ 0 < K_der ∧
      (∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ ρ : ℝ, 0 < ρ → 2 * ρ ≤ 1 → ∀ u : ℂ, ‖u‖ ≤ 2 * ρ →
        ‖(∑ k ∈ Finset.range (D + 1), a k ε * u ^ k) - a 0 ε - C * u ^ M‖ ≤
          K_const * (ε * ρ + ρ ^ (M + 1))) ∧
      (∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ ρ : ℝ, 0 < ρ → 2 * ρ ≤ 1 → ∀ u : ℂ, ‖u‖ ≤ 2 * ρ →
        ‖(∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k)) -
          ((M : ℂ) * C * u ^ (M - 1))‖ ≤
          K_der * (ε + ρ ^ M)) := by
  -- Extract uniform Lipschitz constant L and bound B for all k ≤ D
  have hL_ex : ∃ L : ℝ, 0 ≤ L ∧ ∀ k ≤ D, ∀ ε ∈ Icc (0 : ℝ) ε₁, ‖a k ε - a k 0‖ ≤ L * ε := by
    have hchoose : ∀ k ∈ Finset.range (D + 1), ∃ L : ℝ, 0 ≤ L ∧
        ∀ ε ∈ Icc (0 : ℝ) ε₁, ‖a k ε - a k 0‖ ≤ L * ε := fun k hk =>
      ha_lip k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    choose Lf hLf_nn hLf_b using hchoose
    let S : Finset ℝ := (Finset.range (D + 1)).attach.image (fun x => Lf x.1 x.2)
    have hSne : S.Nonempty := ⟨Lf 0 (Finset.mem_range.mpr (Nat.succ_pos D)),
      Finset.mem_image.mpr ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos D)⟩, Finset.mem_attach _ _, rfl⟩⟩
    refine ⟨S.max' hSne, ?_, fun k hk ε hε => ?_⟩
    · exact le_trans (hLf_nn 0 (Finset.mem_range.mpr (Nat.succ_pos D)))
        (Finset.le_max' S _ (Finset.mem_image.mpr
          ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos D)⟩, Finset.mem_attach _ _, rfl⟩))
    · have hkm : k ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hle : Lf k hkm ≤ S.max' hSne := Finset.le_max' S _ (Finset.mem_image.mpr
        ⟨⟨k, hkm⟩, Finset.mem_attach _ _, rfl⟩)
      exact (hLf_b k hkm ε hε).trans (mul_le_mul_of_nonneg_right hle hε.1)
  rcases hL_ex with ⟨L, hL_nn, hL_b⟩
  let B0 : ℝ := ∑ k ∈ Finset.range (D + 1), (‖a k 0‖ + L * ε₁)
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg fun k _ => by positivity
  have ha_bound : ∀ k ≤ D, ∀ ε ∈ Icc (0 : ℝ) ε₁, ‖a k ε‖ ≤ B0 := by
    intro k hk ε hε
    have htri : ‖a k ε‖ ≤ ‖a k 0‖ + ‖a k ε - a k 0‖ := by
      have := norm_add_le (a k 0) (a k ε - a k 0); simpa using this
    have h1 : ‖a k ε‖ ≤ ‖a k 0‖ + L * ε₁ := by
      linarith [hL_b k hk ε hε, mul_le_mul_of_nonneg_left hε.2 hL_nn]
    exact h1.trans (Finset.single_le_sum (f := fun j => ‖a j 0‖ + L * ε₁)
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  -- Define remainder polynomial R(ε, u) = G(ε, u) - a_0(ε) - C * u^M
  let Rval : ℝ → ℂ → ℂ := fun ε u =>
    (∑ k ∈ Finset.range (D + 1), a k ε * u ^ k) - a 0 ε - C * u ^ M
  let Rder : ℝ → ℂ → ℂ := fun ε u =>
    (∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k)) -
      ((M : ℂ) * C * u ^ (M - 1))
  -- Key explicit bounds on Rval and Rder for ‖u‖ ≤ 2 * ρ ≤ 1, where ρ^M = a0 / cC!
  have hRval_eq : ∀ ε u, Rval ε u =
      (∑ k ∈ Finset.Ico 1 M, a k ε * u ^ k) + (a M ε - C) * u ^ M +
      (∑ k ∈ Finset.Ico (M + 1) (D + 1), a k ε * u ^ k) := by
    intro ε u
    have hsplit1 : Finset.range (D + 1) = insert 0 (Finset.Ico 1 (D + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 (D + 1) := by simp
    have hsplit2 : Finset.Ico 1 (D + 1) = Finset.Ico 1 M ∪ Finset.Ico M (D + 1) :=
      (Finset.Ico_union_Ico_eq_Ico hM1 (Nat.le_succ_of_le hMD)).symm
    have hdisj2 : Disjoint (Finset.Ico 1 M) (Finset.Ico M (D + 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 1 M (D + 1)
    have hsplit3 : Finset.Ico M (D + 1) = insert M (Finset.Ico (M + 1) (D + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hMnot : M ∉ Finset.Ico (M + 1) (D + 1) := by simp
    simp only [Rval]
    rw [hsplit1, Finset.sum_insert h0not, hsplit2, Finset.sum_union hdisj2,
      hsplit3, Finset.sum_insert hMnot]
    simp only [pow_zero, mul_one]
    ring
  have hRder_eq : ∀ ε u, Rder ε u =
      (∑ k ∈ Finset.Ico 1 M, ((k : ℂ) * a k ε * u ^ (k - 1))) +
      ((M : ℂ) * (a M ε - C) * u ^ (M - 1)) +
      (∑ k ∈ Finset.Ico (M + 1) (D + 1), ((k : ℂ) * a k ε * u ^ (k - 1))) := by
    intro ε u
    have hshift : ∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k) =
        ∑ k ∈ Finset.Ico 1 (D + 1), ((k : ℂ) * a k ε * u ^ (k - 1)) := by
      refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => ?_) (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Ico] at hk; omega⟩) (fun k _ => by simp)
      · rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    have hsplit2 : Finset.Ico 1 (D + 1) = Finset.Ico 1 M ∪ Finset.Ico M (D + 1) :=
      (Finset.Ico_union_Ico_eq_Ico hM1 (Nat.le_succ_of_le hMD)).symm
    have hdisj2 : Disjoint (Finset.Ico 1 M) (Finset.Ico M (D + 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 1 M (D + 1)
    have hsplit3 : Finset.Ico M (D + 1) = insert M (Finset.Ico (M + 1) (D + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hMnot : M ∉ Finset.Ico (M + 1) (D + 1) := by simp
    simp only [Rder]
    rw [hshift, hsplit2, Finset.sum_union hdisj2, hsplit3, Finset.sum_insert hMnot]
    ring
  -- Bounds on Rval and Rder whenever 0 < ε ≤ ε₁, ‖u‖ ≤ 2*ρ, 2*ρ ≤ 1, ρ^M = a0/cC
  set K_const : ℝ := (D + 1 : ℝ) * (L + B0 + 1) * (2 : ℝ) ^ (D + 1) with hKc_def
  have hK_pos : 0 < K_const := by positivity
  have hRval_le : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ ρ : ℝ, 0 < ρ → 2 * ρ ≤ 1 →
      ∀ u : ℂ, ‖u‖ ≤ 2 * ρ →
      ‖Rval ε u‖ ≤ K_const * (ε * ρ + ρ ^ (M + 1)) := by
    intro ε hε ρ hρ h2ρ u hu
    have hu1 : ‖u‖ ≤ 1 := hu.trans h2ρ
    rw [hRval_eq]
    have h1 : ‖∑ k ∈ Finset.Ico 1 M, a k ε * u ^ k‖ ≤ (M : ℝ) * (L * ε) * (2 * ρ) := by
      calc ‖∑ k ∈ Finset.Ico 1 M, a k ε * u ^ k‖
          ≤ ∑ k ∈ Finset.Ico 1 M, ‖a k ε * u ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ico 1 M, (L * ε) * (2 * ρ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            rw [norm_mul, norm_pow]
            have hak : ‖a k ε‖ ≤ L * ε := by
              have := hL_b k (le_trans hk.2.le hMD) ε ⟨hε.1.le, hε.2⟩
              simpa [ha_zero k hk.1 hk.2] using this
            have huk : ‖u‖ ^ k ≤ 2 * ρ := by
              have hpow : ‖u‖ ^ k ≤ ‖u‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg _) hu1 hk.1
              exact hpow.trans hu
            exact mul_le_mul hak huk (pow_nonneg (norm_nonneg _) k) (mul_nonneg hL_nn hε.1.le)
        _ ≤ (M : ℝ) * ((L * ε) * (2 * ρ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Ico 1 M).card : ℝ) ≤ (M : ℝ) := by
              simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le M 1
            have hεp := hε.1; exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (M : ℝ) * (L * ε) * (2 * ρ) := by ring
    have h2 : ‖(a M ε - C) * u ^ M‖ ≤ (L * ε) * (2 * ρ) := by
      rw [norm_mul, norm_pow]
      have haMe : ‖a M ε - C‖ ≤ L * ε := by
        rw [← haM]; exact hL_b M hMD ε ⟨hε.1.le, hε.2⟩
      have huM : ‖u‖ ^ M ≤ 2 * ρ := by
        have hpow : ‖u‖ ^ M ≤ ‖u‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg _) hu1 hM1
        exact hpow.trans hu
      exact mul_le_mul haMe huM (pow_nonneg (norm_nonneg _) M) (mul_nonneg hL_nn hε.1.le)
    have h3 : ‖∑ k ∈ Finset.Ico (M + 1) (D + 1), a k ε * u ^ k‖ ≤
        (D + 1 : ℝ) * B0 * (2 * ρ) ^ (M + 1) := by
      calc ‖∑ k ∈ Finset.Ico (M + 1) (D + 1), a k ε * u ^ k‖
          ≤ ∑ k ∈ Finset.Ico (M + 1) (D + 1), ‖a k ε * u ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ico (M + 1) (D + 1), B0 * (2 * ρ) ^ (M + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            rw [norm_mul, norm_pow]
            have hak := ha_bound k (Nat.lt_succ_iff.mp hk.2) ε ⟨hε.1.le, hε.2⟩
            have huk : ‖u‖ ^ k ≤ (2 * ρ) ^ (M + 1) :=
              (pow_le_pow_of_le_one (norm_nonneg _) hu1 hk.1).trans
                (pow_le_pow_left₀ (norm_nonneg _) hu (M + 1))
            exact mul_le_mul hak huk (pow_nonneg (norm_nonneg _) k) hB0_nn
        _ ≤ (D + 1 : ℝ) * (B0 * (2 * ρ) ^ (M + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Ico (M + 1) (D + 1)).card : ℝ) ≤ (D + 1 : ℝ) := by
              simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le (D + 1) (M + 1)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (D + 1 : ℝ) * B0 * (2 * ρ) ^ (M + 1) := by ring
    have hMleD : (M : ℝ) + 1 ≤ (D + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hMD 1
    have h2pow : (2 : ℝ) ^ (M + 1) ≤ (2 : ℝ) ^ (D + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hMD 1)
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (D + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos D)
      simpa using this
    have hKc1 : ((M : ℝ) + 1) * L * 2 ≤ K_const := by
      have : ((M : ℝ) + 1) * L ≤ (D + 1 : ℝ) * (L + B0 + 1) :=
        mul_le_mul hMleD (by linarith) hL_nn (by positivity)
      exact mul_le_mul this h2le (by norm_num) (by positivity)
    have hKc2 : (D + 1 : ℝ) * B0 * (2 : ℝ) ^ (M + 1) ≤ K_const := by
      have : (D + 1 : ℝ) * B0 ≤ (D + 1 : ℝ) * (L + B0 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact mul_le_mul this h2pow (by positivity) (by positivity)
    calc ‖(∑ k ∈ Finset.Ico 1 M, a k ε * u ^ k) + (a M ε - C) * u ^ M +
            (∑ k ∈ Finset.Ico (M + 1) (D + 1), a k ε * u ^ k)‖
        ≤ ‖∑ k ∈ Finset.Ico 1 M, a k ε * u ^ k‖ + ‖(a M ε - C) * u ^ M‖ +
          ‖∑ k ∈ Finset.Ico (M + 1) (D + 1), a k ε * u ^ k‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      _ ≤ (M : ℝ) * (L * ε) * (2 * ρ) + (L * ε) * (2 * ρ) +
          (D + 1 : ℝ) * B0 * (2 * ρ) ^ (M + 1) := add_le_add (add_le_add h1 h2) h3
      _ = ((M : ℝ) + 1) * L * 2 * (ε * ρ) +
          (D + 1 : ℝ) * B0 * (2 : ℝ) ^ (M + 1) * ρ ^ (M + 1) := by rw [mul_pow]; ring
      _ ≤ K_const * (ε * ρ) + K_const * ρ ^ (M + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right hKc1 (mul_nonneg hε.1.le hρ.le))
            (mul_le_mul_of_nonneg_right hKc2 (pow_nonneg hρ.le _))
      _ = K_const * (ε * ρ + ρ ^ (M + 1)) := by ring
  set K_der : ℝ := (D + 1 : ℝ) ^ 2 * (L + B0 + 1) * (2 : ℝ) ^ D with hKd_def
  have hKder_pos : 0 < K_der := by positivity
  have hRder_le : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ ρ : ℝ, 0 < ρ → 2 * ρ ≤ 1 →
      ∀ u : ℂ, ‖u‖ ≤ 2 * ρ →
      ‖Rder ε u‖ ≤ K_der * (ε + ρ ^ M) := by
    intro ε hε ρ hρ h2ρ u hu
    have hu1 : ‖u‖ ≤ 1 := hu.trans h2ρ
    rw [hRder_eq]
    have h1 : ‖∑ k ∈ Finset.Ico 1 M, ((k : ℂ) * a k ε * u ^ (k - 1))‖ ≤
        (M : ℝ) * (D + 1 : ℝ) * (L * ε) := by
      calc ‖∑ k ∈ Finset.Ico 1 M, ((k : ℂ) * a k ε * u ^ (k - 1))‖
          ≤ ∑ k ∈ Finset.Ico 1 M, ‖(k : ℂ) * a k ε * u ^ (k - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ico 1 M, (D + 1 : ℝ) * (L * ε) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
            have hkle : (k : ℝ) ≤ D + 1 := by exact_mod_cast (le_trans hk.2.le (Nat.le_succ_of_le hMD))
            have hak : ‖a k ε‖ ≤ L * ε := by
              have := hL_b k (le_trans hk.2.le hMD) ε ⟨hε.1.le, hε.2⟩
              simpa [ha_zero k hk.1 hk.2] using this
            have huk : ‖u‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hu1
            calc (k : ℝ) * ‖a k ε‖ * ‖u‖ ^ (k - 1)
                ≤ (k : ℝ) * ‖a k ε‖ * 1 := mul_le_mul_of_nonneg_left huk (by positivity)
              _ = (k : ℝ) * ‖a k ε‖ := mul_one _
              _ ≤ (D + 1 : ℝ) * (L * ε) := mul_le_mul hkle hak (norm_nonneg _) (by positivity)
        _ ≤ (M : ℝ) * ((D + 1 : ℝ) * (L * ε)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Ico 1 M).card : ℝ) ≤ (M : ℝ) := by
              simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le M 1
            have hεp := hε.1; exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (M : ℝ) * (D + 1 : ℝ) * (L * ε) := by ring
    have h2 : ‖(M : ℂ) * (a M ε - C) * u ^ (M - 1)‖ ≤ (D + 1 : ℝ) * (L * ε) := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have haMe : ‖a M ε - C‖ ≤ L * ε := by
        rw [← haM]; exact hL_b M hMD ε ⟨hε.1.le, hε.2⟩
      have hMle : (M : ℝ) ≤ D + 1 := by exact_mod_cast Nat.le_succ_of_le hMD
      have huM : ‖u‖ ^ (M - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hu1
      calc (M : ℝ) * ‖a M ε - C‖ * ‖u‖ ^ (M - 1)
          ≤ (M : ℝ) * ‖a M ε - C‖ * 1 := mul_le_mul_of_nonneg_left huM (by positivity)
        _ = (M : ℝ) * ‖a M ε - C‖ := mul_one _
        _ ≤ (D + 1 : ℝ) * (L * ε) := mul_le_mul hMle haMe (norm_nonneg _) (by positivity)
    have h3 : ‖∑ k ∈ Finset.Ico (M + 1) (D + 1), ((k : ℂ) * a k ε * u ^ (k - 1))‖ ≤
        (D + 1 : ℝ) ^ 2 * B0 * (2 * ρ) ^ M := by
      calc ‖∑ k ∈ Finset.Ico (M + 1) (D + 1), ((k : ℂ) * a k ε * u ^ (k - 1))‖
          ≤ ∑ k ∈ Finset.Ico (M + 1) (D + 1), ‖(k : ℂ) * a k ε * u ^ (k - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ico (M + 1) (D + 1), (D + 1 : ℝ) * B0 * (2 * ρ) ^ M := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
            have hkle : (k : ℝ) ≤ D + 1 := by exact_mod_cast hk.2.le
            have hak := ha_bound k (Nat.lt_succ_iff.mp hk.2) ε ⟨hε.1.le, hε.2⟩
            have huk : ‖u‖ ^ (k - 1) ≤ (2 * ρ) ^ M :=
              (pow_le_pow_of_le_one (norm_nonneg _) hu1 (by omega : M ≤ k - 1)).trans
                (pow_le_pow_left₀ (norm_nonneg _) hu M)
            exact mul_le_mul (mul_le_mul hkle hak (norm_nonneg _) (by positivity))
              huk (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ ≤ (D + 1 : ℝ) * ((D + 1 : ℝ) * B0 * (2 * ρ) ^ M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Ico (M + 1) (D + 1)).card : ℝ) ≤ (D + 1 : ℝ) := by
              simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le (D + 1) (M + 1)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (D + 1 : ℝ) ^ 2 * B0 * (2 * ρ) ^ M := by ring
    have hMleD : (M : ℝ) + 1 ≤ (D + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hMD 1
    have h2pow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hMD
    have h1le2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    calc ‖(∑ k ∈ Finset.Ico 1 M, ((k : ℂ) * a k ε * u ^ (k - 1))) +
            ((M : ℂ) * (a M ε - C) * u ^ (M - 1)) +
            (∑ k ∈ Finset.Ico (M + 1) (D + 1), ((k : ℂ) * a k ε * u ^ (k - 1)))‖
        ≤ ‖∑ k ∈ Finset.Ico 1 M, ((k : ℂ) * a k ε * u ^ (k - 1))‖ +
          ‖(M : ℂ) * (a M ε - C) * u ^ (M - 1)‖ +
          ‖∑ k ∈ Finset.Ico (M + 1) (D + 1), ((k : ℂ) * a k ε * u ^ (k - 1))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      _ ≤ (M : ℝ) * (D + 1 : ℝ) * (L * ε) + (D + 1 : ℝ) * (L * ε) +
          (D + 1 : ℝ) ^ 2 * B0 * (2 * ρ) ^ M := add_le_add (add_le_add h1 h2) h3
      _ = ((M : ℝ) + 1) * (D + 1 : ℝ) * L * ε +
          (D + 1 : ℝ) ^ 2 * B0 * (2 : ℝ) ^ M * ρ ^ M := by rw [mul_pow]; ring
      _ ≤ K_der * ε + K_der * ρ ^ M := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right ?_ hε.1.le
            have h1' : ((M : ℝ) + 1) * (D + 1 : ℝ) * L ≤ (D + 1 : ℝ) ^ 2 * (L + B0 + 1) := by
              have : ((M : ℝ) + 1) * (D + 1 : ℝ) ≤ (D + 1 : ℝ) ^ 2 := by
                rw [sq]; exact mul_le_mul_of_nonneg_right hMleD (by positivity)
              exact mul_le_mul this (by linarith) hL_nn (by positivity)
            nlinarith
          · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.le _)
            have : (D + 1 : ℝ) ^ 2 * B0 ≤ (D + 1 : ℝ) ^ 2 * (L + B0 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            exact mul_le_mul this h2pow (by positivity) (by positivity)
      _ = K_der * (ε + ρ ^ M) := by ring
  exact ⟨K_const, K_der, hK_pos, hKder_pos, hRval_le, hRder_le⟩

/-- Auxiliary lemma: `a_0 + C u^M + R(u) = 0` near `u_*` via Newton contraction, with multiplier bound. -/
lemma parabolic_ray_root_attracting {q M D : ℕ} (hq : 2 ≤ q) (hM1 : 1 ≤ M) (hMD : M ≤ D)
    {C : ℂ} (hC : C ≠ 0) {a : ℕ → ℝ → ℂ} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (ha0 : ∀ ε ∈ Icc (0 : ℝ) ε₁, a 0 ε = (((1 + ε : ℝ) ^ q - 1 : ℝ) : ℂ))
    (ha_zero : ∀ k, 1 ≤ k → k < M → a k 0 = 0)
    (haM : a M 0 = C)
    (ha_lip : ∀ k ≤ D, LipAtZero ε₁ (a k)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε₁ ∧ ∀ ε ∈ Ioo (0 : ℝ) δ,
      ∃ u : ℂ,
        (∑ k ∈ Finset.range (D + 1), a k ε * u ^ k) = 0 ∧
        ‖(1 : ℂ) + u * (∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k))‖ < 1 := by
  obtain ⟨K_const, K_der, hK_pos, hKder_pos, hRval_le, hRder_le⟩ :=
    parabolic_Rval_Rder_bounds hM1 hMD hε₁ ha_zero haM ha_lip
  set cC : ℝ := ‖C‖
  have hcC_pos : 0 < cC := norm_pos_iff.mpr hC
  let Rval : ℝ → ℂ → ℂ := fun ε u =>
    (∑ k ∈ Finset.range (D + 1), a k ε * u ^ k) - a 0 ε - C * u ^ M
  let Rder : ℝ → ℂ → ℂ := fun ε u =>
    (∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k)) -
      ((M : ℂ) * C * u ^ (M - 1))
  -- Choose small radius γ = 1 / (8 * M * 2^M) so ‖(1+h)^(M-1) - 1‖ ≤ 1/4 for ‖h‖ ≤ γ
  set γ : ℝ := 1 / (8 * (M : ℝ) * (2 : ℝ) ^ M) with hγ_def
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 / 2 := by
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM1
      simpa using this
    have : 2 ≤ 8 * (M : ℝ) * (2 : ℝ) ^ M := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Choose small ρ_max > 0 and δ > 0 so all asymptotic smallness conditions hold
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set ρ_max : ℝ := min (1 / 2)
    (min (cC / (4 * K_der * (cC / q + 1)))
      (min (γ * cC / (4 * K_const * (cC / q + 1)))
        (cC / (4 * (K_const + 2 * K_der) * (cC / q + 1)))))
  have hρmax_pos : 0 < ρ_max := by
    refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  -- Since (1 + ε)^q - 1 → 0 as ε → 0, pick δ ∈ (0, min ε₁ 1] so for ε ∈ (0, δ):
  --   a0(ε) = (1+ε)^q - 1 ≤ min (cC * ρ_max^M) (1 / (2 * M))
  have htend0 : Tendsto (fun ε : ℝ => (1 + ε) ^ q - 1) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => (1 + ε) ^ q - 1) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  set A_max : ℝ := min (cC * ρ_max ^ M) (1 / (2 * (M : ℝ)))
  have hAmax_pos : 0 < A_max := lt_min (by positivity) (by positivity)
  have hev_δ := htend0.eventually (Iio_mem_nhds hAmax_pos)
  rcases Metric.mem_nhds_iff.mp hev_δ with ⟨δ₀, hδ₀, hδ₀_sub⟩
  set δ : ℝ := min ε₁ (min δ₀ 1)
  have hδ_pos : 0 < δ := lt_min hε₁ (lt_min hδ₀ (by norm_num))
  refine ⟨δ, hδ_pos, min_le_left _ _, fun ε hε => ?_⟩
  have hε_le_ε₁ : ε ≤ ε₁ := hε.2.le.trans (min_le_left _ _)
  have hε_mem : ε ∈ Ioc (0 : ℝ) ε₁ := ⟨hε.1, hε_le_ε₁⟩
  have hε_Icc : ε ∈ Icc (0 : ℝ) ε₁ := ⟨hε.1.le, hε_le_ε₁⟩
  set a0 : ℝ := (1 + ε) ^ q - 1 with ha0_def
  have ha0_ge : (q : ℝ) * ε ≤ a0 := by
    have hbern : 1 + (q : ℝ) * ε ≤ (1 + ε) ^ q := by
      have hle : (-2 : ℝ) ≤ ε := by linarith [hε.1]
      have := one_add_mul_le_pow hle q
      linarith
    linarith
  have ha0_pos : 0 < a0 := by have : 0 < (q : ℝ) * ε := mul_pos hq_pos_real hε.1; linarith
  have ha0_lt : a0 < A_max := by
    apply hδ₀_sub
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set ρ : ℝ := (a0 / cC) ^ ((1 : ℝ) / (M : ℝ)) with hρ_def
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (div_pos ha0_pos hcC_pos) _
  have hρ_pow : ρ ^ M = a0 / cC := by
    rw [← Real.rpow_natCast ρ M, ← Real.rpow_mul (div_pos ha0_pos hcC_pos).le]
    have hMne : (M : ℝ) ≠ 0 := hM_pos_real.ne'
    simp [hMne]
  have hρ_le_max : ρ ≤ ρ_max := by
    have h1 : ρ ^ M ≤ ρ_max ^ M := by
      rw [hρ_pow]
      have := ha0_lt.le.trans (min_le_left _ _)
      exact (div_le_iff₀ hcC_pos).mpr (by linarith)
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt hρmax_pos.le (Nat.pos_iff_ne_zero.mp hM1)
    linarith
  have h2ρ_le_1 : 2 * ρ ≤ 1 := by
    have := hρ_le_max.trans (min_le_left _ _)
    linarith
  -- ε / ρ^M ≤ cC / q
  have hε_le_ρM : ε ≤ (cC / q) * ρ ^ M := by
    rw [hρ_pow]
    have : ε ≤ a0 / q := (le_div_iff₀ hq_pos_real).mpr (by linarith)
    have hEq : cC / (q : ℝ) * (a0 / cC) = a0 / (q : ℝ) := by field_simp [hcC_pos.ne']
    linarith
  have hε_add_ρM : ε + ρ ^ M ≤ (cC / q + 1) * ρ ^ M := by nlinarith
  -- Pick u_* with C * u_*^M = - a0 (so ‖u_*‖ = ρ)
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (-(a0 : ℂ) / C) hM1
  have hu₀_eq : C * u₀ ^ M = -(a0 : ℂ) := by
    rw [hu₀]; field_simp [hC]
  have hu₀_norm : ‖u₀‖ = ρ := by
    have hpow : ‖u₀‖ ^ M = ρ ^ M := by
      rw [← norm_pow, hu₀, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0_pos.le,
        hρ_pow]
    have hne : M ≠ 0 := Nat.pos_iff_ne_zero.mp hM1
    exact (pow_left_inj₀ (norm_nonneg _) hρ_pos.le hne).mp hpow
  -- Define G_poly(u) and Newton contraction T(u) = u - G(u) / (M * C * u₀^(M-1))
  let Gfn : ℂ → ℂ := fun u => ∑ k ∈ Finset.range (D + 1), a k ε * u ^ k
  let Gder : ℂ → ℂ := fun u => ∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k)
  have hG_deriv : ∀ u : ℂ, HasDerivAt Gfn (Gder u) u := by
    intro u
    have h1 : HasDerivAt (fun z => ∑ k ∈ Finset.range (D + 1), a k ε * z ^ k)
        (∑ k ∈ Finset.range (D + 1), a k ε * ((k : ℂ) * u ^ (k - 1))) u := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hd := (hasDerivAt_pow k u).const_mul (a k ε)
      simpa using hd
    convert h1 using 1
    simp only [Gder]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => by ring
  set denom : ℂ := (M : ℂ) * C * u₀ ^ (M - 1)
  have hdenom_norm : ‖denom‖ = (M : ℝ) * cC * ρ ^ (M - 1) := by
    simp only [denom, norm_mul, norm_pow, Complex.norm_natCast, hu₀_norm, cC]
  have hdenom_ne : denom ≠ 0 := by
    rw [← norm_pos_iff, hdenom_norm]; positivity
  let T : ℂ → ℂ := fun u => u - Gfn u / denom
  have hT_deriv : ∀ u : ℂ, HasDerivAt T (1 - Gder u / denom) u := fun u =>
    (hasDerivAt_id u).sub ((hG_deriv u).div_const denom)
  -- Bound ‖T'(u)‖ ≤ 1/2 on closedBall u₀ (γ * ρ)
  have hT'_le : ∀ u ∈ closedBall u₀ (γ * ρ), ‖1 - Gder u / denom‖ ≤ 1 / 2 := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    have hu_norm : ‖u‖ ≤ 2 * ρ := by
      have htri : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
        have := norm_add_le u₀ (u - u₀); simpa using this
      nlinarith only [htri, hu₀_norm, hu, hγ_le, hρ_pos]
    have hsplit : 1 - Gder u / denom =
        (1 - (u / u₀) ^ (M - 1)) - Rder ε u / denom := by
      have hGeq : Gder u = (M : ℂ) * C * u ^ (M - 1) + Rder ε u := by
        simp only [Gder, Rder]; ring
      rw [hGeq, add_div]
      have hdiv : (M : ℂ) * C * u ^ (M - 1) / denom = (u / u₀) ^ (M - 1) := by
        simp only [denom, div_pow]
        have hu0ne : u₀ ≠ 0 := by rw [← norm_pos_iff, hu₀_norm]; exact hρ_pos
        have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hM1)
        field_simp [hMne, hC, hu0ne]
      rw [hdiv]; ring
    rw [hsplit]
    -- Part 1: ‖1 - (u/u₀)^(M-1)‖ ≤ 1/4
    have hpart1 : ‖1 - (u / u₀) ^ (M - 1)‖ ≤ 1 / 4 := by
      set h : ℂ := (u - u₀) / u₀
      have hh : ‖h‖ ≤ γ := by
        rw [norm_div, hu₀_norm]
        exact (div_le_iff₀ hρ_pos).mpr hu
      have hu_eq : u / u₀ = 1 + h := by
        have hu0ne : u₀ ≠ 0 := by rw [← norm_pos_iff, hu₀_norm]; exact hρ_pos
        simp only [h]; field_simp [hu0ne]; ring
      rw [hu_eq]
      have hsub := norm_one_add_pow_sub_one_le h (M - 1)
      rw [norm_sub_rev]
      have h1h_le2 : 1 + ‖h‖ ≤ 2 := by linarith
      have hpow2 : (1 + ‖h‖) ^ (M - 1) ≤ (2 : ℝ) ^ M :=
        (pow_le_pow_left₀ (by positivity) h1h_le2 (M - 1)).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1))
      have hM1le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      calc ‖(1 + h) ^ (M - 1) - 1‖
          ≤ ((M - 1 : ℕ) : ℝ) * (1 + ‖h‖) ^ (M - 1) * ‖h‖ := hsub
        _ ≤ (M : ℝ) * (2 : ℝ) ^ M * γ := by
            exact mul_le_mul (mul_le_mul hM1le hpow2 (by positivity) hM_pos_real.le) hh
              (norm_nonneg _) (by positivity)
        _ = 1 / 8 := by
            simp only [γ]; field_simp [hM_pos_real.ne']
        _ ≤ 1 / 4 := by norm_num
    -- Part 2: ‖Rder ε u / denom‖ ≤ 1/4
    have hpart2 : ‖Rder ε u / denom‖ ≤ 1 / 4 := by
      rw [norm_div, hdenom_norm]
      have hRd := hRder_le ε hε_mem ρ hρ_pos h2ρ_le_1 u hu_norm
      have hρ_pow_split : ρ ^ M = ρ ^ (M - 1) * ρ := by
        rw [← pow_succ, Nat.sub_add_cancel hM1]
      have hρ_small : ρ ≤ cC / (4 * K_der * (cC / q + 1)) :=
        hρ_le_max.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      rw [div_le_iff₀ (by positivity)]
      calc ‖Rder ε u‖
          ≤ K_der * (ε + ρ ^ M) := hRd
        _ ≤ K_der * ((cC / q + 1) * ρ ^ M) := mul_le_mul_of_nonneg_left hε_add_ρM hKder_pos.le
        _ = (K_der * (cC / q + 1) * ρ) * ρ ^ (M - 1) := by rw [hρ_pow_split]; ring
        _ ≤ (cC / 4) * ρ ^ (M - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ_pos.le _)
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K_der * (cC / q + 1))).mp hρ_small
            linarith
        _ ≤ (1 / 4) * ((M : ℝ) * cC * ρ ^ (M - 1)) := by
            have : cC * ρ ^ (M - 1) ≤ (M : ℝ) * cC * ρ ^ (M - 1) := by
              nlinarith [mul_nonneg hcC_pos.le (pow_nonneg hρ_pos.le (M - 1))]
            linarith
    exact (norm_sub_le _ _).trans (by linarith)
  -- Check displacement at u₀: ‖T u₀ - u₀‖ ≤ (1/2) * (γ * ρ)
  have hdisp : ‖T u₀ - u₀‖ ≤ (1 / 2) * (γ * ρ) := by
    have hGu0 : Gfn u₀ = Rval ε u₀ := by
      have ha0eq : a 0 ε = (a0 : ℂ) := ha0 ε hε_Icc
      simp only [Gfn, Rval, ha0eq, hu₀_eq]
      ring
    have hTu0 : T u₀ - u₀ = -(Rval ε u₀ / denom) := by
      simp only [T, hGu0]; ring
    rw [hTu0, norm_neg, norm_div, hdenom_norm]
    have hu0_le : ‖u₀‖ ≤ 2 * ρ := by rw [hu₀_norm]; linarith
    have hRv := hRval_le ε hε_mem ρ hρ_pos h2ρ_le_1 u₀ hu0_le
    have hρ_pow_split : ρ ^ (M + 1) = ρ ^ (M - 1) * ρ ^ 2 := by
      rw [← pow_add, show M - 1 + 2 = M + 1 by omega]
    have hρ_pow_split2 : ρ ^ M = ρ ^ (M - 1) * ρ := by
      rw [← pow_succ, Nat.sub_add_cancel hM1]
    have hρ_small : ρ ≤ γ * cC / (4 * K_const * (cC / q + 1)) :=
      hρ_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    rw [div_le_iff₀ (by positivity)]
    calc ‖Rval ε u₀‖
        ≤ K_const * (ε * ρ + ρ ^ (M + 1)) := hRv
      _ = K_const * ((ε + ρ ^ M) * ρ) := by rw [pow_succ]; ring
      _ ≤ K_const * (((cC / q + 1) * ρ ^ M) * ρ) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_add_ρM hρ_pos.le) hK_pos.le
      _ = (K_const * (cC / q + 1) * ρ) * (ρ * ρ ^ (M - 1)) := by rw [hρ_pow_split2]; ring
      _ ≤ (γ * cC / 4) * (ρ * ρ ^ (M - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K_const * (cC / q + 1))).mp hρ_small
          linarith
      _ ≤ (1 / 2) * (γ * ρ) * ((M : ℝ) * cC * ρ ^ (M - 1)) := by
          have hpos : 0 ≤ γ * cC * (ρ * ρ ^ (M - 1)) := by positivity
          have : (γ * cC / 4) * (ρ * ρ ^ (M - 1)) ≤ (γ * cC / 2) * (ρ * ρ ^ (M - 1)) := by linarith
          have hMmul : (γ * cC / 2) * (ρ * ρ ^ (M - 1)) ≤ (M : ℝ) * ((γ * cC / 2) * (ρ * ρ ^ (M - 1))) := by
            nlinarith
          linarith
  -- Apply ContractingWith on closedBall u₀ (γ * ρ)
  have hlip : ∀ u₁ ∈ closedBall u₀ (γ * ρ), ∀ u₂ ∈ closedBall u₀ (γ * ρ),
      ‖T u₁ - T u₂‖ ≤ (1 / 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine (convex_closedBall u₀ (γ * ρ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hT_deriv z).differentiableAt)
      (fun z hz => by rw [(hT_deriv z).deriv]; exact hT'_le z hz) hu₂ hu₁
  have hmaps : MapsTo T (closedBall u₀ (γ * ρ)) (closedBall u₀ (γ * ρ)) := by
    intro u hu
    have hu_norm' : ‖u - u₀‖ ≤ γ * ρ := by simpa [mem_closedBall, dist_eq_norm] using hu
    rw [mem_closedBall, dist_eq_norm]
    calc ‖T u - u₀‖
        = ‖(T u - T u₀) + (T u₀ - u₀)‖ := by ring_nf
      _ ≤ ‖T u - T u₀‖ + ‖T u₀ - u₀‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖u - u₀‖ + (1 / 2) * (γ * ρ) :=
          add_le_add (hlip u hu u₀ (mem_closedBall_self (by positivity))) hdisp
      _ ≤ (1 / 2) * (γ * ρ) + (1 / 2) * (γ * ρ) := by linarith only [hu_norm']
      _ = γ * ρ := by ring
  let halfNN : NNReal := ⟨1 / 2, by norm_num⟩
  have hcontr : ContractingWith halfNN (hmaps.restrict T _ _) :=
    ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x y => by
      change dist (T x.1) (T y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
      simpa [dist_eq_norm] using hlip x.1 x.2 y.1 y.2⟩
  obtain ⟨u, hu_mem, hu_fix, _, _⟩ := ContractingWith.exists_fixedPoint'
    (isClosed_closedBall.isComplete) hmaps hcontr (mem_closedBall_self (by positivity))
    (edist_ne_top u₀ (T u₀))
  have hGu0 : Gfn u = 0 := by
    have hfix_eq : u - Gfn u / denom = u := hu_fix
    have hdiv0 : Gfn u / denom = 0 := sub_eq_self.mp hfix_eq
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hdenom_ne
  refine ⟨u, hGu0, ?_⟩
  -- Multiplier estimate: 1 + u * Gder u = (1 - M * a0) + (-M * Rval ε u + u * Rder ε u)
  have hu_norm : ‖u‖ ≤ 2 * ρ := by
    rw [mem_closedBall, dist_eq_norm] at hu_mem
    have htri : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
      have := norm_add_le u₀ (u - u₀); simpa using this
    nlinarith only [htri, hu₀_norm, hu_mem, hγ_le, hρ_pos]
  have hCuM : C * u ^ M = -(a0 : ℂ) - Rval ε u := by
    have ha0eq : a 0 ε = (a0 : ℂ) := ha0 ε hε_Icc
    have : Gfn u = (a0 : ℂ) + C * u ^ M + Rval ε u := by
      simp only [Gfn, Rval, ha0eq]; ring
    linear_combination hGu0 - this
  have hmult_eq : (1 : ℂ) + u * Gder u =
      ((1 - (M : ℝ) * a0 : ℝ) : ℂ) + (-(M : ℂ) * Rval ε u + u * Rder ε u) := by
    have hGder_eq : u * Gder u = (M : ℂ) * (C * u ^ M) + u * Rder ε u := by
      simp only [Gder, Rder]
      have hpow : u * u ^ (M - 1) = u ^ M := by
        rw [← pow_succ', Nat.sub_add_cancel hM1]
      calc u * ∑ k ∈ Finset.range D, (↑(k + 1) * a (k + 1) ε * u ^ k)
          = (M : ℂ) * C * (u * u ^ (M - 1)) +
            u * (∑ k ∈ Finset.range D, (↑(k + 1) * a (k + 1) ε * u ^ k) - (M : ℂ) * C * u ^ (M - 1)) := by ring
        _ = (M : ℂ) * (C * u ^ M) +
            u * (∑ k ∈ Finset.range D, (↑(k + 1) * a (k + 1) ε * u ^ k) - (M : ℂ) * C * u ^ (M - 1)) := by
            rw [hpow]; ring
    rw [hGder_eq, hCuM]
    push_cast; ring
  rw [hmult_eq]
  have hMa0_le : (M : ℝ) * a0 ≤ 1 / 2 := by
    have h1 := ha0_lt.le.trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))).mp h1
    linarith
  have herr_le : ‖-(M : ℂ) * Rval ε u + u * Rder ε u‖ ≤ (1 / 2) * ((M : ℝ) * a0) := by
    have hRv := hRval_le ε hε_mem ρ hρ_pos h2ρ_le_1 u hu_norm
    have hRd := hRder_le ε hε_mem ρ hρ_pos h2ρ_le_1 u hu_norm
    have hρ_small : ρ ≤ cC / (4 * (K_const + 2 * K_der) * (cC / q + 1)) :=
      hρ_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    calc ‖-(M : ℂ) * Rval ε u + u * Rder ε u‖
        ≤ ‖-(M : ℂ) * Rval ε u‖ + ‖u * Rder ε u‖ := norm_add_le _ _
      _ = (M : ℝ) * ‖Rval ε u‖ + ‖u‖ * ‖Rder ε u‖ := by
          rw [norm_mul, norm_neg, Complex.norm_natCast, norm_mul]
      _ ≤ (M : ℝ) * (K_const * ((ε + ρ ^ M) * ρ)) + (2 * ρ) * (K_der * (ε + ρ ^ M)) := by
          refine add_le_add ?_ ?_
          · have : ε * ρ + ρ ^ (M + 1) = (ε + ρ ^ M) * ρ := by rw [pow_succ]; ring
            rw [← this]; exact mul_le_mul_of_nonneg_left hRv hM_pos_real.le
          · exact mul_le_mul hu_norm hRd (norm_nonneg _) (by positivity)
      _ ≤ (M : ℝ) * ((K_const + 2 * K_der) * (ε + ρ ^ M) * ρ) := by
          have hεpos := hε.1
          have hnn : 0 ≤ 2 * K_der * (ε + ρ ^ M) * ρ := by positivity
          have hM2 : 1 * (2 * K_der * (ε + ρ ^ M) * ρ) ≤ (M : ℝ) * (2 * K_der * (ε + ρ ^ M) * ρ) :=
            mul_le_mul_of_nonneg_right hMge1 hnn
          linarith only [hM2]
      _ ≤ (M : ℝ) * ((K_const + 2 * K_der) * ((cC / q + 1) * ρ ^ M) * ρ) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_pos_real.le
          have := mul_le_mul_of_nonneg_left hε_add_ρM (by positivity : 0 ≤ K_const + 2 * K_der)
          exact mul_le_mul_of_nonneg_right this hρ_pos.le
      _ = (M : ℝ) * ((K_const + 2 * K_der) * (cC / q + 1) * ρ) * ρ ^ M := by ring
      _ ≤ (M : ℝ) * (cC / 4) * ρ ^ M := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM_pos_real.le) (pow_nonneg hρ_pos.le _)
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K_const + 2 * K_der) * (cC / q + 1))).mp hρ_small
          linarith only [h1]
      _ = (1 / 4) * ((M : ℝ) * a0) := by rw [hρ_pow]; field_simp [hcC_pos.ne']
      _ ≤ (1 / 2) * ((M : ℝ) * a0) := by linarith only [mul_pos hM_pos_real ha0_pos]
  calc ‖((1 - (M : ℝ) * a0 : ℝ) : ℂ) + (-(M : ℂ) * Rval ε u + u * Rder ε u)‖
      ≤ ‖((1 - (M : ℝ) * a0 : ℝ) : ℂ)‖ + ‖-(M : ℂ) * Rval ε u + u * Rder ε u‖ := norm_add_le _ _
    _ = (1 - (M : ℝ) * a0) + ‖-(M : ℂ) * Rval ε u + u * Rder ε u‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith only [hMa0_le])]
    _ ≤ (1 - (M : ℝ) * a0) + (1 / 2) * ((M : ℝ) * a0) := by linarith only [herr_le]
    _ < 1 := by linarith only [mul_pos hM_pos_real ha0_pos]

/-- For every rational angle `α = 2π * p / q` with `q ≥ 2` and `exp (I * α) ≠ 1`,
the outward radial ray `-1 + r * exp (I * α)` enters `interior mandelbrot` for all `r ∈ (1/4, 1/4 + δ)`. -/
theorem rational_ray_mem_interior_mandelbrot {p : ℤ} {q : ℕ} (hq : 2 ≤ q)
    (hne : Complex.exp (Complex.I * ((2 * Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)) ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 / 4 : ℝ) (1 / 4 + δ),
      (-1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)) ∈
        interior OMA.S_mo_226422.mandelbrot := by
  set α : ℝ := 2 * Real.pi * (p : ℝ) / (q : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hζ_pow : ζ ^ q = 1 := by
    rw [← Complex.exp_nat_mul]
    have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hEq : (q : ℂ) * (Complex.I * (α : ℂ)) = (p : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [α]; push_cast; field_simp [hqne]
    rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
  set w₀ : ℂ := (1 / 4 : ℂ) * ζ
  have h14w0 : 1 - 4 * w₀ ≠ 0 := by
    intro h0
    apply hne
    have : 4 * w₀ = ζ := by simp [w₀]
    linear_combination -h0 + this
  obtain ⟨b₀, hb₀⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * w₀) (by norm_num : 0 < 2)
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0; rw [h0] at hb₀; simp at hb₀; exact h14w0 hb₀.symm
  set κ : ℂ := 4 * w₀ / b₀ ^ 2
  let ε₁ : ℝ := min 1 (1 / (2 * (‖κ‖ + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  let cfn : ℝ → ℂ := fun ε => -1 + (((1 + ε : ℝ) : ℂ) * w₀)
  let zarg : ℝ → ℂ := fun ε => 1 - κ * (ε : ℂ)
  let pfn : ℝ → ℂ := fun ε => (-1 + b₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (zarg ε))) / 2
  have hzarg_slit : ∀ ε ∈ Icc (0 : ℝ) ε₁, zarg ε ∈ Complex.slitPlane := by
    intro ε hε
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hnorm : ‖κ * (ε : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1]
      have hle : ε ≤ 1 / (2 * (‖κ‖ + 1)) := hε.2.trans (min_le_right _ _)
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖κ‖ + 1))).mp hle
      nlinarith [hε.1]
    have hre_le : (κ * (ε : ℂ)).re ≤ ‖κ * (ε : ℂ)‖ := Complex.re_le_norm _
    simp only [zarg, Complex.sub_re, Complex.one_re]
    linarith
  have hpfn_quad : ∀ ε ∈ Icc (0 : ℝ) ε₁, pfn ε ^ 2 + pfn ε + ((1 + ε : ℝ) : ℂ) * w₀ = 0 := by
    intro ε hε
    have hz_ne : zarg ε ≠ 0 := Complex.slitPlane_ne_zero (hzarg_slit ε hε)
    have hexp_sq : (Complex.exp ((1 / 2 : ℂ) * Complex.log (zarg ε))) ^ 2 = zarg ε := by
      rw [sq, ← Complex.exp_add]
      have : (1 / 2 : ℂ) * Complex.log (zarg ε) + (1 / 2 : ℂ) * Complex.log (zarg ε) =
          Complex.log (zarg ε) := by ring
      rw [this, Complex.exp_log hz_ne]
    have hb2z : (b₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (zarg ε))) ^ 2 =
        1 - 4 * (((1 + ε : ℝ) : ℂ) * w₀) := by
      rw [mul_pow, hexp_sq]
      simp only [zarg, κ]
      have hb2ne : b₀ ^ 2 ≠ 0 := pow_ne_zero 2 hb₀_ne
      push_cast
      field_simp [hb2ne]
      linear_combination hb₀
    simp only [pfn]
    linear_combination hb2z / 4
  -- LipAtZero for cfn and pfn
  have hcfn_lip : LipAtZero ε₁ cfn := by
    refine ⟨‖w₀‖, norm_nonneg _, fun ε hε => ?_⟩
    have hsub : cfn ε - cfn 0 = (ε : ℂ) * w₀ := by simp [cfn]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1, mul_comm]
  have hpfn_lip : LipAtZero ε₁ pfn := by
    -- Differentiable on Icc 0 ε₁, continuous derivative bounded on compact Icc 0 ε₁
    have hdz : ∀ ε : ℝ, HasDerivAt zarg (-κ) ε := by
      intro ε
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ε := Complex.ofRealCLM.hasDerivAt
      have h2 := (hasDerivAt_const ε (1 : ℂ)).fun_sub (h1.const_mul κ)
      simpa [zarg] using h2
    have hdp : ∀ ε ∈ Icc (0 : ℝ) ε₁,
        HasDerivAt pfn (b₀ * (Complex.exp ((1 / 2 : ℂ) * Complex.log (zarg ε)) *
          ((1 / 2 : ℂ) * ((zarg ε)⁻¹ * (-κ)))) / 2) ε := by
      intro ε hε
      have hlog : HasDerivAt (fun t : ℝ => Complex.log (zarg t)) ((zarg ε)⁻¹ * (-κ)) ε := by
        have hc := (Complex.hasDerivAt_log (hzarg_slit ε hε)).scomp ε (hdz ε)
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((1 / 2 : ℂ) * Complex.log (zarg t)))
          (Complex.exp ((1 / 2 : ℂ) * Complex.log (zarg ε)) * ((1 / 2 : ℂ) * ((zarg ε)⁻¹ * (-κ)))) ε := by
        have h1 := hlog.const_mul (1 / 2 : ℂ)
        have hc := (Complex.hasDerivAt_exp ((1 / 2 : ℂ) * Complex.log (zarg ε))).scomp ε h1
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
      have h1 := ((hexp.const_mul b₀).const_add (-1)).div_const 2
      simpa [pfn] using h1
    have hcont_d : ContinuousOn
        (fun ε : ℝ => b₀ * (Complex.exp ((1 / 2 : ℂ) * Complex.log (zarg ε)) *
          ((1 / 2 : ℂ) * ((zarg ε)⁻¹ * (-κ)))) / 2) (Icc 0 ε₁) := by
      have hzcont : ContinuousOn zarg (Icc 0 ε₁) := by
        unfold zarg; fun_prop
      have hlogc : ContinuousOn (fun ε => Complex.log (zarg ε)) (Icc 0 ε₁) :=
        fun ε hε => (Complex.hasDerivAt_log (hzarg_slit ε hε)).continuousAt.comp_continuousWithinAt (hzcont ε hε)
      have hinvc : ContinuousOn (fun ε => (zarg ε)⁻¹) (Icc 0 ε₁) :=
        hzcont.inv₀ fun ε hε => Complex.slitPlane_ne_zero (hzarg_slit ε hε)
      exact (continuousOn_const.mul ((Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hlogc)).mul (continuousOn_const.mul (hinvc.mul continuousOn_const)))).div_const 2
    obtain ⟨Lp, hLp⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
    refine ⟨max Lp 0, le_max_right _ _, fun ε hε => ?_⟩
    have hmv : ‖pfn ε - pfn 0‖ ≤ (max Lp 0) * (ε - 0) :=
      norm_image_sub_le_of_norm_deriv_le_segment (f := pfn) (C := max Lp 0) (a := 0) (b := ε₁)
        (fun t ht => (hdp t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht_mem : t ∈ Icc (0 : ℝ) ε₁ := ⟨ht.1, ht.2.le⟩
          rw [(hdp t ht_mem).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hε₁_pos t ht_mem)]
          exact (hLp t ht_mem).trans (le_max_left _ _))
        ε hε
    simpa using hmv
  -- Build polyF(ε) = (polyQIter (cfn ε) q).comp (X + C (pfn ε)) - (X + C (pfn ε))
  let polyF : ℝ → Polynomial ℂ := fun ε =>
    (polyQIter (cfn ε) q).comp (X + C (pfn ε)) - (X + C (pfn ε))
  have hF_lip : LipPoly ε₁ polyF :=
    lipPoly_sub
      (lipPoly_comp hε₁_pos.le (lipPoly_polyQIter hε₁_pos.le hcfn_lip q)
        (lipPoly_add (lipPoly_X ε₁) (lipPoly_C hpfn_lip)))
      (lipPoly_add (lipPoly_X ε₁) (lipPoly_C hpfn_lip))
  set D : ℕ := 4 ^ q - 1
  have h4q_ge : 4 ≤ 4 ^ q := by
    have : 4 ^ 1 ≤ 4 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hF_deg : ∀ ε, (polyF ε).natDegree = 4 ^ q ∧ (polyF ε).coeff (4 ^ q) = 1 := by
    intro ε
    obtain ⟨hm, hd⟩ := polyQIter_monic_deg (cfn ε) q
    have hXp_m : (X + C (pfn ε)).Monic := monic_X_add_C _
    have hXp_d : (X + C (pfn ε)).natDegree = 1 := natDegree_X_add_C _
    have hcomp_m : ((polyQIter (cfn ε) q).comp (X + C (pfn ε))).Monic :=
      hm.comp hXp_m (by rw [hXp_d]; norm_num)
    have hcomp_d : ((polyQIter (cfn ε) q).comp (X + C (pfn ε))).natDegree = 4 ^ q := by
      rw [natDegree_comp, hd, hXp_d, mul_one]
    have hlt : (X + C (pfn ε)).natDegree < ((polyQIter (cfn ε) q).comp (X + C (pfn ε))).natDegree := by
      rw [hXp_d, hcomp_d]; omega
    have hdegF : (polyF ε).natDegree = 4 ^ q := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hcomp_d]
    have hlcF : (polyF ε).coeff (4 ^ q) = 1 := by
      rw [← hdegF]
      have hlt_deg : (X + C (pfn ε)).degree < ((polyQIter (cfn ε) q).comp (X + C (pfn ε))).degree :=
        degree_lt_degree hlt
      exact (hcomp_m.sub_of_left hlt_deg).leadingCoeff
    exact ⟨hdegF, hlcF⟩
  have hF_eval : ∀ ε u, (polyF ε).eval u = (Q (cfn ε))^[q] (pfn ε + u) - (pfn ε + u) := by
    intro ε u
    simp only [polyF, eval_sub, eval_comp, eval_add, eval_X, eval_C, polyQIter_eval, add_comm u]
  have hF_c0 : ∀ ε ∈ Icc (0 : ℝ) ε₁, (polyF ε).coeff 0 = 0 := by
    intro ε hε
    rw [Polynomial.coeff_zero_eq_eval_zero, hF_eval, add_zero]
    obtain ⟨hfix, _⟩ := Q_fix_and_deriv_of_quad (hpfn_quad ε hε)
    rw [Function.IsFixedPt.iterate hfix q, sub_self]
  have hF_c1 : ∀ ε ∈ Icc (0 : ℝ) ε₁, (polyF ε).coeff 1 = (((1 + ε : ℝ) ^ q - 1 : ℝ) : ℂ) := by
    intro ε hε
    obtain ⟨hfix, hderiv⟩ := Q_fix_and_deriv_of_quad (hpfn_quad ε hε)
    have hd_pol : HasDerivAt (fun u => (polyF ε).eval u) ((polyF ε).coeff 1) 0 := by
      have hd := (polyF ε).hasDerivAt 0
      have hev : (polyF ε).derivative.eval 0 = (polyF ε).coeff 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rwa [hev] at hd
    have hd_it : HasDerivAt (fun u => (Q (cfn ε))^[q] (pfn ε + u) - (pfn ε + u))
        ((4 * (((1 + ε : ℝ) : ℂ) * w₀)) ^ q - 1) 0 := by
      have hshift : HasDerivAt (fun u : ℂ => pfn ε + u) 1 0 :=
        (hasDerivAt_id (0 : ℂ)).const_add (pfn ε)
      have hQit := hasDerivAt_iterate_periodic (differentiable_Q (cfn ε)) hfix q
      rw [hderiv] at hQit
      have hcomp := HasDerivAt.comp (0 : ℂ) (by simpa using hQit) hshift
      simpa using hcomp.fun_sub hshift
    have hfun_eq : (fun u => (polyF ε).eval u) =
        fun u => (Q (cfn ε))^[q] (pfn ε + u) - (pfn ε + u) := funext (hF_eval ε)
    rw [hfun_eq] at hd_pol
    have heq := hd_pol.unique hd_it
    rw [heq]
    have h4w : 4 * (((1 + ε : ℝ) : ℂ) * w₀) = ((1 + ε : ℝ) : ℂ) * ζ := by
      simp only [w₀]; ring
    rw [h4w, mul_pow, hζ_pow, mul_one]
    push_cast; ring
  let a : ℕ → ℝ → ℂ := fun k ε => (polyF ε).coeff (k + 1)
  have ha0 : ∀ ε ∈ Icc (0 : ℝ) ε₁, a 0 ε = (((1 + ε : ℝ) ^ q - 1 : ℝ) : ℂ) := hF_c1
  have haD : a D 0 = 1 := by
    simp only [a, D]
    have : 4 ^ q - 1 + 1 = 4 ^ q := by omega
    rw [this]
    exact (hF_deg 0).2
  -- Pick smallest M ≥ 1 with a M 0 ≠ 0 (exists since a D 0 = 1 ≠ 0 and D ≥ 3 ≥ 1)
  have hexM : ∃ k : ℕ, 1 ≤ k ∧ a k 0 ≠ 0 := ⟨D, by omega, by rw [haD]; norm_num⟩
  classical
  set M : ℕ := Nat.find hexM
  have hM_spec : 1 ≤ M ∧ a M 0 ≠ 0 := Nat.find_spec hexM
  have hMD : M ≤ D := Nat.find_min' hexM ⟨by omega, by rw [haD]; norm_num⟩
  have ha_zero : ∀ k, 1 ≤ k → k < M → a k 0 = 0 := by
    intro k hk1 hlt
    by_contra hne0
    exact Nat.find_min hexM hlt ⟨hk1, hne0⟩
  have ha_lip : ∀ k ≤ D, LipAtZero ε₁ (a k) := fun k _ => hF_lip.2 (k + 1)
  obtain ⟨δ, hδ_pos, hδ_le, hroot⟩ :=
    parabolic_ray_root_attracting hq hM_spec.1 hMD hM_spec.2 hε₁_pos ha0 ha_zero rfl ha_lip
  refine ⟨δ / 4, by linarith, fun r hr => ?_⟩
  set ε : ℝ := 4 * r - 1
  have hε_mem : ε ∈ Ioo (0 : ℝ) δ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hε_Icc : ε ∈ Icc (0 : ℝ) ε₁ := ⟨hε_mem.1.le, hε_mem.2.le.trans hδ_le⟩
  have hc_eq : (-1 : ℂ) + (r : ℂ) * ζ = cfn ε := by
    simp only [cfn, w₀, ε]; push_cast; ring
  rw [hc_eq]
  obtain ⟨u, hGu0, hmult_lt⟩ := hroot ε hε_mem
  have hF_split : ∀ z : ℂ, (polyF ε).eval z =
      z * ∑ k ∈ Finset.range (D + 1), a k ε * z ^ k := by
    intro z
    have hdeg_lt : (polyF ε).natDegree < D + 2 := by rw [(hF_deg ε).1]; omega
    rw [Polynomial.eval_eq_sum_range' hdeg_lt, Finset.sum_range_succ', hF_c0 ε hε_Icc, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by simp only [a, pow_succ']; ring
  have hfix_q : (Q (cfn ε))^[q] (pfn ε + u) = pfn ε + u := by
    have h1 := hF_eval ε u
    rw [hF_split u, hGu0, mul_zero] at h1
    exact sub_eq_zero.mp h1.symm
  have hfix_2q : (P (cfn ε))^[2 * q] (pfn ε + u) = pfn ε + u := by
    rwa [P_iterate_two]
  have hd_u : deriv ((P (cfn ε))^[2 * q]) (pfn ε + u) =
      1 + u * ∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k) := by
    have hfun_P : (P (cfn ε))^[2 * q] = (Q (cfn ε))^[q] := funext (P_iterate_two (cfn ε) q)
    rw [hfun_P]
    have hd1 : HasDerivAt (fun z => (polyF ε).eval z)
        ((∑ k ∈ Finset.range (D + 1), a k ε * u ^ k) +
          u * ∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k)) u := by
      have hG : HasDerivAt (fun z => ∑ k ∈ Finset.range (D + 1), a k ε * z ^ k)
          (∑ k ∈ Finset.range D, (((k + 1 : ℕ) : ℂ) * a (k + 1) ε * u ^ k)) u := by
        have hsum : HasDerivAt (fun z => ∑ k ∈ Finset.range (D + 1), a k ε * z ^ k)
            (∑ k ∈ Finset.range (D + 1), a k ε * ((k : ℂ) * u ^ (k - 1))) u := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          simpa using (hasDerivAt_pow k u).const_mul (a k ε)
        convert hsum using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hmul := (hasDerivAt_id u).fun_mul hG
      have hEq : (fun z => (polyF ε).eval z) =
          fun z => z * ∑ k ∈ Finset.range (D + 1), a k ε * z ^ k := funext hF_split
      rw [hEq]
      simpa using hmul
    rw [hGu0, zero_add] at hd1
    have hd2 : HasDerivAt (fun z => (Q (cfn ε))^[q] (pfn ε + z) - (pfn ε + z))
        (deriv ((Q (cfn ε))^[q]) (pfn ε + u) - 1) u := by
      have hshift : HasDerivAt (fun z : ℂ => pfn ε + z) 1 u := (hasDerivAt_id u).const_add (pfn ε)
      have hQ : HasDerivAt ((Q (cfn ε))^[q]) (deriv ((Q (cfn ε))^[q]) (pfn ε + u)) (pfn ε + u) :=
        (differentiable_Q_iterate (cfn ε) q (pfn ε + u)).hasDerivAt
      simpa using (HasDerivAt.comp u hQ hshift).fun_sub hshift
    have hEq2 : (fun z => (polyF ε).eval z) =
        fun z => (Q (cfn ε))^[q] (pfn ε + z) - (pfn ε + z) := funext (hF_eval ε)
    rw [hEq2] at hd1
    have := hd2.unique hd1
    linear_combination this
  refine attracting_mem_interior_mandelbrot (by omega : 0 < 2 * q) hfix_2q ?_
  rwa [hd_u]

/-! ### Module 5: Polar Rectangle + 6-line `p = 1` Hadamard Propagation + Repelling 2-Cycle -/

/-- One-step `p = 1` Hadamard three-circles propagation from `closedBall a s` to `closedBall a (3/2 * s)`. -/
lemma hadamard_step {a : ℂ} {s M : ℝ} (hs : 0 < s) (_hM : 0 ≤ M)
    {f : ℕ → ℂ → ℂ} (hdiff : ∀ n, Differentiable ℂ (f n))
    (hbound : ∀ n, ∀ z ∈ closedBall a (9 / 4 * s), ‖f n z‖ ≤ M)
    (hzero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ closedBall a s, ‖f n z‖ ≤ ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ closedBall a (3 / 2 * s), ‖f n z‖ ≤ ε := by
  intro ε hε
  have h23 : Tendsto (fun q : ℕ => M * (2 / 3 : ℝ) ^ q) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul M
  rcases ((tendsto_order.mp h23).2 ε hε).exists with ⟨q, hq⟩
  have h32_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ q := by positivity
  obtain ⟨N, hN⟩ := hzero (ε / (3 / 2 : ℝ) ^ q) (div_pos hε h32_pos)
  refine ⟨N, fun n hn z hz => ?_⟩
  -- First prove ‖f n w‖ ≤ ε on the sphere ‖w - a‖ = 3/2 * s via annulus maximum modulus on f n w / (w - a)^q
  have hsphere : ∀ w ∈ sphere a (3 / 2 * s), ‖f n w‖ ≤ ε := by
    intro w hw
    let A : Set ℂ := {u : ℂ | s < ‖u - a‖ ∧ ‖u - a‖ < 9 / 4 * s}
    have hA_open : IsOpen A :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    have hA_bdd : Bornology.IsBounded A :=
      (isBounded_ball (x := a) (r := 9 / 4 * s)).subset fun u hu => by
        rw [mem_ball, dist_eq_norm]; exact hu.2
    have hclA_sub : closure A ⊆ {u : ℂ | s ≤ ‖u - a‖ ∧ ‖u - a‖ ≤ 9 / 4 * s} := by
      have hcl : IsClosed {u : ℂ | s ≤ ‖u - a‖ ∧ ‖u - a‖ ≤ 9 / 4 * s} :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
      exact hcl.closure_subset_iff.mpr fun u hu => ⟨hu.1.le, hu.2.le⟩
    let g : ℂ → ℂ := fun u => f n u / (u - a) ^ q
    have hg_diff : DiffContOnCl ℂ g A := by
      have hd : DifferentiableOn ℂ g (closure A) := by
        intro u hu
        have hne : u - a ≠ 0 := by
          have hs_le := (hclA_sub hu).1
          rw [← norm_pos_iff]; linarith
        exact ((hdiff n u).differentiableWithinAt).div
          (((differentiable_id.sub (differentiable_const a)).pow q u).differentiableWithinAt)
          (pow_ne_zero q hne)
      exact hd.diffContOnCl
    have hfrA : ∀ u ∈ frontier A, ‖u - a‖ = s ∨ ‖u - a‖ = 9 / 4 * s := by
      intro u hu
      rw [hA_open.frontier_eq] at hu
      have hmem := hclA_sub hu.1
      have hnot : ¬ (s < ‖u - a‖ ∧ ‖u - a‖ < 9 / 4 * s) := hu.2
      by_cases h1 : ‖u - a‖ = s
      · exact Or.inl h1
      · right
        have hlt1 : s < ‖u - a‖ := lt_of_le_of_ne hmem.1 (Ne.symm h1)
        by_contra h2
        exact hnot ⟨hlt1, lt_of_le_of_ne hmem.2 h2⟩
    have hC_bound : ∀ u ∈ frontier A, ‖g u‖ ≤ ε / (3 / 2 * s) ^ q := by
      intro u hu
      rcases hfrA u hu with hEq | hEq
      · rw [norm_div, norm_pow, hEq]
        have hfn_le : ‖f n u‖ ≤ ε / (3 / 2 : ℝ) ^ q := hN n hn u (by rw [mem_closedBall, dist_eq_norm, hEq])
        calc ‖f n u‖ / s ^ q
            ≤ (ε / (3 / 2 : ℝ) ^ q) / s ^ q := div_le_div_of_nonneg_right hfn_le (pow_nonneg hs.le q)
          _ = ε / (3 / 2 * s) ^ q := by rw [div_div, ← mul_pow]
      · rw [norm_div, norm_pow, hEq]
        have hfn_le : ‖f n u‖ ≤ M := hbound n u (by rw [mem_closedBall, dist_eq_norm, hEq])
        calc ‖f n u‖ / (9 / 4 * s) ^ q
            ≤ M / (9 / 4 * s) ^ q := div_le_div_of_nonneg_right hfn_le (by positivity)
          _ = (M * (2 / 3 : ℝ) ^ q) / (3 / 2 * s) ^ q := by
              have hEq94 : (9 / 4 * s : ℝ) ^ q = (3 / 2 * s) ^ q * (3 / 2 : ℝ) ^ q := by
                rw [← mul_pow]; ring_nf
              rw [hEq94]
              field_simp [hs.ne']
              rw [mul_assoc, ← mul_pow]
              norm_num
          _ ≤ ε / (3 / 2 * s) ^ q := div_le_div_of_nonneg_right hq.le (by positivity)
    have hwA : w ∈ closure A := subset_closure ⟨by rw [mem_sphere_iff_norm.mp hw]; linarith,
      by rw [mem_sphere_iff_norm.mp hw]; linarith⟩
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hA_bdd hg_diff hC_bound hwA
    rw [norm_div, norm_pow, mem_sphere_iff_norm.mp hw] at hmax
    exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (3 / 2 * s) ^ q)).mp hmax
  -- Now maximum modulus on ball a (3/2 * s)
  have hcl_ball : closure (ball a (3 / 2 * s)) = closedBall a (3 / 2 * s) :=
    closure_ball a (by linarith)
  have hfr_ball : frontier (ball a (3 / 2 * s)) ⊆ sphere a (3 / 2 * s) := frontier_ball_subset_sphere
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hdiff n).diffContOnCl
    (fun w hw => hsphere w (hfr_ball hw)) ?_
  rwa [hcl_ball]

/-- Polynomial `Φ_n(c) = ((Q c)^[n] 0)^2 + (Q c)^[n] 0 + (c + 1)`. -/
noncomputable def polyOrbit : ℕ → Polynomial ℂ
  | 0 => 0
  | n + 1 => (polyOrbit n) ^ 2 + X

lemma polyOrbit_eval (n : ℕ) (c : ℂ) : (polyOrbit n).eval c = (P c)^[n] 0 := by
  induction n with
  | zero => simp [polyOrbit]
  | succ n ih =>
    rw [polyOrbit, eval_add, eval_pow, eval_X, ih, Function.iterate_succ_apply']
    rfl

noncomputable def polyPhi (n : ℕ) : Polynomial ℂ :=
  (polyOrbit (2 * n)) ^ 2 + polyOrbit (2 * n) + (X + 1)

lemma polyPhi_eval (n : ℕ) (c : ℂ) :
    (polyPhi n).eval c = ((Q c)^[n] 0) ^ 2 + (Q c)^[n] 0 + (c + 1) := by
  simp [polyPhi, polyOrbit_eval, P_iterate_two]

lemma polyPhi_ne_zero (n : ℕ) : polyPhi n ≠ 0 := by
  have hQ0 : ∀ k : ℕ, (Q 0)^[k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [Q, P]
  intro h0
  have hev := congrArg (fun p : Polynomial ℂ => p.eval 0) h0
  have hQ0n := hQ0 n
  rw [polyPhi_eval, hQ0n] at hev
  simp at hev

/-- On `closedBall (-1) (1/16)`, `Q c` contracts `closedBall 0 (1/8)` so `‖Φ_n(c)‖ → 0` uniformly. -/
lemma polyPhi_tendsto_zero_on_small_ball :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ c ∈ closedBall (-1 : ℂ) (1 / 16), ‖(polyPhi n).eval c‖ ≤ ε := by
  have hbound : ∀ c ∈ closedBall (-1 : ℂ) (1 / 16), ∀ n : ℕ, ‖(polyPhi n).eval c‖ ≤ (3 / 4 : ℝ) ^ n := by
    intro c hc n
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hc
    set w : ℂ := c + 1
    have hcw : c = -1 + w := by ring
    have hw : ‖w‖ ≤ 1 / 16 := hc
    -- Q c maps closedBall 0 (1/8) into itself with derivative ≤ 3/4
    have hQmaps : MapsTo (Q c) (closedBall (0 : ℂ) (1 / 8)) (closedBall (0 : ℂ) (1 / 8)) := by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz ⊢
      have hEq : Q c z = (z ^ 2 + w) ^ 2 - 2 * z ^ 2 - w := by
        simp only [Q, P, hcw]; ring
      rw [hEq]
      have hz2 : ‖z ^ 2‖ ≤ 1 / 64 := by rw [norm_pow]; nlinarith [norm_nonneg z]
      have hzw : ‖z ^ 2 + w‖ ≤ 5 / 64 := by
        calc ‖z ^ 2 + w‖ ≤ ‖z ^ 2‖ + ‖w‖ := norm_add_le _ _
          _ ≤ 1 / 64 + 1 / 16 := add_le_add hz2 hw
          _ = 5 / 64 := by norm_num
      have hsq : ‖(z ^ 2 + w) ^ 2‖ ≤ (5 / 64 : ℝ) ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzw 2
      calc ‖(z ^ 2 + w) ^ 2 - 2 * z ^ 2 - w‖
          ≤ ‖(z ^ 2 + w) ^ 2 - 2 * z ^ 2‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ ‖(z ^ 2 + w) ^ 2‖ + ‖2 * z ^ 2‖ + ‖w‖ := add_le_add (norm_sub_le _ _) (le_refl _)
        _ ≤ (5 / 64 : ℝ) ^ 2 + 2 * (1 / 64) + 1 / 16 := by
            have h2z : ‖2 * z ^ 2‖ ≤ 2 * (1 / 64) := by
              rw [norm_mul]; have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
              rw [h2]; linarith
            linarith
        _ ≤ 1 / 8 := by norm_num
    have hQd_le : ∀ z ∈ closedBall (0 : ℂ) (1 / 8), ‖deriv (Q c) z‖ ≤ 3 / 4 := by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      have hd1 : HasDerivAt (P c) (2 * z) z := hasDerivAt_P c z
      have hd2 : HasDerivAt (P c) (2 * (z ^ 2 + c)) (P c z) := hasDerivAt_P c (P c z)
      have hdQ : deriv (Q c) z = 4 * z * (z ^ 2 - 1 + w) := by
        have hQeq : Q c = P c ∘ P c := rfl
        rw [hQeq, (HasDerivAt.comp z hd2 hd1).deriv, hcw]; ring
      rw [hdQ, norm_mul, norm_mul]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      have hz2 : ‖z ^ 2‖ ≤ 1 / 64 := by rw [norm_pow]; nlinarith [norm_nonneg z]
      have hmid : ‖z ^ 2 - 1 + w‖ ≤ 1 + 1 / 64 + 1 / 16 := by
        calc ‖z ^ 2 - 1 + w‖ ≤ ‖z ^ 2 - 1‖ + ‖w‖ := norm_add_le _ _
          _ ≤ ‖z ^ 2‖ + ‖(1 : ℂ)‖ + ‖w‖ := add_le_add (norm_sub_le _ _) (le_refl _)
          _ ≤ 1 / 64 + 1 + 1 / 16 := by simp only [norm_one]; linarith
          _ = 1 + 1 / 64 + 1 / 16 := by ring
      rw [h4]
      nlinarith [norm_nonneg z, norm_nonneg (z ^ 2 - 1 + w)]
    -- Unique root p_1 of z^2 + z + w = 0 inside closedBall 0 (1/8) via ContractingWith on z ↦ -w - z^2
    let f_root : ℂ → ℂ := fun z => -w - z ^ 2
    have hrmaps : MapsTo f_root (closedBall (0 : ℂ) (1 / 8)) (closedBall (0 : ℂ) (1 / 8)) := by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz ⊢
      calc ‖-w - z ^ 2‖ ≤ ‖-w‖ + ‖z ^ 2‖ := norm_sub_le _ _
        _ = ‖w‖ + ‖z‖ ^ 2 := by rw [norm_neg, norm_pow]
        _ ≤ 1 / 16 + (1 / 8) ^ 2 := by nlinarith [norm_nonneg z]
        _ ≤ 1 / 8 := by norm_num
    have hrlip : ∀ z₁ ∈ closedBall (0 : ℂ) (1 / 8), ∀ z₂ ∈ closedBall (0 : ℂ) (1 / 8),
        ‖f_root z₁ - f_root z₂‖ ≤ (1 / 4) * ‖z₁ - z₂‖ := by
      intro z₁ hz₁ z₂ hz₂
      rw [mem_closedBall, dist_zero_right] at hz₁ hz₂
      have hsub : f_root z₁ - f_root z₂ = -(z₁ + z₂) * (z₁ - z₂) := by simp [f_root]; ring
      rw [hsub, norm_mul, norm_neg]
      have hsum : ‖z₁ + z₂‖ ≤ 1 / 4 := (norm_add_le z₁ z₂).trans (by linarith)
      exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    have hrcontr : ContractingWith ⟨1 / 4, by norm_num⟩ (hrmaps.restrict f_root _ _) :=
      ⟨show (1 / 4 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x y => by
        change dist (f_root x.1) (f_root y.1) ≤ (1 / 4 : ℝ) * dist x.1 y.1
        simpa [dist_eq_norm] using hrlip x.1 x.2 y.1 y.2⟩
    obtain ⟨p, hp_mem, hp_fix, _, _⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete hrmaps hrcontr (mem_closedBall_self (by norm_num))
      (edist_ne_top 0 (f_root 0))
    have hp_quad : p ^ 2 + p + w = 0 := by
      have : -w - p ^ 2 = p := hp_fix
      linear_combination -this
    have hp_Qfix : Q c p = p := by
      rw [hcw]; exact (Q_fix_and_deriv_of_quad hp_quad).1
    have hQlip : ∀ z₁ ∈ closedBall (0 : ℂ) (1 / 8), ∀ z₂ ∈ closedBall (0 : ℂ) (1 / 8),
        ‖Q c z₁ - Q c z₂‖ ≤ (3 / 4) * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ =>
      (convex_closedBall (0 : ℂ) (1 / 8)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => differentiable_Q c z) hQd_le hz₂ hz₁
    have hit_mem : ∀ k : ℕ, (Q c)^[k] 0 ∈ closedBall (0 : ℂ) (1 / 8) := by
      intro k
      induction k with
      | zero => exact mem_closedBall_self (by norm_num)
      | succ k ih => rw [Function.iterate_succ_apply']; exact hQmaps ih
    have hit_dist : ∀ k : ℕ, ‖(Q c)^[k] 0 - p‖ ≤ (3 / 4 : ℝ) ^ k * (1 / 8) := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero_apply, zero_sub, norm_neg, pow_zero, one_mul]
        simpa [mem_closedBall, dist_zero_right] using hp_mem
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← hp_Qfix]
        calc ‖Q c ((Q c)^[k] 0) - Q c p‖
            ≤ (3 / 4) * ‖(Q c)^[k] 0 - p‖ := hQlip _ (hit_mem k) _ hp_mem
          _ ≤ (3 / 4) * ((3 / 4) ^ k * (1 / 8)) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (3 / 4) ^ (k + 1) * (1 / 8) := by rw [pow_succ']; ring
    rw [polyPhi_eval]
    set zn : ℂ := (Q c)^[n] 0
    have hfac : zn ^ 2 + zn + (c + 1) = (zn - p) * (zn + p + 1) := by
      have : zn ^ 2 + zn + w = (zn - p) * (zn + p + 1) := by linear_combination hp_quad
      simpa [w] using this
    rw [hfac, norm_mul]
    have hzn_norm : ‖zn‖ ≤ 1 / 8 := by simpa [mem_closedBall, dist_zero_right] using hit_mem n
    have hp_norm : ‖p‖ ≤ 1 / 8 := by simpa [mem_closedBall, dist_zero_right] using hp_mem
    have h2 : ‖zn + p + 1‖ ≤ 2 := by
      calc ‖zn + p + 1‖ ≤ ‖zn + p‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖zn‖ + ‖p‖ + 1 := add_le_add (norm_add_le _ _) (by simp)
        _ ≤ 1 / 8 + 1 / 8 + 1 := by linarith
        _ ≤ 2 := by norm_num
    calc ‖zn - p‖ * ‖zn + p + 1‖
        ≤ ((3 / 4 : ℝ) ^ n * (1 / 8)) * 2 :=
          mul_le_mul (hit_dist n) h2 (norm_nonneg _) (by positivity)
      _ ≤ (3 / 4 : ℝ) ^ n := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) n]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rcases ((tendsto_order.mp ht).2 ε hε).exists with ⟨N, hN⟩
  refine ⟨N, fun n hn c hc => ?_⟩
  have hmono : (3 / 4 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact (hbound c hc n).trans (hmono.trans hN.le)

/-- If `‖c + 1‖ > 1/4` and `Φ_n(c) → 0`, then `Φ_N(c) = 0` for some `N` (repelling 2-cycle). -/
lemma exists_polyPhi_eq_zero_of_repelling {c : ℂ} (hgt : 1 / 4 < ‖c + 1‖)
    (htend : Tendsto (fun n : ℕ => (polyPhi n).eval c) atTop (𝓝 0)) :
    ∃ N : ℕ, (polyPhi N).eval c = 0 := by
  set w : ℂ := c + 1
  have hcw : c = -1 + w := by ring
  obtain ⟨p₁, hp₁⟩ := exists_quad_root w
  let p₂ : ℂ := -1 - p₁
  have hp₂ : p₂ ^ 2 + p₂ + w = 0 := by simp only [p₂]; linear_combination hp₁
  have hne : p₁ ≠ p₂ := by
    intro heq
    have hp1eq : p₁ = -(1 / 2 : ℂ) := by
      have : p₁ = -1 - p₁ := heq
      linear_combination this / 2
    have hw_eq : w = 1 / 4 := by
      rw [hp1eq] at hp₁; linear_combination hp₁
    have hnw : ‖w‖ = 1 / 4 := by rw [hw_eq]; norm_num
    linarith
  have hQ₁ := Q_fix_and_deriv_of_quad hp₁
  have hQ₂ := Q_fix_and_deriv_of_quad hp₂
  rw [← hcw] at hQ₁ hQ₂
  set κ : ℝ := (1 + 4 * ‖w‖) / 2 with hκ_def
  have hκ_gt : 1 < κ := by linarith
  have hκ_lt : κ < 4 * ‖w‖ := by linarith
  -- Local expansion near p₁ and p₂: ‖Q c z - pⱼ‖ ≥ κ * ‖z - pⱼ‖ for small ρ
  have hex_rep : ∀ p : ℂ, Q c p = p → deriv (Q c) p = 4 * w →
      ∃ ρ > 0, ∀ z ∈ ball p ρ, κ * ‖z - p‖ ≤ ‖Q c z - p‖ := by
    intro p hfix hder
    have hhd : HasDerivAt (Q c) (4 * w) p := by
      rw [← hder]; exact (differentiable_Q c p).hasDerivAt
    have ho := hhd.isLittleO
    have hpos : 0 < 4 * ‖w‖ - κ := by linarith
    have hev := ho.bound hpos
    rcases Metric.mem_nhds_iff.mp hev with ⟨ρ, hρ, hρsub⟩
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    have h1 : ‖Q c z - Q c p - (z - p) • (4 * w)‖ ≤ (4 * ‖w‖ - κ) * ‖z - p‖ := hρsub hz
    rw [hfix, smul_eq_mul] at h1
    have htri := norm_sub_norm_le ((z - p) * (4 * w)) (Q c z - p)
    have h4w : ‖(z - p) * (4 * w)‖ = 4 * ‖w‖ * ‖z - p‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]; ring
    rw [h4w] at htri
    have hsym : ‖(z - p) * (4 * w) - (Q c z - p)‖ = ‖Q c z - p - (z - p) * (4 * w)‖ :=
      norm_sub_rev _ _
    linarith
  obtain ⟨ρa, hρa, hrepa⟩ := hex_rep p₁ hQ₁.1 hQ₁.2
  obtain ⟨ρb, hρb, hrepb⟩ := hex_rep p₂ hQ₂.1 hQ₂.2
  set ρ : ℝ := min (min ρa ρb) (‖p₁ - p₂‖ / 3)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρa hρb) (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num))
  -- Continuity of Q c at p₁ and p₂ gives ρ₁ ∈ (0, ρ] so z ∈ ball pⱼ ρ₁ ⇒ Q c z ∈ ball pⱼ ρ
  have hc1 := (differentiable_Q c).continuous.continuousAt (x := p₁)
  have hc2 := (differentiable_Q c).continuous.continuousAt (x := p₂)
  rcases Metric.mem_nhds_iff.mp (hc1 (by rw [hQ₁.1]; exact ball_mem_nhds p₁ hρ_pos)) with ⟨r₁, hr₁, hr₁sub⟩
  rcases Metric.mem_nhds_iff.mp (hc2 (by rw [hQ₂.1]; exact ball_mem_nhds p₂ hρ_pos)) with ⟨r₂, hr₂, hr₂sub⟩
  set ρ₁ : ℝ := min ρ (min r₁ r₂)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_pos (lt_min hr₁ hr₂)
  have hρ₁_le_ρ : ρ₁ ≤ ρ := min_le_left _ _
  have htend_norm : Tendsto (fun n : ℕ => ‖(polyPhi n).eval c‖) atTop (𝓝 0) := by simpa using htend.norm
  have hlt_ev := (tendsto_order.mp htend_norm).2 (ρ₁ ^ 2) (by positivity)
  rcases Filter.eventually_atTop.mp hlt_ev with ⟨N, hN⟩
  have hmin_lt : ∀ n ≥ N, ‖(Q c)^[n] 0 - p₁‖ < ρ₁ ∨ ‖(Q c)^[n] 0 - p₂‖ < ρ₁ := by
    intro n hn
    have hphi : (polyPhi n).eval c = ((Q c)^[n] 0 - p₁) * ((Q c)^[n] 0 - p₂) := by
      rw [polyPhi_eval]
      have : ((Q c)^[n] 0) ^ 2 + (Q c)^[n] 0 + w = ((Q c)^[n] 0 - p₁) * ((Q c)^[n] 0 - p₂) := by
        simp only [p₂]; linear_combination hp₁
      simpa [w] using this
    have hlt := hN n hn
    rw [hphi, norm_mul] at hlt
    by_contra hboth
    push Not at hboth
    have := mul_le_mul hboth.1 hboth.2 hρ₁_pos.le (norm_nonneg _)
    linarith [sq ρ₁]
  -- Helper: once z_N stays within ρ₁ of p_j, it must equal p_j
  have hkill : ∀ (p q : ℂ), Q c p = p → (∀ z ∈ ball p ρ, κ * ‖z - p‖ ≤ ‖Q c z - p‖) →
      (∀ z ∈ ball p ρ₁, Q c z ∈ ball p ρ) → 3 * ρ ≤ ‖p - q‖ →
      (∀ n ≥ N, ‖(Q c)^[n] 0 - p‖ < ρ₁ ∨ ‖(Q c)^[n] 0 - q‖ < ρ₁) →
      ‖(Q c)^[N] 0 - p‖ < ρ₁ → (Q c)^[N] 0 = p := by
    intro p q hpfix hrep hmap hsep hdisj hstart
    have hstay : ∀ k : ℕ, ‖(Q c)^[N + k] 0 - p‖ < ρ₁ := by
      intro k
      induction k with
      | zero => simpa using hstart
      | succ k ih =>
        have hstep : ‖(Q c)^[N + (k + 1)] 0 - p‖ < ρ := by
          have : (Q c)^[N + (k + 1)] 0 = Q c ((Q c)^[N + k] 0) := by
            rw [← add_assoc, Function.iterate_succ_apply']
          rw [this]
          have := hmap _ (by rw [mem_ball, dist_eq_norm]; exact ih)
          simpa [mem_ball, dist_eq_norm] using this
        rcases hdisj (N + (k + 1)) (by omega) with h1 | h2
        · exact h1
        · exfalso
          have htri : ‖p - q‖ ≤ ‖(Q c)^[N + (k + 1)] 0 - p‖ + ‖(Q c)^[N + (k + 1)] 0 - q‖ := by
            calc ‖p - q‖ = ‖-((Q c)^[N + (k + 1)] 0 - p) + ((Q c)^[N + (k + 1)] 0 - q)‖ := by ring_nf
              _ ≤ ‖-((Q c)^[N + (k + 1)] 0 - p)‖ + ‖(Q c)^[N + (k + 1)] 0 - q‖ := norm_add_le _ _
              _ = ‖(Q c)^[N + (k + 1)] 0 - p‖ + ‖(Q c)^[N + (k + 1)] 0 - q‖ := by rw [norm_neg]
          linarith
    have hgrow : ∀ k : ℕ, κ ^ k * ‖(Q c)^[N] 0 - p‖ ≤ ‖(Q c)^[N + k] 0 - p‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hmem : (Q c)^[N + k] 0 ∈ ball p ρ := by
          rw [mem_ball, dist_eq_norm]; exact (hstay k).trans_le hρ₁_le_ρ
        have hst := hrep _ hmem
        have hEq : Q c ((Q c)^[N + k] 0) = (Q c)^[N + (k + 1)] 0 := by
          rw [← add_assoc, Function.iterate_succ_apply']
        rw [hEq] at hst
        calc κ ^ (k + 1) * ‖(Q c)^[N] 0 - p‖
            = κ * (κ ^ k * ‖(Q c)^[N] 0 - p‖) := by rw [pow_succ']; ring
          _ ≤ κ * ‖(Q c)^[N + k] 0 - p‖ := mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ ‖(Q c)^[N + (k + 1)] 0 - p‖ := hst
    by_contra hne0
    have hpos0 : 0 < ‖(Q c)^[N] 0 - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne0)
    have hκ_inf := tendsto_pow_atTop_atTop_of_one_lt hκ_gt
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp hκ_inf (ρ₁ / ‖(Q c)^[N] 0 - p‖)
    have hge : ρ₁ ≤ κ ^ k * ‖(Q c)^[N] 0 - p‖ := (div_le_iff₀ hpos0).mp (hk k (le_refl k))
    linarith [hgrow k, hstay k]
  refine ⟨N, ?_⟩
  rw [polyPhi_eval]
  change ((Q c)^[N] 0) ^ 2 + (Q c)^[N] 0 + w = 0
  rcases hmin_lt N (le_refl N) with h1 | h2
  · have hEq := hkill p₁ p₂ hQ₁.1
      (fun z hz => hrepa z (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz))
      (fun z hz => hr₁sub (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz))
      (by have := min_le_right (min ρa ρb) (‖p₁ - p₂‖ / 3); linarith) hmin_lt h1
    rw [hEq]; exact hp₁
  · have hEq := hkill p₂ p₁ hQ₂.1
      (fun z hz => hrepb z (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz))
      (fun z hz => hr₂sub (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz))
      (by rw [norm_sub_rev]; have := min_le_right (min ρa ρb) (‖p₁ - p₂‖ / 3); linarith)
      (fun n hn => (hmin_lt n hn).symm) h2
    rw [hEq]; exact hp₂

/-- No outer circular arc `{ -1 + r₀ e^{i α} | α ∈ [α₁, α₂] }` with `r₀ > 1/4` can lie in `M`
when both bounding radial rays lie in `M`. -/
theorem not_arc_subset_mandelbrot {α₁ α₂ r₀ : ℝ}
    (hα_lt : α₁ < α₂) (hα_small : α₂ - α₁ < Real.pi / 2) (hr₀ : 1 / 4 < r₀)
    (hray1 : ∀ ρ ∈ Icc (1 / 4 : ℝ) r₀, (-1 : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)) ∈ OMA.S_mo_226422.mandelbrot)
    (hray2 : ∀ ρ ∈ Icc (1 / 4 : ℝ) r₀, (-1 : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) ∈ OMA.S_mo_226422.mandelbrot)
    (harc : ∀ α ∈ Icc α₁ α₂, (-1 : ℂ) + (r₀ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ∈ OMA.S_mo_226422.mandelbrot) :
    False := by
  set αm : ℝ := (α₁ + α₂) / 2 with hαm_def
  set β : ℝ := (α₂ - α₁) / 2 with hβ_def
  have hβ_pos : 0 < β := by linarith
  have hβ_lt : β < Real.pi / 4 := by linarith
  have hβ_lt2 : β < Real.pi / 2 := by linarith [Real.pi_pos]
  set t : ℝ := Real.tan β with ht_def
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hβ_pos hβ_lt2
  let rot : ℂ := Complex.exp (Complex.I * (αm : ℂ))
  let rot_inv : ℂ := Complex.exp (-Complex.I * (αm : ℂ))
  have hrot_norm : ‖rot‖ = 1 := by
    simp only [rot]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I αm
  have hrot_inv_norm : ‖rot_inv‖ = 1 := by
    have : -Complex.I * (αm : ℂ) = ((-αm : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show rot_inv = Complex.exp (((-αm : ℝ) : ℂ) * Complex.I) by simp [rot_inv, this]]
    exact Complex.norm_exp_ofReal_mul_I (-αm)
  have hrot_mul : rot * rot_inv = 1 := by
    simp only [rot, rot_inv, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  let ψ : ℂ → ℂ := fun c => rot_inv * (c + 1)
  have hψ_inv : ∀ c : ℂ, (-1 : ℂ) + rot * ψ c = c := by
    intro c
    simp only [ψ]
    calc (-1 : ℂ) + rot * (rot_inv * (c + 1))
        = (-1 : ℂ) + (rot * rot_inv) * (c + 1) := by ring
      _ = c := by rw [hrot_mul]; ring
  have hψ_norm : ∀ c : ℂ, ‖ψ c‖ = ‖c + 1‖ := by
    intro c; simp [ψ, hrot_inv_norm]
  let U : Set ℂ := {c : ℂ | 0 < (ψ c).re ∧ 1 / 4 < ‖ψ c‖ ∧ ‖ψ c‖ < r₀ ∧ |(ψ c).im| < t * (ψ c).re}
  have hψ_cont : Continuous ψ := continuous_const.mul (continuous_id.add continuous_const)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hψ_cont)).inter
      ((isOpen_lt continuous_const hψ_cont.norm).inter
        ((isOpen_lt hψ_cont.norm continuous_const).inter
          (isOpen_lt (Complex.continuous_im.comp hψ_cont).abs
            (continuous_const.mul (Complex.continuous_re.comp hψ_cont)))))
  have hU_bdd : Bornology.IsBounded U :=
    (isBounded_ball (x := (-1 : ℂ)) (r := r₀)).subset fun c hc => by
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add, ← hψ_norm]
      exact hc.2.2.1
  let Kset : Set ℂ := {c : ℂ | 0 ≤ (ψ c).re ∧ 1 / 4 ≤ ‖ψ c‖ ∧ ‖ψ c‖ ≤ r₀ ∧ |(ψ c).im| ≤ t * (ψ c).re}
  have hKset_closed : IsClosed Kset :=
    (isClosed_le continuous_const (Complex.continuous_re.comp hψ_cont)).inter
      ((isClosed_le continuous_const hψ_cont.norm).inter
        ((isClosed_le hψ_cont.norm continuous_const).inter
          (isClosed_le (Complex.continuous_im.comp hψ_cont).abs
            (continuous_const.mul (Complex.continuous_re.comp hψ_cont)))))
  have hclU_sub : closure U ⊆ Kset :=
    hKset_closed.closure_subset_iff.mpr fun c hc => ⟨hc.1.le, hc.2.1.le, hc.2.2.1.le, hc.2.2.2.le⟩
  -- Helper: any nonzero u with u.re > 0 and |u.im| ≤ t * u.re is ‖u‖ * exp (I * θ) with θ ∈ [-β, β]
  have hpolar : ∀ u : ℂ, 0 < u.re → |u.im| ≤ t * u.re →
      ∃ θ ∈ Icc (-β) β, u = (‖u‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro u hre him
    set θ : ℝ := Real.arctan (u.im / u.re)
    have hdiv_le : |u.im / u.re| ≤ t := by
      rw [abs_div, abs_of_pos hre]
      exact (div_le_iff₀ hre).mpr him
    have hθ_mem : θ ∈ Icc (-β) β := by
      rw [abs_le] at hdiv_le
      have htan_neg : Real.tan (-β) = -t := by simp [t, Real.tan_neg]
      constructor
      · rw [← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi / 2) < -β)
            (by linarith [Real.pi_pos] : -β < Real.pi / 2), htan_neg]
        exact Real.arctan_mono hdiv_le.1
      · rw [← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi / 2) < β) hβ_lt2]
        exact Real.arctan_mono hdiv_le.2
    refine ⟨θ, hθ_mem, ?_⟩
    have hcos : Real.cos θ = u.re / ‖u‖ := by
      rw [Real.cos_arctan]
      have hnorm_eq : ‖u‖ = u.re * Real.sqrt (1 + (u.im / u.re) ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have h1 : u.re ^ 2 + u.im ^ 2 = u.re ^ 2 * (1 + (u.im / u.re) ^ 2) := by
          field_simp [hre.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hre.le]
      rw [hnorm_eq]
      have hsq_pos : 0 < Real.sqrt (1 + (u.im / u.re) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hre.ne', hsq_pos.ne']
    have hsin : Real.sin θ = u.im / ‖u‖ := by
      rw [Real.sin_arctan]
      have hnorm_eq : ‖u‖ = u.re * Real.sqrt (1 + (u.im / u.re) ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have h1 : u.re ^ 2 + u.im ^ 2 = u.re ^ 2 * (1 + (u.im / u.re) ^ 2) := by
          field_simp [hre.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hre.le]
      rw [hnorm_eq]
      have hsq_pos : 0 < Real.sqrt (1 + (u.im / u.re) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hre.ne', hsq_pos.ne']
    have hnorm_pos : 0 < ‖u‖ := by
      have := Complex.re_le_norm u; linarith
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re, mul_comm Complex.I, hcos]
      field_simp [hnorm_pos.ne']
    · simp [Complex.exp_ofReal_mul_I_im, mul_comm Complex.I, hsin]
      field_simp [hnorm_pos.ne']
  -- Show frontier U ⊆ mandelbrot
  have hfr_sub : frontier U ⊆ OMA.S_mo_226422.mandelbrot := by
    intro c hc
    rw [hU_open.frontier_eq] at hc
    have hK := hclU_sub hc.1
    have hre_pos : 0 < (ψ c).re := by
      by_contra hle
      push Not at hle
      have hre0 : (ψ c).re = 0 := le_antisymm hle hK.1
      have him0 : (ψ c).im = 0 := by
        have : |(ψ c).im| ≤ 0 := by simpa [hre0] using hK.2.2.2
        exact abs_nonpos_iff.mp this
      have hψ0 : ψ c = 0 := Complex.ext hre0 him0
      have hnorm0 : ‖ψ c‖ = 0 := by rw [hψ0, norm_zero]
      linarith [hK.2.1]
    have hnotU := hc.2
    by_cases h1 : ‖ψ c‖ = 1 / 4
    · apply closedBall_period2_subset_mandelbrot
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, ← hψ_norm, h1]
    by_cases h2 : ‖ψ c‖ = r₀
    · obtain ⟨θ, hθ, hu⟩ := hpolar (ψ c) hre_pos hK.2.2.2
      rw [h2] at hu
      have hcEq : c = (-1 : ℂ) + (r₀ : ℂ) * Complex.exp (Complex.I * ((αm + θ : ℝ) : ℂ)) := by
        rw [← hψ_inv c, hu]
        simp only [rot]; push_cast
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; ring
      rw [hcEq]
      exact harc (αm + θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    -- Otherwise |(ψ c).im| = t * (ψ c).re
    have h3 : |(ψ c).im| = t * (ψ c).re := by
      by_contra hne3
      exact hnotU ⟨hre_pos, lt_of_le_of_ne hK.2.1 (Ne.symm h1),
        lt_of_le_of_ne hK.2.2.1 h2, lt_of_le_of_ne hK.2.2.2 hne3⟩
    have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt2⟩
    have hnorm_eq : ‖ψ c‖ = (ψ c).re / Real.cos β := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have him_sq : (ψ c).im ^ 2 = t ^ 2 * (ψ c).re ^ 2 := by
        rw [← sq_abs, h3, mul_pow]
      rw [him_sq]
      have h1t : 1 + t ^ 2 = 1 / (Real.cos β) ^ 2 := by
        simp only [t, Real.tan_eq_sin_div_cos, div_pow]
        field_simp [hcos_pos.ne']
        linarith [Real.sin_sq_add_cos_sq β]
      have hfact : (ψ c).re ^ 2 + t ^ 2 * (ψ c).re ^ 2 = ((ψ c).re / Real.cos β) ^ 2 := by
        calc (ψ c).re ^ 2 + t ^ 2 * (ψ c).re ^ 2 = (ψ c).re ^ 2 * (1 + t ^ 2) := by ring
          _ = (ψ c).re ^ 2 * (1 / (Real.cos β) ^ 2) := by rw [h1t]
          _ = ((ψ c).re / Real.cos β) ^ 2 := by rw [div_pow]; ring
      rw [hfact, Real.sqrt_sq (div_nonneg hre_pos.le hcos_pos.le)]
    rcases eq_or_eq_neg_of_abs_eq h3 with him_pos | him_neg
    · have hψ_eq : ψ c = (‖ψ c‖ : ℂ) * Complex.exp (Complex.I * (β : ℂ)) := by
        apply Complex.ext
        · have hrhs : ((‖ψ c‖ : ℂ) * Complex.exp (Complex.I * (β : ℂ))).re = ‖ψ c‖ * Real.cos β := by
            rw [mul_comm Complex.I (β : ℂ), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re]; ring
          rw [hrhs, hnorm_eq]; field_simp [hcos_pos.ne']
        · have hrhs : ((‖ψ c‖ : ℂ) * Complex.exp (Complex.I * (β : ℂ))).im = ‖ψ c‖ * Real.sin β := by
            rw [mul_comm Complex.I (β : ℂ), Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_im]; ring
          rw [hrhs, hnorm_eq, him_pos, ht_def, Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
      have hcEq : c = (-1 : ℂ) + (‖ψ c‖ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) := by
        conv_lhs => rw [← hψ_inv c, hψ_eq]
        simp only [rot]; rw [mul_left_comm, ← Complex.exp_add]
        have : Complex.I * (αm : ℂ) + Complex.I * (β : ℂ) = Complex.I * (α₂ : ℂ) := by
          rw [hαm_def, hβ_def]; push_cast; ring
        rw [this]
      rw [hcEq]
      exact hray2 ‖ψ c‖ ⟨hK.2.1, hK.2.2.1⟩
    · have hψ_eq : ψ c = (‖ψ c‖ : ℂ) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) := by
        apply Complex.ext
        · have hrhs : ((‖ψ c‖ : ℂ) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ))).re = ‖ψ c‖ * Real.cos β := by
            rw [mul_comm Complex.I ((-β : ℝ) : ℂ), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
          rw [hrhs, hnorm_eq]; field_simp [hcos_pos.ne']
        · have hrhs : ((‖ψ c‖ : ℂ) * Complex.exp (Complex.I * ((-β : ℝ) : ℂ))).im = -(‖ψ c‖ * Real.sin β) := by
            rw [mul_comm Complex.I ((-β : ℝ) : ℂ), Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
          rw [hrhs, hnorm_eq, him_neg, ht_def, Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
      have hcEq : c = (-1 : ℂ) + (‖ψ c‖ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)) := by
        conv_lhs => rw [← hψ_inv c, hψ_eq]
        simp only [rot]; rw [mul_left_comm, ← Complex.exp_add]
        have : Complex.I * (αm : ℂ) + Complex.I * ((-β : ℝ) : ℂ) = Complex.I * (α₁ : ℂ) := by
          rw [hαm_def, hβ_def]; push_cast; ring
        rw [this]
      rw [hcEq]
      exact hray1 ‖ψ c‖ ⟨hK.2.1, hK.2.2.1⟩
  -- Maximum Modulus Principle: closure U ⊆ mandelbrot!
  have hclU_mand : closure U ⊆ OMA.S_mo_226422.mandelbrot := by
    intro c hc
    rw [mem_mandelbrot_iff]
    intro n
    have hdiff_n : Differentiable ℂ (fun z => (polyOrbit n).eval z) := (polyOrbit n).differentiable
    have hfr_le : ∀ z ∈ frontier U, ‖(polyOrbit n).eval z‖ ≤ 2 := fun z hz => by
      rw [polyOrbit_eval]; exact norm_le_two_of_mem_mandelbrot (hfr_sub hz) n
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff_n.diffContOnCl hfr_le hc
    rwa [polyOrbit_eval] at hle
  -- Open disk D = ball c_mid R around c_mid = -1 + (1/4) * rot lies inside mandelbrot!
  set R : ℝ := min ((r₀ - 1 / 4) / 2) (min (1 / 8) (t / 16)) with hR_def
  have hR_pos : 0 < R := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  set c_mid : ℂ := (-1 : ℂ) + (1 / 4 : ℂ) * rot
  have hD_sub : ball c_mid R ⊆ OMA.S_mo_226422.mandelbrot := by
    intro c hc
    rw [mem_ball, dist_eq_norm] at hc
    have hψ_dist : ‖ψ c - 1 / 4‖ < R := by
      have hEq : ψ c - 1 / 4 = rot_inv * (c - c_mid) := by
        simp only [ψ, c_mid]
        calc rot_inv * (c + 1) - 1 / 4
            = rot_inv * (c + 1) - (rot * rot_inv) * (1 / 4) := by rw [hrot_mul, one_mul]
          _ = rot_inv * (c - (-1 + 1 / 4 * rot)) := by ring
      rw [hEq, norm_mul, hrot_inv_norm, one_mul]; exact hc
    by_cases hle : ‖ψ c‖ ≤ 1 / 4
    · apply closedBall_period2_subset_mandelbrot
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, ← hψ_norm]; exact hle
    · push Not at hle
      apply hclU_mand
      apply subset_closure
      have hre_gt : 1 / 8 < (ψ c).re := by
        have habs : |(ψ c).re - 1 / 4| ≤ ‖ψ c - 1 / 4‖ := by
          have := Complex.abs_re_le_norm (ψ c - 1 / 4)
          simpa using this
        have hR8 : R ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
        have hlow := (abs_lt.mp (habs.trans_lt hψ_dist)).1
        linarith
      have him_lt : |(ψ c).im| < t * (ψ c).re := by
        have habs : |(ψ c).im| ≤ ‖ψ c - 1 / 4‖ := by
          have := Complex.abs_im_le_norm (ψ c - 1 / 4)
          simpa using this
        have hRt : R ≤ t / 16 := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith
      have hnorm_lt : ‖ψ c‖ < r₀ := by
        have htri : ‖ψ c‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖ψ c - 1 / 4‖ := by
          have := norm_add_le (1 / 4 : ℂ) (ψ c - 1 / 4); simpa using this
        have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
        have hRr : R ≤ (r₀ - 1 / 4) / 2 := min_le_left _ _
        linarith
      exact ⟨by linarith, hle, hnorm_lt, him_lt⟩
  -- Propagate Φ_n → 0 from closedBall (-1) s along radial segment to c_out = -1 + (1/4 + R/4) * rot!
  set s : ℝ := min (R / 8) (1 / 64) with hs_def
  have hs_pos : 0 < s := lt_min (by linarith) (by norm_num)
  have hs_le16 : s ≤ 1 / 16 := (min_le_right _ _).trans (by norm_num)
  have h3s_le_R : 9 / 4 * s < R / 2 := by
    have : s ≤ R / 8 := min_le_left _ _
    linarith
  have hseg_mand : ∀ τ ∈ Icc (0 : ℝ) (1 / 4 + R / 4),
      closedBall ((-1 : ℂ) + (τ : ℂ) * rot) (9 / 4 * s) ⊆ OMA.S_mo_226422.mandelbrot := by
    intro τ hτ c hc
    rw [mem_closedBall, dist_eq_norm] at hc
    by_cases hnear : 1 / 4 - R / 2 ≤ τ
    · apply hD_sub
      rw [mem_ball, dist_eq_norm]
      calc ‖c - c_mid‖
          = ‖(c - ((-1 : ℂ) + (τ : ℂ) * rot)) + (((τ - 1 / 4 : ℝ) : ℂ) * rot)‖ := by
            simp only [c_mid]; push_cast; ring_nf
        _ ≤ ‖c - ((-1 : ℂ) + (τ : ℂ) * rot)‖ + ‖((τ - 1 / 4 : ℝ) : ℂ) * rot‖ := norm_add_le _ _
        _ = ‖c - ((-1 : ℂ) + (τ : ℂ) * rot)‖ + |τ - 1 / 4| := by
            rw [norm_mul, hrot_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ < R / 2 + R / 2 := by
            have habs : |τ - 1 / 4| ≤ R / 2 := abs_le.mpr ⟨by linarith, by linarith [hτ.2]⟩
            linarith
        _ = R := by ring
    · push Not at hnear
      apply closedBall_period2_subset_mandelbrot
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      calc ‖c + 1‖
          = ‖(c - ((-1 : ℂ) + (τ : ℂ) * rot)) + (τ : ℂ) * rot‖ := by ring_nf
        _ ≤ ‖c - ((-1 : ℂ) + (τ : ℂ) * rot)‖ + ‖(τ : ℂ) * rot‖ := norm_add_le _ _
        _ = ‖c - ((-1 : ℂ) + (τ : ℂ) * rot)‖ + τ := by
            rw [norm_mul, hrot_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ.1]
        _ ≤ 9 / 4 * s + τ := by linarith
        _ ≤ 1 / 4 := by linarith
  have hPhi_bound : ∀ c ∈ OMA.S_mo_226422.mandelbrot, ∀ n : ℕ, ‖(polyPhi n).eval c‖ ≤ 9 := by
    intro c hc n
    rw [polyPhi_eval]
    have hq2 : ‖(Q c)^[n] 0‖ ≤ 2 := by
      rw [← P_iterate_two]; exact norm_le_two_of_mem_mandelbrot hc (2 * n)
    have hc2 : ‖c‖ ≤ 2 := by
      simpa [P] using norm_le_two_of_mem_mandelbrot hc 1
    calc ‖((Q c)^[n] 0) ^ 2 + (Q c)^[n] 0 + (c + 1)‖
        ≤ ‖((Q c)^[n] 0) ^ 2 + (Q c)^[n] 0‖ + ‖c + 1‖ := norm_add_le _ _
      _ ≤ ‖((Q c)^[n] 0) ^ 2‖ + ‖(Q c)^[n] 0‖ + (‖c‖ + ‖(1 : ℂ)‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ 2 ^ 2 + 2 + (2 + 1) := by
          rw [norm_pow]; simp only [norm_one]
          nlinarith [norm_nonneg ((Q c)^[n] 0)]
      _ = 9 := by norm_num
  -- Inductive propagation in steps of s/2
  have hprop : ∀ k : ℕ, (k : ℝ) * (s / 2) ≤ 1 / 4 + R / 4 →
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∀ c ∈ closedBall ((-1 : ℂ) + (((k : ℝ) * (s / 2) : ℝ) : ℂ) * rot) s,
          ‖(polyPhi n).eval c‖ ≤ ε := by
    intro k
    induction k with
    | zero =>
      intro _ ε hε
      obtain ⟨N, hN⟩ := polyPhi_tendsto_zero_on_small_ball ε hε
      refine ⟨N, fun n hn c hc => hN n hn c (closedBall_subset_closedBall hs_le16 (by simpa using hc))⟩
    | succ k ih =>
      intro hk
      have hk_prev : (k : ℝ) * (s / 2) ≤ 1 / 4 + R / 4 := by
        push_cast at hk; linarith
      have hstep := hadamard_step hs_pos (by norm_num : (0 : ℝ) ≤ 9)
        (fun n => (polyPhi n).differentiable)
        (fun n c hc => hPhi_bound c (hseg_mand _ ⟨by positivity, hk_prev⟩ hc) n)
        (ih hk_prev)
      intro ε hε
      obtain ⟨N, hN⟩ := hstep ε hε
      refine ⟨N, fun n hn c hc => hN n hn c ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hc ⊢
      have hdist_centers :
          ‖((-1 : ℂ) + ((((k + 1 : ℕ) : ℝ) * (s / 2) : ℝ) : ℂ) * rot) -
            ((-1 : ℂ) + (((k : ℝ) * (s / 2) : ℝ) : ℂ) * rot)‖ = s / 2 := by
        have hEq : ((-1 : ℂ) + ((((k + 1 : ℕ) : ℝ) * (s / 2) : ℝ) : ℂ) * rot) -
            ((-1 : ℂ) + (((k : ℝ) * (s / 2) : ℝ) : ℂ) * rot) = ((s / 2 : ℝ) : ℂ) * rot := by
          push_cast; ring
        rw [hEq, norm_mul, hrot_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc ‖c - ((-1 : ℂ) + (((k : ℝ) * (s / 2) : ℝ) : ℂ) * rot)‖
          ≤ ‖c - ((-1 : ℂ) + ((((k + 1 : ℕ) : ℝ) * (s / 2) : ℝ) : ℂ) * rot)‖ +
            ‖((-1 : ℂ) + ((((k + 1 : ℕ) : ℝ) * (s / 2) : ℝ) : ℂ) * rot) -
              ((-1 : ℂ) + (((k : ℝ) * (s / 2) : ℝ) : ℂ) * rot)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ s + s / 2 := by linarith
        _ = 3 / 2 * s := by ring
  -- Pick k₀ = ⌊(1/4 + R/4) / (s/2)⌋, so τ₀ = k₀ * (s/2) ∈ (1/4 + R/4 - s/2, 1/4 + R/4]
  set k₀ : ℕ := Nat.floor ((1 / 4 + R / 4) / (s / 2)) with hk₀_def
  have hτ₀_le : (k₀ : ℝ) * (s / 2) ≤ 1 / 4 + R / 4 := by
    have hfl := Nat.floor_le (div_nonneg (by linarith) (by linarith) : 0 ≤ (1 / 4 + R / 4) / (s / 2))
    exact (le_div_iff₀ (by linarith : 0 < s / 2)).mp hfl
  have hτ₀_gt : 1 / 4 + R / 8 < (k₀ : ℝ) * (s / 2) := by
    have hfl := Nat.lt_floor_add_one ((1 / 4 + R / 4) / (s / 2))
    have hmul := (div_lt_iff₀ (by linarith : 0 < s / 2)).mp hfl
    have hs8 : s ≤ R / 8 := min_le_left _ _
    rw [← hk₀_def] at hmul
    linarith
  set c_out : ℂ := (-1 : ℂ) + (((k₀ : ℝ) * (s / 2) : ℝ) : ℂ) * rot
  have hconv_out : ∀ c ∈ closedBall c_out s, Tendsto (fun n : ℕ => (polyPhi n).eval c) atTop (𝓝 0) := by
    intro c hc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hprop k₀ hτ₀_le (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    exact (hN n hn c hc).trans_lt (by linarith)
  -- Every c in the uncountable line segment { c_out + (x : ℂ) * rot | x ∈ Ioo 0 s } has ‖c+1‖ > 1/4 and hits a root of polyPhi N!
  have hhit : ∀ x ∈ Ioo (0 : ℝ) s, ∃ N : ℕ, (polyPhi N).eval (c_out + (x : ℂ) * rot) = 0 := by
    intro x hx
    have hc_mem : c_out + (x : ℂ) * rot ∈ closedBall c_out s := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hrot_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact hx.2.le
    have hgt14 : 1 / 4 < ‖(c_out + (x : ℂ) * rot) + 1‖ := by
      have hEq : (c_out + (x : ℂ) * rot) + 1 = ((((k₀ : ℝ) * (s / 2) + x : ℝ) : ℂ)) * rot := by
        simp only [c_out]; push_cast; ring
      rw [hEq, norm_mul, hrot_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hx.1, hτ₀_gt])]
      linarith [hx.1, hτ₀_gt]
    exact exists_polyPhi_eq_zero_of_repelling hgt14 (hconv_out _ hc_mem)
  -- Countability contradiction: Ioo 0 s is uncountable, yet injects into ⋃ N, roots of polyPhi N
  have hcount : (⋃ N : ℕ, {c : ℂ | (polyPhi N).eval c = 0}).Countable :=
    Set.countable_iUnion fun N =>
      ((polyPhi N).roots.toFinset.finite_toSet.subset fun c hc => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (polyPhi_ne_zero N)]
        exact hc).countable
  have hinj : Function.Injective (fun x : ℝ => c_out + (x : ℂ) * rot) := by
    intro x₁ x₂ h
    have hrot_ne : rot ≠ 0 := Complex.exp_ne_zero _
    have h1 : ((x₁ : ℂ) - (x₂ : ℂ)) * rot = 0 := by linear_combination h
    have h2 : (x₁ : ℂ) = (x₂ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hrot_ne)
    exact Complex.ofReal_injective h2
  have himg : ((fun x : ℝ => c_out + (x : ℂ) * rot) '' Ioo (0 : ℝ) s).Countable :=
    hcount.mono fun c hc => by
      rcases hc with ⟨x, hx, rfl⟩
      obtain ⟨N, hN⟩ := hhit x hx
      exact Set.mem_iUnion.mpr ⟨N, hN⟩
  have hcard_eq : Cardinal.mk ((fun x : ℝ => c_out + (x : ℂ) * rot) '' Ioo (0 : ℝ) s) =
      Cardinal.continuum := by
    rw [Cardinal.mk_image_eq hinj, Cardinal.mk_Ioo_real hs_pos]
  have hle : Cardinal.mk ((fun x : ℝ => c_out + (x : ℂ) * rot) '' Ioo (0 : ℝ) s) ≤
      Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr himg
  rw [hcard_eq] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-! ### Module 6: Density on Any Angle Interval & Pure-Rotation Shattering Induction -/

theorem interval_splits_near_circle {a b : ℝ} (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (1 / 4 : ℝ) (1 / 4 + δ),
      (∃ α ∈ Ioo a b, (-1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ∈
        interior OMA.S_mo_226422.mandelbrot) ∧
      (∃ α ∈ Ioo a b, (-1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ∉
        OMA.S_mo_226422.mandelbrot) := by
  -- Pick q ≥ 4 with 6 * π / q < min (b - a) (π / 2)
  set gap : ℝ := min (b - a) (Real.pi / 2)
  have hgap_pos : 0 < gap := lt_min (by linarith) (by positivity)
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (6 * Real.pi / gap)
  set q : ℕ := max q₀ 4
  have hq4 : 4 ≤ q := le_max_right _ _
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hstep_lt : 6 * Real.pi / (q : ℝ) < gap := by
    have hq_gt : 6 * Real.pi / gap < (q : ℝ) :=
      hq₀.trans_le (by exact_mod_cast le_max_left q₀ 4)
    exact (div_lt_iff₀ hq_pos).mpr (by have := (div_lt_iff₀ hgap_pos).mp hq_gt; linarith)
  set m₀ : ℤ := Int.floor (a * (q : ℝ) / (2 * Real.pi)) + 1
  have hm₀_gt : a < 2 * Real.pi * (m₀ : ℝ) / (q : ℝ) := by
    have hfl := Int.lt_floor_add_one (a * (q : ℝ) / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := (div_lt_iff₀ h2pi).mp hfl
    have h2 : a * (q : ℝ) < 2 * Real.pi * (m₀ : ℝ) := by
      simp only [m₀]; push_cast; linarith
    exact (lt_div_iff₀ hq_pos).mpr h2
  have hm₀_le : 2 * Real.pi * ((m₀ + 2 : ℤ) : ℝ) / (q : ℝ) < b := by
    have hfl := Int.floor_le (a * (q : ℝ) / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := (le_div_iff₀ h2pi).mp hfl
    have hle_gap : gap ≤ b - a := min_le_left _ _
    have h2 : 2 * Real.pi * ((m₀ + 2 : ℤ) : ℝ) / (q : ℝ) ≤ a + 6 * Real.pi / (q : ℝ) := by
      have hcast : ((m₀ + 2 : ℤ) : ℝ) = (Int.floor (a * (q : ℝ) / (2 * Real.pi)) : ℝ) + 3 := by
        simp only [m₀]; push_cast; ring
      rw [hcast]
      have : 2 * Real.pi * ((Int.floor (a * (q : ℝ) / (2 * Real.pi)) : ℝ) + 3) ≤
          a * (q : ℝ) + 6 * Real.pi := by linarith
      calc 2 * Real.pi * ((Int.floor (a * (q : ℝ) / (2 * Real.pi)) : ℝ) + 3) / (q : ℝ)
          ≤ (a * (q : ℝ) + 6 * Real.pi) / (q : ℝ) := div_le_div_of_nonneg_right this hq_pos.le
        _ = a + 6 * Real.pi / (q : ℝ) := by field_simp [hq_pos.ne']
    linarith
  -- Among m₀, m₀ + 1, m₀ + 2, at most one is divisible by q (since q ≥ 4); pick two p₁ < p₂ not divisible by q!
  have htwo : ∃ p₁ p₂ : ℤ, m₀ ≤ p₁ ∧ p₁ < p₂ ∧ p₂ ≤ m₀ + 2 ∧
      ¬ ((q : ℤ) ∣ p₁) ∧ ¬ ((q : ℤ) ∣ p₂) := by
    have hnot_both : ∀ x y : ℤ, x < y → y - x < (q : ℤ) → ((q : ℤ) ∣ x) → ¬ ((q : ℤ) ∣ y) := by
      intro x y hlt hdiff hx hy
      have hd : (q : ℤ) ∣ (y - x) := dvd_sub hy hx
      have hle := Int.le_of_dvd (by omega) hd
      omega
    by_cases h0 : (q : ℤ) ∣ m₀
    · exact ⟨m₀ + 1, m₀ + 2, by omega, by omega, by omega,
        hnot_both m₀ (m₀ + 1) (by omega) (by omega) h0,
        hnot_both m₀ (m₀ + 2) (by omega) (by omega) h0⟩
    · by_cases h1 : (q : ℤ) ∣ (m₀ + 1)
      · exact ⟨m₀, m₀ + 2, by omega, by omega, by omega, h0,
          hnot_both (m₀ + 1) (m₀ + 2) (by omega) (by omega) h1⟩
      · exact ⟨m₀, m₀ + 1, by omega, by omega, by omega, h0, h1⟩
  rcases htwo with ⟨p₁, p₂, hp₁_ge, hp₁₂, hp₂_le, hnd₁, hnd₂⟩
  have hexp_ne : ∀ p : ℤ, ¬ ((q : ℤ) ∣ p) →
      Complex.exp (Complex.I * ((2 * Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)) ≠ 1 := by
    intro p hnd heq
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨k, hk⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp [this, Complex.I_ne_zero]
    have hqC : ((q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have h1 : (p : ℂ) / (q : ℂ) = (k : ℂ) := by
      have hmul : ((p : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hL : Complex.I * ((2 * Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ) =
            ((p : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [← hL]; exact hk
      exact mul_right_cancel₀ h2piI hmul
    have h2 : (p : ℂ) = (q : ℂ) * (k : ℂ) := by
      have := congrArg (· * (q : ℂ)) h1
      have hqC' : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp [hqC'] at this
      linear_combination this
    have h3 : p = (q : ℤ) * k := by exact_mod_cast h2
    exact hnd ⟨k, h3⟩
  obtain ⟨δ₁, hδ₁, hray₁⟩ := rational_ray_mem_interior_mandelbrot hq2 (hexp_ne p₁ hnd₁)
  obtain ⟨δ₂, hδ₂, hray₂⟩ := rational_ray_mem_interior_mandelbrot hq2 (hexp_ne p₂ hnd₂)
  set α₁ : ℝ := 2 * Real.pi * (p₁ : ℝ) / (q : ℝ)
  set α₂ : ℝ := 2 * Real.pi * (p₂ : ℝ) / (q : ℝ)
  have hα₁_gt : a < α₁ := by
    have : 2 * Real.pi * (m₀ : ℝ) / (q : ℝ) ≤ α₁ := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq_pos.le
      exact_mod_cast hp₁_ge
    linarith
  have hα₁₂ : α₁ < α₂ := by
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ (by positivity)) hq_pos
    exact_mod_cast hp₁₂
  have hα₂_lt : α₂ < b := by
    have : α₂ ≤ 2 * Real.pi * ((m₀ + 2 : ℤ) : ℝ) / (q : ℝ) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq_pos.le
      exact_mod_cast hp₂_le
    linarith
  have hα_diff : α₂ - α₁ < Real.pi / 2 := by
    have hpdiff : (p₂ : ℝ) - (p₁ : ℝ) ≤ 2 := by exact_mod_cast (by omega : p₂ - p₁ ≤ 2)
    have h1 : α₂ - α₁ ≤ 4 * Real.pi / (q : ℝ) := by
      simp only [α₁, α₂]
      rw [← sub_div, ← mul_sub]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hq_pos.le
    have h2 : gap ≤ Real.pi / 2 := min_le_right _ _
    have h3 : 4 * Real.pi / (q : ℝ) < 6 * Real.pi / (q : ℝ) :=
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hq_pos
    linarith
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ_pos, fun r hr => ?_⟩
  refine ⟨⟨α₁, ⟨hα₁_gt, hα₁₂.trans hα₂_lt⟩,
    hray₁ r ⟨hr.1, by linarith [hr.2, min_le_left δ₁ δ₂]⟩⟩, ?_⟩
  by_contra hall
  push Not at hall
  have hray1_cl : ∀ ρ ∈ Icc (1 / 4 : ℝ) r,
      (-1 : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)) ∈ OMA.S_mo_226422.mandelbrot := by
    intro ρ hρ
    by_cases h14 : ρ = 1 / 4
    · subst h14
      apply closedBall_period2_subset_mandelbrot
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      have hEq : (-1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)) + 1 =
          ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (α₁ : ℂ)) := by ring
      rw [hEq, norm_mul]
      have hnorm : ‖Complex.exp (Complex.I * (α₁ : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I α₁
      rw [hnorm, mul_one]; norm_num
    · exact interior_subset (hray₁ ρ ⟨lt_of_le_of_ne hρ.1 (Ne.symm h14),
        by linarith [hρ.2, hr.2, min_le_left δ₁ δ₂]⟩)
  have hray2_cl : ∀ ρ ∈ Icc (1 / 4 : ℝ) r,
      (-1 : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) ∈ OMA.S_mo_226422.mandelbrot := by
    intro ρ hρ
    by_cases h14 : ρ = 1 / 4
    · subst h14
      apply closedBall_period2_subset_mandelbrot
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      have hEq : (-1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) + 1 =
          ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (α₂ : ℂ)) := by ring
      rw [hEq, norm_mul]
      have hnorm : ‖Complex.exp (Complex.I * (α₂ : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I α₂
      rw [hnorm, mul_one]; norm_num
    · exact interior_subset (hray₂ ρ ⟨lt_of_le_of_ne hρ.1 (Ne.symm h14),
        by linarith [hρ.2, hr.2, min_le_right δ₁ δ₂]⟩)
  have harc_in : ∀ α ∈ Icc α₁ α₂,
      (-1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ∈ OMA.S_mo_226422.mandelbrot :=
    fun α hα => hall α ⟨hα₁_gt.trans_le hα.1, hα.2.trans_lt hα₂_lt⟩
  exact not_arc_subset_mandelbrot hα₁₂ hα_diff hr.1 hray1_cl hray2_cl harc_in

/-- Rotation isometry around `-1` by angle `φ`. -/
noncomputable def rotAroundNegOne (φ : ℝ) : ℂ ≃ᵢ ℂ where
  toFun z := (-1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)) * (z + 1)
  invFun z := (-1 : ℂ) + Complex.exp (-Complex.I * (φ : ℂ)) * (z + 1)
  left_inv z := by
    have h1 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    calc (-1 : ℂ) + Complex.exp (-Complex.I * (φ : ℂ)) *
            ((-1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)) * (z + 1) + 1)
        = (-1 : ℂ) + (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) * (z + 1) := by ring
      _ = z := by rw [h1]; ring
  right_inv z := by
    have h1 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    calc (-1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)) *
            ((-1 : ℂ) + Complex.exp (-Complex.I * (φ : ℂ)) * (z + 1) + 1)
        = (-1 : ℂ) + (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) * (z + 1) := by ring
      _ = z := by rw [h1]; ring
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro z₁ z₂
    simp only [dist_eq_norm]
    have hEq : ((-1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)) * (z₁ + 1)) -
        ((-1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)) * (z₂ + 1)) =
        Complex.exp (Complex.I * (φ : ℂ)) * (z₁ - z₂) := by ring
    have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I φ
    rw [hEq, norm_mul, hnorm, one_mul]

/-- Inductive construction of `n` distinct radii `r : Fin n → ℝ` (> 1/4) with open shattering intervals. -/
theorem exists_shattered_radii (n : ℕ) :
    ∃ (r : Fin n → ℝ) (a b : (Fin n → Bool) → ℝ),
      StrictAnti r ∧ (∀ i, 1 / 4 < r i) ∧
      (∀ σ, a σ < b σ) ∧
      ∀ (σ : Fin n → Bool) (φ : ℝ), φ ∈ Ioo (a σ) (b σ) →
        ∀ i : Fin n,
          (σ i = true → (-1 : ℂ) + (r i : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∈
            interior OMA.S_mo_226422.mandelbrot) ∧
          (σ i = false → (-1 : ℂ) + (r i : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∉
            OMA.S_mo_226422.mandelbrot) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun _ => 0, fun _ => 1, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun _ => by norm_num, fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    rcases ih with ⟨r, a, b, hr_anti, hr_gt, hab, hshat⟩
    have hsplit : ∀ σ : Fin n → Bool, ∃ δ : ℝ, 0 < δ ∧ ∀ rad ∈ Ioo (1 / 4 : ℝ) (1 / 4 + δ),
        (∃ α ∈ Ioo (a σ) (b σ), (-1 : ℂ) + (rad : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ∈
          interior OMA.S_mo_226422.mandelbrot) ∧
        (∃ α ∈ Ioo (a σ) (b σ), (-1 : ℂ) + (rad : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ∉
          OMA.S_mo_226422.mandelbrot) :=
      fun σ => interval_splits_near_circle (hab σ)
    choose δf hδf_pos hδf_prop using hsplit
    -- Pick a single r_new > 1/4 smaller than all r i and smaller than all 1/4 + δf σ
    let Sδ : Finset ℝ := (Finset.univ.image δf) ∪ (Finset.univ.image fun i : Fin n => r i - 1 / 4)
    have hSδ_ne : Sδ.Nonempty := by
      refine ⟨δf (fun _ => false), Finset.mem_union_left _ ?_⟩
      exact Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩
    set d_min : ℝ := Sδ.min' hSδ_ne with hd_min_def
    have hd_pos : 0 < d_min := by
      refine (Finset.lt_min'_iff Sδ hSδ_ne).mpr fun x hx => ?_
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨σ, _, rfl⟩; exact hδf_pos σ
      · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩; linarith [hr_gt i]
    set r_new : ℝ := 1 / 4 + d_min / 2 with hr_new_def
    have hr_new_gt : 1 / 4 < r_new := by linarith
    have hr_new_lt_r : ∀ i : Fin n, r_new < r i := by
      intro i
      have hle : d_min ≤ r i - 1 / 4 := Finset.min'_le Sδ _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      linarith
    have hr_new_lt_δ : ∀ σ : Fin n → Bool, r_new < 1 / 4 + δf σ := by
      intro σ
      have hle : d_min ≤ δf σ := Finset.min'_le Sδ _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩))
      linarith
    -- For each σ : Fin (n+1) → Bool, extract an open subinterval inside Ioo (a (σ ∘ castSucc)) (b (σ ∘ castSucc))
    have hsub : ∀ σ : Fin (n + 1) → Bool, ∃ p : ℝ × ℝ, p.1 < p.2 ∧
        Ioo p.1 p.2 ⊆ Ioo (a (σ ∘ Fin.castSucc)) (b (σ ∘ Fin.castSucc)) ∧
        ∀ φ ∈ Ioo p.1 p.2,
          (σ (Fin.last n) = true → (-1 : ℂ) + (r_new : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∈
            interior OMA.S_mo_226422.mandelbrot) ∧
          (σ (Fin.last n) = false → (-1 : ℂ) + (r_new : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∉
            OMA.S_mo_226422.mandelbrot) := by
      intro σ
      set σ' : Fin n → Bool := σ ∘ Fin.castSucc
      have hcont_arc : Continuous (fun φ : ℝ => (-1 : ℂ) + (r_new : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
        fun_prop
      have hpair := hδf_prop σ' r_new ⟨hr_new_gt, hr_new_lt_δ σ'⟩
      cases hlast : σ (Fin.last n)
      · rcases hpair.2 with ⟨α, hα, hout⟩
        have hopen : IsOpen ((Ioo (a σ') (b σ')) ∩
            (fun φ : ℝ => (-1 : ℂ) + (r_new : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ⁻¹'
              (OMA.S_mo_226422.mandelbrotᶜ)) :=
          isOpen_Ioo.inter (isOpen_compl_mandelbrot.preimage hcont_arc)
        have hmem : α ∈ (Ioo (a σ') (b σ')) ∩
            (fun φ : ℝ => (-1 : ℂ) + (r_new : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ⁻¹'
              (OMA.S_mo_226422.mandelbrotᶜ) := ⟨hα, hout⟩
        rcases Metric.isOpen_iff.mp hopen α hmem with ⟨η, hη, hηsub⟩
        refine ⟨(α - η / 2, α + η / 2), by linarith, ?_, fun φ hφ => ?_⟩
        · intro φ hφ
          have hball : φ ∈ ball α η := by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ.1, hφ.2]
          exact (hηsub hball).1
        · have hball : φ ∈ ball α η := by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ.1, hφ.2]
          exact ⟨fun h => Bool.noConfusion h, fun _ => (hηsub hball).2⟩
      · rcases hpair.1 with ⟨α, hα, hin⟩
        have hopen : IsOpen ((Ioo (a σ') (b σ')) ∩
            (fun φ : ℝ => (-1 : ℂ) + (r_new : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ⁻¹'
              (interior OMA.S_mo_226422.mandelbrot)) :=
          isOpen_Ioo.inter (isOpen_interior.preimage hcont_arc)
        have hmem : α ∈ (Ioo (a σ') (b σ')) ∩
            (fun φ : ℝ => (-1 : ℂ) + (r_new : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ⁻¹'
              (interior OMA.S_mo_226422.mandelbrot) := ⟨hα, hin⟩
        rcases Metric.isOpen_iff.mp hopen α hmem with ⟨η, hη, hηsub⟩
        refine ⟨(α - η / 2, α + η / 2), by linarith, ?_, fun φ hφ => ?_⟩
        · intro φ hφ
          have hball : φ ∈ ball α η := by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ.1, hφ.2]
          exact (hηsub hball).1
        · have hball : φ ∈ ball α η := by
            rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ.1, hφ.2]
          exact ⟨fun _ => (hηsub hball).2, fun h => Bool.noConfusion h⟩
    choose ab hab_lt hab_sub hab_prop using hsub
    refine ⟨Fin.snoc r r_new, fun σ => (ab σ).1, fun σ => (ab σ).2, ?_, ?_, hab_lt, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last j))
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hr_new_lt_r i'
        · intro hij; simp only [Fin.snoc_castSucc]
          exact hr_anti (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]; exact hr_new_gt
      · simp only [Fin.snoc_castSucc]; exact hr_gt i'
    · intro σ φ hφ i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]; exact hab_prop σ φ hφ
      · simp only [Fin.snoc_castSucc]
        exact hshat (σ ∘ Fin.castSucc) φ (hab_sub σ hφ) i'

end OMA.P_mo_226422

theorem OMA.solution : type_of% @OMA.S_mo_226422.main := by
  classical
  intro n
  obtain ⟨r, a, b, hr_anti, _, hab, hshat⟩ := OMA.P_mo_226422.exists_shattered_radii n
  let pt : Fin n → ℂ := fun i => (-1 : ℂ) + (r i : ℂ)
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    have h1 : (r i : ℂ) = (r j : ℂ) := by linear_combination hij
    exact hr_anti.injective (Complex.ofReal_injective h1)
  refine ⟨Finset.univ.image pt, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  · intro T _
    let σ : Fin n → Bool := fun i => decide (pt i ∈ T)
    set φ : ℝ := (a σ + b σ) / 2 with hφ_def
    have hφ : φ ∈ Set.Ioo (a σ) (b σ) := ⟨by linarith [hab σ], by linarith [hab σ]⟩
    refine ⟨OMA.P_mo_226422.rotAroundNegOne φ, fun z hz => ?_⟩
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    have hrot_eq : OMA.P_mo_226422.rotAroundNegOne φ (pt i) =
        (-1 : ℂ) + (r i : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
      simp only [OMA.P_mo_226422.rotAroundNegOne, pt]
      change (-1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)) * ((-1 : ℂ) + (r i : ℂ) + 1) =
        (-1 : ℂ) + (r i : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
      ring
    rw [hrot_eq]
    have hi := hshat σ φ hφ i
    by_cases hmem : pt i ∈ T
    · have hσ : σ i = true := by simp [σ, hmem]
      exact ⟨fun _ => hmem, fun _ => interior_subset (hi.1 hσ)⟩
    · have hσ : σ i = false := by simp [σ, hmem]
      exact ⟨fun hin => absurd hin (hi.2 hσ), fun h => absurd h hmem⟩
