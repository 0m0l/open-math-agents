import OMAStatements.S_mo_287363

-- Problem: Vector martingale concentration
-- Upstream: formal-conjectures statements/mo-287363.lean:0 (declaration OMA.S_mo_287363.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Filter

section Helpers

private lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let h : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sinh t) t := by
    intro t
    exact (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      rw [interior_Ici] at ht
      exact mul_nonneg ht.le (Real.sinh_nonneg_iff.mpr ht.le)
  have h0 : h 0 ≤ h x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [h, zero_mul, Real.cosh_zero, Real.sinh_zero, sub_self] at h0
  exact sub_nonneg.mp h0

private lemma cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [Real.cosh_neg, neg_sq] using h (-x) (neg_nonneg.mpr hx)
  intro t ht
  let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hg : ∀ u : ℝ, HasDerivAt g (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
    intro u
    have hu : HasDerivAt (fun s => -(s ^ 2 / 2)) (-u) u :=
      (((hasDerivAt_pow 2 u).div_const 2).fun_neg).congr_deriv (by ring)
    have he := (Real.hasDerivAt_exp _).comp u hu
    have hc := Real.hasDerivAt_cosh u
    exact (he.fun_mul hc).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun u _ => (hg u).continuousAt.continuousWithinAt
    · exact fun u _ => (hg u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hg u).deriv]
      rw [interior_Ici] at hu
      have hsub : Real.sinh u - u * Real.cosh u ≤ 0 := sub_nonpos.mpr (sinh_le_mul_cosh hu.le)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub
  have hg_le : g t ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hg_le
  calc
    Real.cosh t = Real.exp (t ^ 2 / 2) * g t := by
      simp only [g]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le
    _ = Real.exp (t ^ 2 / 2) := mul_one _

private lemma norm_add_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t : ℝ) :
    ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * inner ℝ x y + t ^ 2 * ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_smul_left, real_inner_comm y x]
  simp only [conj_trivial]
  ring

private lemma pinelis_step_delta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {lam b delta : ℝ} (hlam : 0 < lam) (hb : 0 < b) (hdelta : 0 < delta)
    (hy : ‖y‖ ≤ b) :
    Real.cosh (lam * √(‖x + y‖ ^ 2 + delta ^ 2)) ≤
      Real.cosh (lam * √(‖x‖ ^ 2 + delta ^ 2)) * Real.cosh (lam * b) +
        (Real.sinh (lam * b) / b) *
          (Real.sinh (lam * √(‖x‖ ^ 2 + delta ^ 2)) / √(‖x‖ ^ 2 + delta ^ 2)) * inner ℝ x y := by
  let q : ℝ → ℝ := fun t => ‖x‖ ^ 2 + 2 * t * inner ℝ x y + t ^ 2 * ‖y‖ ^ 2 + delta ^ 2
  have hq_eq : ∀ t : ℝ, q t = ‖x + t • y‖ ^ 2 + delta ^ 2 := fun t => by
    simp only [q]
    rw [norm_add_smul_sq]
  have hq_pos : ∀ t : ℝ, 0 < q t := fun t => by
    rw [hq_eq t]
    positivity
  let r : ℝ → ℝ := fun t => √(q t)
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t => Real.sqrt_pos.mpr (hq_pos t)
  let q' : ℝ → ℝ := fun t => 2 * (inner ℝ x y + t * ‖y‖ ^ 2)
  have hq'_eq : ∀ t : ℝ, q' t = 2 * inner ℝ (x + t • y) y := fun t => by
    simp only [q', inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t => by
    have h1 := (hasDerivAt_const t (‖x‖ ^ 2)).fun_add
      (((hasDerivAt_id' t).const_mul 2).mul_const (inner ℝ x y))
    have h2 := h1.fun_add ((hasDerivAt_pow 2 t).mul_const (‖y‖ ^ 2))
    have h3 := h2.fun_add (hasDerivAt_const t (delta ^ 2))
    exact h3.congr_deriv (by dsimp only [q']; ring)
  let r' : ℝ → ℝ := fun t => inner ℝ (x + t • y) y / r t
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t => by
    have hsqrt := (Real.hasDerivAt_sqrt (hq_pos t).ne').comp t (hq_deriv t)
    exact hsqrt.congr_deriv (by dsimp only [r', r]; rw [hq'_eq]; field_simp)
  let phi : ℝ → ℝ := fun t => Real.cosh (lam * r t)
  let phi' : ℝ → ℝ := fun t => lam * Real.sinh (lam * r t) * r' t
  have hphi_deriv : ∀ t : ℝ, HasDerivAt phi (phi' t) t := fun t => by
    have h1 := (Real.hasDerivAt_cosh (lam * r t)).comp t ((hr_deriv t).const_mul lam)
    exact h1.congr_deriv (by dsimp only [phi']; ring)
  have hr'_deriv : ∀ t : ℝ,
      HasDerivAt r' ((‖y‖ ^ 2 * r t - inner ℝ (x + t • y) y * r' t) / r t ^ 2) t := fun t => by
    have hnum : HasDerivAt (fun s => inner ℝ (x + s • y) y) (‖y‖ ^ 2) t := by
      have hfun : (fun s => inner ℝ (x + s • y) y) = fun s => inner ℝ x y + s * ‖y‖ ^ 2 := by
        ext s
        rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
      rw [hfun]
      exact ((hasDerivAt_const t (inner ℝ x y)).fun_add
        ((hasDerivAt_id' t).mul_const (‖y‖ ^ 2))).congr_deriv (by ring)
    exact hnum.fun_div (hr_deriv t) (hr_pos t).ne'
  let phi'' : ℝ → ℝ := fun t =>
    lam ^ 2 * Real.cosh (lam * r t) * (r' t) ^ 2 +
      lam * Real.sinh (lam * r t) * ((‖y‖ ^ 2 * r t - inner ℝ (x + t • y) y * r' t) / r t ^ 2)
  have hphi'_deriv : ∀ t : ℝ, HasDerivAt phi' (phi'' t) t := fun t => by
    have h1 := ((Real.hasDerivAt_sinh (lam * r t)).comp t ((hr_deriv t).const_mul lam)).const_mul lam
    exact (h1.fun_mul (hr'_deriv t)).congr_deriv (by
      dsimp only [phi'']
      simp only [Function.comp_apply]
      ring)
  have hphi''_le : ∀ t : ℝ, phi'' t ≤ (lam * b) ^ 2 * phi t := fun t => by
    have hcs : (r' t) ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 : inner ℝ (x + t • y) y ^ 2 ≤ ‖x + t • y‖ ^ 2 * ‖y‖ ^ 2 := by
        calc
          inner ℝ (x + t • y) y ^ 2 ≤ (‖x + t • y‖ * ‖y‖) ^ 2 := by
            simpa [pow_two] using sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm (x + t • y) y))
              (le_trans (le_abs_self _) (abs_real_inner_le_norm (x + t • y) y))
          _ = ‖x + t • y‖ ^ 2 * ‖y‖ ^ 2 := by ring
      have h2 : ‖x + t • y‖ ^ 2 ≤ r t ^ 2 := by
        dsimp only [r]
        rw [Real.sq_sqrt (hq_pos t).le, hq_eq t]
        linarith [sq_nonneg delta]
      have hr2_pos : 0 < r t ^ 2 := sq_pos_of_pos (hr_pos t)
      calc
        (r' t) ^ 2 = inner ℝ (x + t • y) y ^ 2 / r t ^ 2 := by simp only [r', div_pow]
        _ ≤ (‖x + t • y‖ ^ 2 * ‖y‖ ^ 2) / r t ^ 2 := div_le_div_of_nonneg_right h1 hr2_pos.le
        _ ≤ (r t ^ 2 * ‖y‖ ^ 2) / r t ^ 2 := by gcongr
        _ = ‖y‖ ^ 2 := mul_div_cancel_left₀ _ hr2_pos.ne'
    have hsecond : (‖y‖ ^ 2 * r t - inner ℝ (x + t • y) y * r' t) / r t ^ 2 =
        (‖y‖ ^ 2 - (r' t) ^ 2) / r t := by
      have hr_ne : r t ≠ 0 := (hr_pos t).ne'
      simp only [r']
      field_simp [hr_ne]
    have hnonneg : 0 ≤ ‖y‖ ^ 2 - (r' t) ^ 2 := sub_nonneg.mpr hcs
    have hsinh : Real.sinh (lam * r t) / (lam * r t) ≤ Real.cosh (lam * r t) := by
      rw [div_le_iff₀ (mul_pos hlam (hr_pos t)), mul_comm (Real.cosh _)]
      exact sinh_le_mul_cosh (mul_pos hlam (hr_pos t)).le
    have hterm : lam * Real.sinh (lam * r t) * ((‖y‖ ^ 2 - (r' t) ^ 2) / r t) ≤
        lam ^ 2 * Real.cosh (lam * r t) * (‖y‖ ^ 2 - (r' t) ^ 2) := by
      have hEq : lam * Real.sinh (lam * r t) * ((‖y‖ ^ 2 - (r' t) ^ 2) / r t) =
          lam ^ 2 * (Real.sinh (lam * r t) / (lam * r t)) * (‖y‖ ^ 2 - (r' t) ^ 2) := by
        have hr_ne : r t ≠ 0 := (hr_pos t).ne'
        field_simp [hlam.ne', hr_ne]
      rw [hEq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsinh (sq_nonneg lam)) hnonneg
    have hphi_nn : 0 ≤ phi t := (Real.cosh_pos _).le
    have hyb : ‖y‖ ^ 2 ≤ b ^ 2 := by nlinarith [norm_nonneg y]
    calc
      phi'' t = lam ^ 2 * Real.cosh (lam * r t) * (r' t) ^ 2 +
          lam * Real.sinh (lam * r t) * ((‖y‖ ^ 2 - (r' t) ^ 2) / r t) := by
        simp only [phi'']
        rw [hsecond]
      _ ≤ lam ^ 2 * Real.cosh (lam * r t) * (r' t) ^ 2 +
          lam ^ 2 * Real.cosh (lam * r t) * (‖y‖ ^ 2 - (r' t) ^ 2) := by linarith
      _ = lam ^ 2 * ‖y‖ ^ 2 * phi t := by simp only [phi]; ring
      _ ≤ (lam * b) ^ 2 * phi t := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyb (sq_nonneg lam)) hphi_nn
  let c : ℝ := lam * b
  have hc : 0 < c := mul_pos hlam hb
  let g : ℝ → ℝ := fun t => phi 0 * Real.cosh (c * t) + (phi' 0 / c) * Real.sinh (c * t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (phi 0 * c * Real.sinh (c * t) + phi' 0 * Real.cosh (c * t)) t := by
    intro t
    have h1 := ((Real.hasDerivAt_cosh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)).const_mul (phi 0)
    have h2 := ((Real.hasDerivAt_sinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)).const_mul (phi' 0 / c)
    exact (h1.fun_add h2).congr_deriv (by field_simp [hc.ne'])
  let g' : ℝ → ℝ := fun t => phi 0 * c * Real.sinh (c * t) + phi' 0 * Real.cosh (c * t)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (c ^ 2 * g t) t := fun t => by
    have h1 := ((Real.hasDerivAt_sinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)).const_mul (phi 0 * c)
    have h2 := ((Real.hasDerivAt_cosh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)).const_mul (phi' 0)
    exact (h1.fun_add h2).congr_deriv (by dsimp only [g]; field_simp [hc.ne'])
  let u : ℝ → ℝ := fun t => g t - phi t
  let u' : ℝ → ℝ := fun t => g' t - phi' t
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t => (hg_deriv t).fun_sub (hphi_deriv t)
  have hu'_deriv : ∀ t : ℝ, HasDerivAt u' (c ^ 2 * g t - phi'' t) t := fun t =>
    (hg'_deriv t).fun_sub (hphi'_deriv t)
  let w1 : ℝ → ℝ := fun t => Real.exp (c * t) * (u' t - c * u t)
  have hw1_deriv : ∀ t : ℝ, HasDerivAt w1 (Real.exp (c * t) * (c ^ 2 * phi t - phi'' t)) t := fun t => by
    have he := (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
    have hdiff := (hu'_deriv t).fun_sub ((hu_deriv t).const_mul c)
    exact (he.fun_mul hdiff).congr_deriv (by dsimp only [u, u']; simp only [Function.comp_apply]; ring)
  have hw1_mono : MonotoneOn w1 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hw1_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hw1_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hw1_deriv t).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hphi''_le t))
  have hw1_0 : w1 0 = 0 := by
    simp [w1, u, u', g, g']
  have hu_ineq : ∀ t : ℝ, 0 ≤ t → 0 ≤ u' t - c * u t := fun t ht => by
    have hle : w1 0 ≤ w1 t := hw1_mono (Set.mem_Ici.mpr le_rfl) ht ht
    rw [hw1_0] at hle
    exact nonneg_of_mul_nonneg_right hle (Real.exp_pos _)
  let w2 : ℝ → ℝ := fun t => Real.exp (-(c * t)) * u t
  have hw2_deriv : ∀ t : ℝ, HasDerivAt w2 (Real.exp (-(c * t)) * (u' t - c * u t)) t := fun t => by
    have he := (Real.hasDerivAt_exp (-(c * t))).comp t (((hasDerivAt_id' t).const_mul c).fun_neg)
    exact (he.fun_mul (hu_deriv t)).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hw2_mono : MonotoneOn w2 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hw2_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hw2_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hw2_deriv t).deriv]
      rw [interior_Ici] at ht
      exact mul_nonneg (Real.exp_pos _).le (hu_ineq t ht.le)
  have hw2_0 : w2 0 = 0 := by
    simp [w2, u, g]
  have hw2_1 : 0 ≤ w2 1 := by
    have hle := hw2_mono (Set.mem_Ici.mpr le_rfl) (zero_le_one' ℝ) (zero_le_one' ℝ)
    rwa [hw2_0] at hle
  have hu_1 : 0 ≤ u 1 := nonneg_of_mul_nonneg_right hw2_1 (Real.exp_pos _)
  have hphi_1 : phi 1 ≤ g 1 := sub_nonneg.mp hu_1
  have hr_0 : r 0 = √(‖x‖ ^ 2 + delta ^ 2) := by
    simp only [r, hq_eq, zero_smul, add_zero]
  have hr_1 : r 1 = √(‖x + y‖ ^ 2 + delta ^ 2) := by
    simp only [r, hq_eq, one_smul]
  have hphi'_0 : phi' 0 = lam * Real.sinh (lam * √(‖x‖ ^ 2 + delta ^ 2)) *
      (inner ℝ x y / √(‖x‖ ^ 2 + delta ^ 2)) := by
    simp only [phi', r', zero_smul, add_zero, hr_0]
  simp only [phi, g, c, hr_1, hr_0, hphi'_0, mul_one] at hphi_1
  convert hphi_1 using 1
  have hsqrt_ne : √(‖x‖ ^ 2 + delta ^ 2) ≠ 0 := by positivity
  field_simp [hlam.ne', hb.ne', hsqrt_ne]

private noncomputable def pinelisVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (x : E) : E :=
  (Real.sinh (lam * ‖x‖) / ‖x‖) • x

private lemma norm_pinelisVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam : ℝ} (hlam : 0 ≤ lam) (x : E) :
    ‖pinelisVec lam x‖ = Real.sinh (lam * ‖x‖) := by
  by_cases hx : x = 0
  · simp [pinelisVec, hx]
  · simp only [pinelisVec, norm_smul, Real.norm_eq_abs]
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : 0 ≤ Real.sinh (lam * ‖x‖) := Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hnx.le)
    rw [abs_of_nonneg (div_nonneg hs hnx.le)]
    field_simp [hnx.ne']

private lemma measurable_pinelisVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (lam : ℝ) :
    Measurable (pinelisVec lam : E → E) := by
  have hs : Measurable (fun x : E => Real.sinh (lam * ‖x‖) / ‖x‖) :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_norm)).measurable.div
      continuous_norm.measurable
  exact hs.smul measurable_id

private lemma pinelis_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {lam b : ℝ} (hlam : 0 < lam) (hb : 0 < b) (hy : ‖y‖ ≤ b) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * b) +
        (Real.sinh (lam * b) / b) * inner ℝ (pinelisVec lam x) y := by
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hdelta_pos : ∀ n : ℕ, 0 < delta n := fun n => by positivity
  have hdelta_lim : Tendsto delta atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq_lim : ∀ z : E, Tendsto (fun n => √(‖z‖ ^ 2 + (delta n) ^ 2)) atTop (nhds ‖z‖) := by
    intro z
    have h1 : Tendsto (fun n => ‖z‖ ^ 2 + (delta n) ^ 2) atTop (nhds (‖z‖ ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add (hdelta_lim.pow 2)
    simpa [Real.sqrt_sq (norm_nonneg z)] using h1.sqrt
  have hlhs : Tendsto (fun n => Real.cosh (lam * √(‖x + y‖ ^ 2 + (delta n) ^ 2))) atTop
      (nhds (Real.cosh (lam * ‖x + y‖))) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      (hsq_lim (x + y))
  have hineq : ∀ n : ℕ,
      Real.cosh (lam * √(‖x + y‖ ^ 2 + (delta n) ^ 2)) ≤
        Real.cosh (lam * √(‖x‖ ^ 2 + (delta n) ^ 2)) * Real.cosh (lam * b) +
          (Real.sinh (lam * b) / b) *
            (Real.sinh (lam * √(‖x‖ ^ 2 + (delta n) ^ 2)) / √(‖x‖ ^ 2 + (delta n) ^ 2)) *
            inner ℝ x y := fun n => pinelis_step_delta x y hlam hb (hdelta_pos n) hy
  by_cases hx : x = 0
  · subst hx
    have h0 : ∀ n : ℕ,
        Real.cosh (lam * √(‖(0 : E)‖ ^ 2 + (delta n) ^ 2)) * Real.cosh (lam * b) +
          (Real.sinh (lam * b) / b) *
            (Real.sinh (lam * √(‖(0 : E)‖ ^ 2 + (delta n) ^ 2)) /
              √(‖(0 : E)‖ ^ 2 + (delta n) ^ 2)) * inner ℝ (0 : E) y =
        Real.cosh (lam * √(‖(0 : E)‖ ^ 2 + (delta n) ^ 2)) * Real.cosh (lam * b) := by
      intro n
      simp
    have hrhs : Tendsto (fun n =>
        Real.cosh (lam * √(‖(0 : E)‖ ^ 2 + (delta n) ^ 2)) * Real.cosh (lam * b) +
          (Real.sinh (lam * b) / b) *
            (Real.sinh (lam * √(‖(0 : E)‖ ^ 2 + (delta n) ^ 2)) /
              √(‖(0 : E)‖ ^ 2 + (delta n) ^ 2)) * inner ℝ (0 : E) y)
        atTop (nhds (Real.cosh (lam * ‖(0 : E)‖) * Real.cosh (lam * b) +
          (Real.sinh (lam * b) / b) * inner ℝ (pinelisVec lam (0 : E)) y)) := by
      refine Tendsto.congr (fun n => (h0 n).symm) ?_
      have hlim : Tendsto (fun n => Real.cosh (lam * √(‖(0 : E)‖ ^ 2 + (delta n) ^ 2)) * Real.cosh (lam * b))
          atTop (nhds (Real.cosh (lam * ‖(0 : E)‖) * Real.cosh (lam * b))) :=
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
          (hsq_lim 0)).mul_const _
      simpa [pinelisVec] using hlim
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq)
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hterm1 : Tendsto (fun n => Real.cosh (lam * √(‖x‖ ^ 2 + (delta n) ^ 2)) * Real.cosh (lam * b))
        atTop (nhds (Real.cosh (lam * ‖x‖) * Real.cosh (lam * b))) :=
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
        (hsq_lim x)).mul_const _
    have hterm2 : Tendsto (fun n =>
        (Real.sinh (lam * b) / b) *
          (Real.sinh (lam * √(‖x‖ ^ 2 + (delta n) ^ 2)) / √(‖x‖ ^ 2 + (delta n) ^ 2)) *
          inner ℝ x y)
        atTop (nhds ((Real.sinh (lam * b) / b) * (Real.sinh (lam * ‖x‖) / ‖x‖) * inner ℝ x y)) := by
      have hs : Tendsto (fun n => Real.sinh (lam * √(‖x‖ ^ 2 + (delta n) ^ 2))) atTop
          (nhds (Real.sinh (lam * ‖x‖))) :=
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
          (hsq_lim x)
      have hdiv := hs.div (hsq_lim x) hnx
      exact (tendsto_const_nhds.mul hdiv).mul_const _
    have hrhs := hterm1.add hterm2
    have hle := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq)
    simpa only [pinelisVec, real_inner_smul_left, mul_assoc] using hle

private noncomputable def coordCLM (d : ℕ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single j (1 : ℝ))

private lemma coordCLM_apply {d : ℕ} (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    coordCLM d j v = v j := by
  change inner ℝ (EuclideanSpace.single j (1 : ℝ)) v = v j
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single j]
  · simp [RCLike.inner_apply]
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma setIntegral_clm_comp {Ω E F : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : Ω → E} (hg : Integrable g μ) (s : Set Ω) :
    ∫ ω in s, L (g ω) ∂μ = L (∫ ω in s, g ω ∂μ) :=
  L.integral_comp_comm hg.integrableOn

private lemma integrable_inner_of_bdd_left
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {m0 : MeasurableSpace Ω} (hm0 : m0 ≤ m)
    {f g : Ω → EuclideanSpace ℝ (Fin d)}
    (hf_meas : StronglyMeasurable[m0] f)
    (hf_bound : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C)
    (hg_int : Integrable g μ) :
    Integrable (fun ω => inner ℝ (f ω) (g ω)) μ := by
  obtain ⟨C, hC⟩ := hf_bound
  have hf_m : StronglyMeasurable[m] f := hf_meas.mono hm0
  have hcoord : ∀ j : Fin d, Integrable (fun ω => coordCLM d j (f ω) * coordCLM d j (g ω)) μ := by
    intro j
    have hg_j : Integrable (fun ω => coordCLM d j (g ω)) μ := (coordCLM d j).integrable_comp hg_int
    have hf_j : AEStronglyMeasurable[m] (fun ω => coordCLM d j (f ω)) μ :=
      ((coordCLM d j).continuous.comp_stronglyMeasurable hf_m).aestronglyMeasurable
    exact hg_j.bdd_mul hf_j (hC.mono fun ω hω => by
      rw [coordCLM_apply]
      exact le_trans (PiLp.norm_apply_le (f ω) j) hω)
  have hsum : (fun ω => inner ℝ (f ω) (g ω)) =
      fun ω => ∑ j : Fin d, coordCLM d j (f ω) * coordCLM d j (g ω) := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coordCLM_apply, RCLike.inner_apply, mul_comm]
  rw [hsum]
  exact integrable_finsetSum _ (fun j _ => hcoord j)

private lemma integral_inner_eq_zero_of_condExp_eq_zero
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {m0 : MeasurableSpace Ω} (hm0 : m0 ≤ m)
    {f g : Ω → EuclideanSpace ℝ (Fin d)}
    (hf_meas : StronglyMeasurable[m0] f)
    (hf_bound : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C)
    (hg_int : Integrable g μ)
    (hg_cond : μ[g | m0] =ᵐ[μ] 0) :
    ∫ ω, inner ℝ (f ω) (g ω) ∂μ = 0 := by
  obtain ⟨C, hC⟩ := hf_bound
  have hf_m : StronglyMeasurable[m] f := hf_meas.mono hm0
  have hcoord_int : ∀ j : Fin d, Integrable (fun ω => coordCLM d j (f ω) * coordCLM d j (g ω)) μ := by
    intro j
    have hg_j : Integrable (fun ω => coordCLM d j (g ω)) μ := (coordCLM d j).integrable_comp hg_int
    have hf_j_meas : AEStronglyMeasurable[m] (fun ω => coordCLM d j (f ω)) μ :=
      ((coordCLM d j).continuous.comp_stronglyMeasurable hf_m).aestronglyMeasurable
    have hf_j_bound : ∀ᵐ ω ∂μ, ‖coordCLM d j (f ω)‖ ≤ C :=
      hC.mono fun ω hω => by
        rw [coordCLM_apply]
        exact le_trans (PiLp.norm_apply_le (f ω) j) hω
    exact hg_j.bdd_mul hf_j_meas hf_j_bound
  have hcoord_zero : ∀ j : Fin d, ∫ ω, coordCLM d j (f ω) * coordCLM d j (g ω) ∂μ = 0 := by
    intro j
    let gj : Ω → ℝ := fun ω => coordCLM d j (g ω)
    let fj : Ω → ℝ := fun ω => coordCLM d j (f ω)
    have hgj_int : Integrable gj μ := (coordCLM d j).integrable_comp hg_int
    have hgj_cond : μ[gj | m0] =ᵐ[μ] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm0 hgj_int ?_ ?_ ?_).symm
      · intro s _ _
        exact integrableOn_zero
      · intro s hs _
        have hcomp : ∫ ω in s, gj ω ∂μ = (coordCLM d j) (∫ ω in s, g ω ∂μ) :=
          setIntegral_clm_comp (m := m) (coordCLM d j) hg_int s
        have hce : ∫ ω in s, g ω ∂μ = ∫ ω in s, μ[g | m0] ω ∂μ :=
          (setIntegral_condExp hm0 hg_int hs).symm
        have hzero : ∫ ω in s, μ[g | m0] ω ∂μ = 0 := by
          rw [setIntegral_congr_ae (hm0 s hs) (hg_cond.mono fun ω hω _ => hω)]
          simp
        rw [hcomp, hce, hzero, map_zero]
        simp
      · exact stronglyMeasurable_zero.aestronglyMeasurable
    have hfj_meas : StronglyMeasurable[m0] fj :=
      (coordCLM d j).continuous.comp_stronglyMeasurable hf_meas
    have hprod_cond : μ[fun ω => fj ω * gj ω | m0] =ᵐ[μ] fun ω => fj ω * μ[gj | m0] ω :=
      condExp_mul_of_stronglyMeasurable_left hfj_meas (hcoord_int j) hgj_int
    have hprod_zero : μ[fun ω => fj ω * gj ω | m0] =ᵐ[μ] 0 := by
      refine hprod_cond.trans ?_
      exact hgj_cond.mono fun ω hω => by simp [hω]
    calc
      ∫ ω, fj ω * gj ω ∂μ = ∫ ω, μ[fun ω => fj ω * gj ω | m0] ω ∂μ :=
        (integral_condExp hm0).symm
      _ = ∫ ω, (0 : ℝ) ∂μ := integral_congr_ae hprod_zero
      _ = 0 := by simp
  have hsum : (fun ω => inner ℝ (f ω) (g ω)) =
      fun ω => ∑ j : Fin d, coordCLM d j (f ω) * coordCLM d j (g ω) := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coordCLM_apply, RCLike.inner_apply, mul_comm]
  rw [hsum, integral_finsetSum _ (fun j _ => hcoord_int j)]
  simp [hcoord_zero]

private lemma martingale_cosh_bound
    {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d N : ℕ) (ℱ : Filtration ℕ m)
    (ε : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → ℝ)
    (hε : ∀ i < N, StronglyMeasurable[ℱ (i + 1)] (ε i) ∧ Integrable (ε i) μ ∧
      μ[ε i | ℱ i] =ᵐ[μ] 0 ∧ ∀ᵐ ω ∂μ, ‖ε i ω‖ ≤ B i)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ n ≤ N,
      StronglyMeasurable[ℱ n] (fun ω => ∑ i ∈ Finset.range n, ε i ω) ∧
        (∀ᵐ ω ∂μ, ‖∑ i ∈ Finset.range n, ε i ω‖ ≤ ∑ i ∈ Finset.range n, B i) ∧
        ∫ ω, Real.cosh (lam * ‖∑ i ∈ Finset.range n, ε i ω‖) ∂μ ≤
          Real.exp (lam ^ 2 * (∑ i ∈ Finset.range n, B i ^ 2) / 2) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact stronglyMeasurable_const
    · refine Eventually.of_forall fun ω => by simp
    · simp only [Finset.range_zero, Finset.sum_empty, norm_zero, mul_zero, Real.cosh_zero,
        zero_div, Real.exp_zero, integral_const, smul_eq_mul, mul_one, measureReal_def,
        measure_univ, ENNReal.toReal_one, le_refl]
  | succ n ih =>
    intro hn_le
    have hn : n < N := hn_le
    obtain ⟨hS_meas, hS_bound, hS_int_le⟩ := ih (Nat.le_of_lt hn)
    obtain ⟨heps_meas, heps_int, heps_cond, heps_bound⟩ := hε n hn
    have hBn_nn : 0 ≤ B n := by
      obtain ⟨ω₀, hω₀⟩ := heps_bound.exists
      exact le_trans (norm_nonneg _) hω₀
    have hS_succ_eq : (fun ω => ∑ i ∈ Finset.range (n + 1), ε i ω) =
        fun ω => (∑ i ∈ Finset.range n, ε i ω) + ε n ω := by
      funext ω
      exact Finset.sum_range_succ _ n
    have hS_succ_meas : StronglyMeasurable[ℱ (n + 1)] (fun ω => ∑ i ∈ Finset.range (n + 1), ε i ω) := by
      rw [hS_succ_eq]
      exact (hS_meas.mono (ℱ.mono (Nat.le_succ n))).add heps_meas
    have hS_succ_bound : ∀ᵐ ω ∂μ, ‖∑ i ∈ Finset.range (n + 1), ε i ω‖ ≤ ∑ i ∈ Finset.range (n + 1), B i := by
      refine (hS_bound.and heps_bound).mono fun ω ⟨h1, h2⟩ => ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
    refine ⟨hS_succ_meas, hS_succ_bound, ?_⟩
    have hcosh_int : ∀ k ≤ N, StronglyMeasurable[ℱ k] (fun ω => ∑ i ∈ Finset.range k, ε i ω) →
        (∀ᵐ ω ∂μ, ‖∑ i ∈ Finset.range k, ε i ω‖ ≤ ∑ i ∈ Finset.range k, B i) →
        Integrable (fun ω => Real.cosh (lam * ‖∑ i ∈ Finset.range k, ε i ω‖)) μ := by
      intro k hk hkm hkb
      have hm_meas : StronglyMeasurable[m] (fun ω => Real.cosh (lam * ‖∑ i ∈ Finset.range k, ε i ω‖)) :=
        (Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
          (hkm.mono (ℱ.le k))
      refine Integrable.of_bound hm_meas.aestronglyMeasurable
        (Real.cosh (lam * ∑ i ∈ Finset.range k, B i)) ?_
      refine hkb.mono fun ω hω => ?_
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg hlam.le (norm_nonneg _)),
          abs_of_nonneg (mul_nonneg hlam.le (le_trans (norm_nonneg _) hω))]
        exact mul_le_mul_of_nonneg_left hω hlam.le)
    have hSn_int := hcosh_int n (Nat.le_of_lt hn) hS_meas hS_bound
    have hSn1_int := hcosh_int (n + 1) hn_le hS_succ_meas hS_succ_bound
    rcases eq_or_lt_of_le hBn_nn with hBn0 | hBn_pos
    · have heps0 : ∀ᵐ ω ∂μ, ε n ω = 0 := by
        refine heps_bound.mono fun ω hω => ?_
        rw [← hBn0] at hω
        exact norm_le_zero_iff.mp hω
      have hcongr : (fun ω => Real.cosh (lam * ‖∑ i ∈ Finset.range (n + 1), ε i ω‖)) =ᵐ[μ]
          fun ω => Real.cosh (lam * ‖∑ i ∈ Finset.range n, ε i ω‖) := by
        refine heps0.mono fun ω hω => ?_
        dsimp only
        rw [Finset.sum_range_succ, hω, add_zero]
      rw [integral_congr_ae hcongr]
      simpa [Finset.sum_range_succ, ← hBn0] using hS_int_le
    · let S_n : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∑ i ∈ Finset.range n, ε i ω
      let f : Ω → EuclideanSpace ℝ (Fin d) := fun ω => pinelisVec lam (S_n ω)
      have hf_meas : StronglyMeasurable[ℱ n] f :=
        ((measurable_pinelisVec lam).comp hS_meas.measurable).stronglyMeasurable
      have hC_nn : 0 ≤ ∑ i ∈ Finset.range n, B i := by
        obtain ⟨ω₀, hω₀⟩ := hS_bound.exists
        exact le_trans (norm_nonneg _) hω₀
      have hf_bound : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ Real.sinh (lam * ∑ i ∈ Finset.range n, B i) := by
        refine hS_bound.mono fun ω hω => ?_
        rw [norm_pinelisVec hlam.le]
        exact Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hω hlam.le)
      have hinner_int : Integrable (fun ω => inner ℝ (f ω) (ε n ω)) μ :=
        integrable_inner_of_bdd_left (ℱ.le n) hf_meas ⟨_, hf_bound⟩ heps_int
      have hinner_zero : ∫ ω, inner ℝ (f ω) (ε n ω) ∂μ = 0 :=
        integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le n) hf_meas ⟨_, hf_bound⟩ heps_int heps_cond
      have hstep_ae : ∀ᵐ ω ∂μ,
          Real.cosh (lam * ‖∑ i ∈ Finset.range (n + 1), ε i ω‖) ≤
            Real.cosh (lam * ‖S_n ω‖) * Real.cosh (lam * B n) +
              (Real.sinh (lam * B n) / B n) * inner ℝ (f ω) (ε n ω) := by
        refine heps_bound.mono fun ω hω => ?_
        rw [Finset.sum_range_succ]
        exact pinelis_step (S_n ω) (ε n ω) hlam hBn_pos hω
      have hrhs_int : Integrable (fun ω =>
          Real.cosh (lam * ‖S_n ω‖) * Real.cosh (lam * B n) +
            (Real.sinh (lam * B n) / B n) * inner ℝ (f ω) (ε n ω)) μ :=
        (hSn_int.mul_const _).add (hinner_int.const_mul _)
      have hint_le : ∫ ω, Real.cosh (lam * ‖∑ i ∈ Finset.range (n + 1), ε i ω‖) ∂μ ≤
          (∫ ω, Real.cosh (lam * ‖S_n ω‖) ∂μ) * Real.cosh (lam * B n) +
            (Real.sinh (lam * B n) / B n) * ∫ ω, inner ℝ (f ω) (ε n ω) ∂μ := by
        calc
          ∫ ω, Real.cosh (lam * ‖∑ i ∈ Finset.range (n + 1), ε i ω‖) ∂μ
              ≤ ∫ ω, (Real.cosh (lam * ‖S_n ω‖) * Real.cosh (lam * B n) +
                  (Real.sinh (lam * B n) / B n) * inner ℝ (f ω) (ε n ω)) ∂μ :=
                integral_mono_ae hSn1_int hrhs_int hstep_ae
          _ = (∫ ω, Real.cosh (lam * ‖S_n ω‖) * Real.cosh (lam * B n) ∂μ) +
                ∫ ω, (Real.sinh (lam * B n) / B n) * inner ℝ (f ω) (ε n ω) ∂μ :=
              integral_add (hSn_int.mul_const _) (hinner_int.const_mul _)
          _ = (∫ ω, Real.cosh (lam * ‖S_n ω‖) ∂μ) * Real.cosh (lam * B n) +
                (Real.sinh (lam * B n) / B n) * ∫ ω, inner ℝ (f ω) (ε n ω) ∂μ := by
              rw [integral_mul_const, integral_const_mul]
      rw [hinner_zero, mul_zero, add_zero] at hint_le
      calc
        ∫ ω, Real.cosh (lam * ‖∑ i ∈ Finset.range (n + 1), ε i ω‖) ∂μ
            ≤ (∫ ω, Real.cosh (lam * ‖S_n ω‖) ∂μ) * Real.cosh (lam * B n) := hint_le
        _ ≤ Real.exp (lam ^ 2 * (∑ i ∈ Finset.range n, B i ^ 2) / 2) *
              Real.exp ((lam * B n) ^ 2 / 2) :=
            mul_le_mul hS_int_le (cosh_le_exp_sq_div_two _) (Real.cosh_pos _).le (Real.exp_pos _).le
        _ = Real.exp (lam ^ 2 * (∑ i ∈ Finset.range (n + 1), B i ^ 2) / 2) := by
            rw [← Real.exp_add, Finset.sum_range_succ]
            congr 1
            ring

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_287363.main := by
  refine ⟨2, by norm_num, ?_⟩
  intro Ω m μ _ d N ℱ ε B hε r hr
  let S : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∑ i ∈ Finset.range N, ε i ω
  let V : ℝ := ∑ i ∈ Finset.range N, B i ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg (B i)
  rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
  · have hBi0 : ∀ i ∈ Finset.range N, B i = 0 := by
      have hsq0 : ∀ i ∈ Finset.range N, B i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (B i)).mp hV0.symm
      intro i hi
      exact sq_eq_zero_iff.mp (hsq0 i hi)
    have hS0 : ∀ᵐ ω ∂μ, S ω = 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range N, ε i ω = 0 := by
        simp only [← Finset.mem_coe]
        rw [ae_ball_iff (Finset.finite_toSet (Finset.range N)).countable]
        intro i hi
        have hi' : i < N := Finset.mem_range.mp hi
        refine (hε i hi').2.2.2.mono fun ω hω => ?_
        rw [hBi0 i hi] at hω
        exact norm_le_zero_iff.mp hω
      refine hall.mono fun ω hω => ?_
      exact Finset.sum_eq_zero hω
    have hnull : μ {ω | r ≤ ‖S ω‖} = 0 := by
      have hsub : {ω | r ≤ ‖S ω‖} ⊆ {ω | S ω ≠ 0} := by
        intro ω hω h0
        simp only [Set.mem_ofPred_eq, h0, norm_zero] at hω
        linarith
      exact measure_mono_null hsub (ae_iff.mp hS0)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · let lam : ℝ := r / (2 * V)
    have hlam : 0 < lam := div_pos hr (mul_pos (by norm_num) hV_pos)
    obtain ⟨hS_meas, hS_bound, hcosh_le⟩ :=
      martingale_cosh_bound μ d N ℱ ε B hε hlam N le_rfl
    have hcosh_int : Integrable (fun ω => Real.cosh (lam * ‖S ω‖)) μ := by
      have hm_meas : StronglyMeasurable[m] (fun ω => Real.cosh (lam * ‖S ω‖)) :=
        (Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
          (hS_meas.mono (ℱ.le N))
      refine Integrable.of_bound hm_meas.aestronglyMeasurable
        (Real.cosh (lam * ∑ i ∈ Finset.range N, B i)) ?_
      refine hS_bound.mono fun ω hω => ?_
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg hlam.le (norm_nonneg _)),
          abs_of_nonneg (mul_nonneg hlam.le (le_trans (norm_nonneg _) hω))]
        exact mul_le_mul_of_nonneg_left hω hlam.le)
    let A : Set Ω := {ω | r ≤ ‖S ω‖}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const ((hS_meas.mono (ℱ.le N)).measurable.norm)
    have hset_le : ∫ ω in A, (Real.exp (lam * r) / 2) ∂μ ≤
        ∫ ω in A, Real.cosh (lam * ‖S ω‖) ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hcosh_int.integrableOn hA_meas ?_
      intro ω hω
      have hexp : Real.exp (lam * r) ≤ Real.exp (lam * ‖S ω‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam.le)
      have hcosh : Real.exp (lam * ‖S ω‖) / 2 ≤ Real.cosh (lam * ‖S ω‖) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-(lam * ‖S ω‖))]
      linarith
    have hset_full : ∫ ω in A, Real.cosh (lam * ‖S ω‖) ∂μ ≤
        ∫ ω, Real.cosh (lam * ‖S ω‖) ∂μ :=
      setIntegral_le_integral hcosh_int (Eventually.of_forall fun ω => (Real.cosh_pos _).le)
    have hmarkov : μ.real A * (Real.exp (lam * r) / 2) ≤ Real.exp (lam ^ 2 * V / 2) := by
      calc
        μ.real A * (Real.exp (lam * r) / 2) = ∫ ω in A, (Real.exp (lam * r) / 2) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ ω in A, Real.cosh (lam * ‖S ω‖) ∂μ := hset_le
        _ ≤ ∫ ω, Real.cosh (lam * ‖S ω‖) ∂μ := hset_full
        _ ≤ Real.exp (lam ^ 2 * V / 2) := hcosh_le
    have hmul : μ.real A ≤ 2 * Real.exp (-lam * r) * Real.exp (lam ^ 2 * V / 2) := by
      have hpos : 0 < Real.exp (lam * r) / 2 := by positivity
      have h1 : μ.real A ≤ Real.exp (lam ^ 2 * V / 2) / (Real.exp (lam * r) / 2) :=
        (le_div_iff₀ hpos).mpr hmarkov
      refine le_trans h1 (le_of_eq ?_)
      rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      ring
    have hexp_eq : 2 * Real.exp (-lam * r) * Real.exp (lam ^ 2 * V / 2) ≤
        2 * Real.exp (-(r ^ 2) / (4 * V)) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hV_ne : V ≠ 0 := hV_pos.ne'
      have hcalc : -lam * r + lam ^ 2 * V / 2 = -(3 * r ^ 2) / (8 * V) := by
        simp only [lam]
        field_simp [hV_ne]
        ring
      rw [hcalc]
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans hmul hexp_eq
