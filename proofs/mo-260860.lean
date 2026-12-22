import OMAStatements.S_mo_260860

/-!
A smooth compactly supported potential `u` on `ℝ` admits only finitely many bound-state
parameters `κ > 0`.
-/

namespace MO260860

open OMA.S_mo_260860

section Proof

structure PotentialData (u : ℝ → ℝ) where
  A : ℝ
  hA_gt_one : 1 < A
  M : ℝ
  hM_ge_one : 1 ≤ M
  hu_zero : ∀ x : ℝ, A ≤ |x| → u x = 0
  hu_bound : ∀ x : ℝ, |u x| ≤ M
  hu_cont : Continuous u

private lemma exists_potentialData {u : ℝ → ℝ}
    (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u) (hu_supp : HasCompactSupport u) :
    Nonempty (PotentialData u) := by
  have hu_cont : Continuous u := hu_smooth.continuous
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hu_supp.isCompact.isBounded
  let A : ℝ := max R 1 + 1
  have hA_gt_one : 1 < A := by
    have h1 : (1 : ℝ) ≤ max R 1 := le_max_right R 1
    dsimp only [A]
    linarith
  have hu_zero : ∀ x : ℝ, A ≤ |x| → u x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have hRA : R < A := by
      have : R ≤ max R 1 := le_max_left R 1
      dsimp only [A]
      linarith
    linarith
  have hne : (Set.Icc (-A) A).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hu_cont.abs.continuousOn
  let M : ℝ := max |u x₀| 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hu_bound : ∀ x : ℝ, |u x| ≤ M := by
    intro x
    by_cases hx : |x| ≤ A
    · have hmem : x ∈ Set.Icc (-A) A := abs_le.mp hx
      exact (hx₀_max hmem).trans (le_max_left _ _)
    · have hge : A ≤ |x| := le_of_not_ge hx
      rw [hu_zero x hge, abs_zero]
      linarith
  exact ⟨⟨A, hA_gt_one, M, hM_ge_one, hu_zero, hu_bound, hu_cont⟩⟩

structure BoundState {u : ℝ → ℝ} (D : PotentialData u) (κ : ℝ) where
  φ : ℝ → ℝ
  hκ_pos : 0 < κ
  hφ_c2 : ContDiff ℝ 2 φ
  hφ_ode : ∀ x : ℝ, deriv (deriv φ) x = (u x + κ ^ 2) * φ x
  hφ_right : deriv φ D.A = -κ * φ D.A
  hφ_left : deriv φ (-D.A) = κ * φ (-D.A)
  hφ_l2 : ∫ x in (-D.A)..D.A, φ x ^ 2 = 1

private lemma boundState_of_admissible {u : ℝ → ℝ} (D : PotentialData u) {κ : ℝ}
    (hadm : Admissible u κ) : Nonempty (BoundState D κ) := by
  obtain ⟨hκ, ψ, hψ_c2, hψ_ode, ⟨Rr, hright⟩, ⟨Rl, α, hleft⟩⟩ := hadm
  have hψ_diff : Differentiable ℝ ψ := hψ_c2.differentiable (by norm_num)
  have hψ'_c1 : ContDiff ℝ 1 (deriv ψ) := by
    have h2 : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) ψ := by
      rw [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 from by norm_num]
      exact hψ_c2
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hψ'_diff : Differentiable ℝ (deriv ψ) := hψ'_c1.differentiable (by norm_num)
  have hψ'_cont : Continuous (deriv ψ) := hψ'_c1.continuous
  have hψ_cont : Continuous ψ := hψ_c2.continuous
  have hode' : ∀ x : ℝ, deriv (deriv ψ) x = (u x + κ ^ 2) * ψ x := by
    intro x
    linarith [hψ_ode x]
  have hright_tail : ∀ x : ℝ, D.A ≤ x → deriv ψ x = -κ * ψ x := by
    intro x hx
    let y : ℝ := max (Rr + 1) (x + 1)
    have hxy : x ≤ y := by
      have : x + 1 ≤ y := le_max_right _ _
      linarith
    have hyRr : Rr < y := by
      have : Rr + 1 ≤ y := le_max_left _ _
      linarith
    have hev : ψ =ᶠ[nhds y] (fun t => Real.exp (-κ * t)) := by
      filter_upwards [eventually_gt_nhds hyRr] with t ht
      exact hright t ht.le
    have hψy : ψ y = Real.exp (-κ * y) := hright y hyRr.le
    have hderiv_y : deriv ψ y = -κ * Real.exp (-κ * y) := by
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ => Real.exp (-κ * t)) (Real.exp (-κ * y) * (-κ)) y := by
        simpa using (hasDerivAt_id y |>.const_mul (-κ)).exp
      simpa [mul_comm] using hd.deriv
    let g₁ : ℝ → ℝ := fun t => Real.exp (-κ * t) * (deriv ψ t + κ * ψ t)
    have hg₁_deriv : ∀ t ∈ Set.uIcc x y, HasDerivAt g₁ 0 t := by
      intro t ht
      have htx : x ≤ t := by
        rw [Set.uIcc_of_le hxy] at ht
        exact ht.1
      have htA : D.A ≤ |t| := (hx.trans htx).trans (le_abs_self t)
      have hut : u t = 0 := D.hu_zero t htA
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-κ * s)) (Real.exp (-κ * t) * (-κ)) t := by
        simpa using (hasDerivAt_id t |>.const_mul (-κ)).exp
      have h2 : HasDerivAt (fun s : ℝ => deriv ψ s + κ * ψ s)
          (deriv (deriv ψ) t + κ * deriv ψ t) t :=
        (hψ'_diff t).hasDerivAt.add ((hψ_diff t).hasDerivAt.const_mul κ)
      have hprod := h1.mul h2
      have hzero : (Real.exp (-κ * t) * (-κ)) * (deriv ψ t + κ * ψ t) +
          Real.exp (-κ * t) * (deriv (deriv ψ) t + κ * deriv ψ t) = 0 := by
        rw [hode' t, hut]
        ring
      rwa [hzero] at hprod
    have hg₁_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume x y :=
      continuous_const.intervalIntegrable x y
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg₁_deriv hg₁_int
    rw [intervalIntegral.integral_zero] at hftc
    have hg₁_eq : g₁ x = g₁ y := by linarith
    have hg₁_y0 : g₁ y = 0 := by
      dsimp only [g₁]
      rw [hderiv_y, hψy]
      ring
    rw [hg₁_y0] at hg₁_eq
    have hexp_ne : Real.exp (-κ * x) ≠ 0 := (Real.exp_pos _).ne'
    have hsum0 : deriv ψ x + κ * ψ x = 0 := (mul_eq_zero.mp hg₁_eq).resolve_left hexp_ne
    linarith
  have hψA_eq : ψ D.A = Real.exp (-κ * D.A) := by
    let y : ℝ := max (Rr + 1) (D.A + 1)
    have hAy : D.A ≤ y := by
      have : D.A + 1 ≤ y := le_max_right _ _
      linarith
    have hyRr : Rr < y := by
      have : Rr + 1 ≤ y := le_max_left _ _
      linarith
    have hψy : ψ y = Real.exp (-κ * y) := hright y hyRr.le
    let g₂ : ℝ → ℝ := fun t => Real.exp (κ * t) * ψ t
    have hg₂_deriv : ∀ t ∈ Set.uIcc D.A y, HasDerivAt g₂ 0 t := by
      intro t ht
      have htA : D.A ≤ t := by
        rw [Set.uIcc_of_le hAy] at ht
        exact ht.1
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (κ * s)) (Real.exp (κ * t) * κ) t := by
        simpa using (hasDerivAt_id t |>.const_mul κ).exp
      have h2 : HasDerivAt ψ (deriv ψ t) t := (hψ_diff t).hasDerivAt
      have hprod := h1.mul h2
      have hzero : (Real.exp (κ * t) * κ) * ψ t + Real.exp (κ * t) * deriv ψ t = 0 := by
        rw [hright_tail t htA]
        ring
      rwa [hzero] at hprod
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg₂_deriv
      (continuous_const.intervalIntegrable D.A y)
    rw [intervalIntegral.integral_zero] at hftc
    have hg₂_eq : g₂ D.A = g₂ y := by linarith
    have hg₂_y1 : g₂ y = 1 := by
      dsimp only [g₂]
      rw [hψy, ← Real.exp_add]
      simp
    rw [hg₂_y1] at hg₂_eq
    dsimp only [g₂] at hg₂_eq
    have hexp_ne : Real.exp (κ * D.A) ≠ 0 := (Real.exp_pos _).ne'
    calc ψ D.A = (Real.exp (κ * D.A))⁻¹ * (Real.exp (κ * D.A) * ψ D.A) := by
          field_simp [hexp_ne]
      _ = (Real.exp (κ * D.A))⁻¹ * 1 := by rw [hg₂_eq]
      _ = Real.exp (-κ * D.A) := by rw [mul_one, ← Real.exp_neg, neg_mul]
  have hleft_tail : deriv ψ (-D.A) = κ * ψ (-D.A) := by
    let y : ℝ := min (Rl - 1) (-D.A - 1)
    have hyA : y ≤ -D.A := by
      have : y ≤ -D.A - 1 := min_le_right _ _
      linarith
    have hyRl : y < Rl := by
      have : y ≤ Rl - 1 := min_le_left _ _
      linarith
    have hev : ψ =ᶠ[nhds y] (fun t => α * Real.exp (κ * t)) := by
      filter_upwards [eventually_lt_nhds hyRl] with t ht
      exact hleft t ht.le
    have hψy : ψ y = α * Real.exp (κ * y) := hleft y hyRl.le
    have hderiv_y : deriv ψ y = α * κ * Real.exp (κ * y) := by
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ => α * Real.exp (κ * t))
          (α * (Real.exp (κ * y) * κ)) y := by
        simpa using ((hasDerivAt_id y |>.const_mul κ).exp).const_mul α
      rw [hd.deriv]
      ring
    let h₁ : ℝ → ℝ := fun t => Real.exp (κ * t) * (deriv ψ t - κ * ψ t)
    have hh₁_deriv : ∀ t ∈ Set.uIcc y (-D.A), HasDerivAt h₁ 0 t := by
      intro t ht
      have htA : t ≤ -D.A := by
        rw [Set.uIcc_of_le hyA] at ht
        exact ht.2
      have htabs : D.A ≤ |t| := by
        have : -t ≥ D.A := by linarith
        exact this.trans (neg_le_abs t)
      have hut : u t = 0 := D.hu_zero t htabs
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (κ * s)) (Real.exp (κ * t) * κ) t := by
        simpa using (hasDerivAt_id t |>.const_mul κ).exp
      have h2 : HasDerivAt (fun s : ℝ => deriv ψ s - κ * ψ s)
          (deriv (deriv ψ) t - κ * deriv ψ t) t :=
        (hψ'_diff t).hasDerivAt.sub ((hψ_diff t).hasDerivAt.const_mul κ)
      have hprod := h1.mul h2
      have hzero : (Real.exp (κ * t) * κ) * (deriv ψ t - κ * ψ t) +
          Real.exp (κ * t) * (deriv (deriv ψ) t - κ * deriv ψ t) = 0 := by
        rw [hode' t, hut]
        ring
      rwa [hzero] at hprod
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh₁_deriv
      (continuous_const.intervalIntegrable y (-D.A))
    rw [intervalIntegral.integral_zero] at hftc
    have hh₁_eq : h₁ (-D.A) = h₁ y := by linarith
    have hh₁_y0 : h₁ y = 0 := by
      dsimp only [h₁]
      rw [hderiv_y, hψy]
      ring
    rw [hh₁_y0] at hh₁_eq
    have hexp_ne : Real.exp (κ * (-D.A)) ≠ 0 := (Real.exp_pos _).ne'
    have hsub0 : deriv ψ (-D.A) - κ * ψ (-D.A) = 0 :=
      (mul_eq_zero.mp hh₁_eq).resolve_left hexp_ne
    linarith
  have hψA_pos : 0 < ψ D.A := by
    rw [hψA_eq]
    exact Real.exp_pos _
  have hnorm_pos : 0 < ∫ x in (-D.A)..D.A, ψ x ^ 2 := by
    have hc : Continuous (fun x : ℝ => ψ x ^ 2) := hψ_cont.pow 2
    have hmem : Set.Ioo (ψ D.A ^ 2 / 2) (2 * ψ D.A ^ 2) ∈ nhds (ψ D.A ^ 2) :=
      Ioo_mem_nhds (by linarith [sq_pos_of_pos hψA_pos]) (by linarith [sq_pos_of_pos hψA_pos])
    have hnhds := (hc.continuousAt (x := D.A)).preimage_mem_nhds hmem
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
    let r : ℝ := min (δ / 2) D.A
    have hr_pos : 0 < r := lt_min (half_pos hδpos) (lt_trans zero_lt_one D.hA_gt_one)
    have hrA : r ≤ D.A := min_le_right _ _
    have hsplit : ∫ x in (-D.A)..D.A, ψ x ^ 2 =
        (∫ x in (-D.A)..(D.A - r), ψ x ^ 2) + (∫ x in (D.A - r)..D.A, ψ x ^ 2) := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-D.A) (D.A - r)) (hc.intervalIntegrable (D.A - r) D.A)
    have hfirst_nn : 0 ≤ ∫ x in (-D.A)..(D.A - r), ψ x ^ 2 := by
      refine intervalIntegral.integral_nonneg (by linarith [D.hA_gt_one]) fun x _ => sq_nonneg _
    have hsecond_pos : r * (ψ D.A ^ 2 / 2) ≤ ∫ x in (D.A - r)..D.A, ψ x ^ 2 := by
      have hconst : ∫ _x in (D.A - r)..D.A, (ψ D.A ^ 2 / 2) = r * (ψ D.A ^ 2 / 2) := by
        rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) fun x hx => ?_
      have hdist : dist x D.A < δ := by
        rw [Real.dist_eq, abs_lt]
        have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδpos)
        constructor <;> linarith [hx.1, hx.2]
      exact (hδ hdist).1.le
    have hprod_pos : 0 < r * (ψ D.A ^ 2 / 2) := mul_pos hr_pos (by positivity)
    linarith
  let s : ℝ := Real.sqrt (∫ x in (-D.A)..D.A, ψ x ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let φ : ℝ → ℝ := fun x => s⁻¹ * ψ x
  have hφ_c2 : ContDiff ℝ 2 φ := hψ_c2.const_smul s⁻¹
  have hderiv_φ : ∀ x : ℝ, deriv φ x = s⁻¹ * deriv ψ x := fun x => by
    change deriv (fun t => s⁻¹ * ψ t) x = s⁻¹ * deriv ψ x
    exact deriv_const_mul s⁻¹ hψ_diff.differentiableAt
  have hderiv2_φ : ∀ x : ℝ, deriv (deriv φ) x = s⁻¹ * deriv (deriv ψ) x := fun x => by
    have heq : deriv φ = fun t => s⁻¹ * deriv ψ t := funext hderiv_φ
    rw [heq]
    exact deriv_const_mul s⁻¹ hψ'_diff.differentiableAt
  have hφ_ode : ∀ x : ℝ, deriv (deriv φ) x = (u x + κ ^ 2) * φ x := by
    intro x
    rw [hderiv2_φ x, hode' x]
    dsimp only [φ]
    ring
  have hφ_right : deriv φ D.A = -κ * φ D.A := by
    rw [hderiv_φ, hright_tail D.A le_rfl]
    dsimp only [φ]
    ring
  have hφ_left : deriv φ (-D.A) = κ * φ (-D.A) := by
    rw [hderiv_φ, hleft_tail]
    dsimp only [φ]
    ring
  have hφ_l2 : ∫ x in (-D.A)..D.A, φ x ^ 2 = 1 := by
    have hsq : (fun x => φ x ^ 2) = fun x => (s⁻¹) ^ 2 * ψ x ^ 2 := by
      ext x; dsimp only [φ]; ring
    rw [hsq, intervalIntegral.integral_const_mul]
    have hs2 : s ^ 2 = ∫ x in (-D.A)..D.A, ψ x ^ 2 := Real.sq_sqrt hnorm_pos.le
    rw [← hs2]
    field_simp [hs_ne]
  exact ⟨⟨φ, hκ, hφ_c2, hφ_ode, hφ_right, hφ_left, hφ_l2⟩⟩

lemma BoundState.diff {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ) :
    Differentiable ℝ B.φ := B.hφ_c2.differentiable (by norm_num)

lemma BoundState.deriv_c1 {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ) :
    ContDiff ℝ 1 (deriv B.φ) := by
  have h2 : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) B.φ := by
    rw [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 from by norm_num]
    exact B.hφ_c2
  exact (contDiff_succ_iff_deriv.mp h2).2.2

lemma BoundState.deriv_diff {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ) :
    Differentiable ℝ (deriv B.φ) := B.deriv_c1.differentiable (by norm_num)

lemma BoundState.cont {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ) :
    Continuous B.φ := B.hφ_c2.continuous

lemma BoundState.deriv_cont {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ) :
    Continuous (deriv B.φ) := B.deriv_c1.continuous

lemma BoundState.kappa_sq_le {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ) :
    κ ^ 2 ≤ D.M := by
  have hderiv_energy : ∀ x ∈ Set.uIcc (-D.A) D.A,
      HasDerivAt (fun t => B.φ t * deriv B.φ t)
        (deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2) x := by
    intro x _
    have hprod := (B.diff x).hasDerivAt.mul (B.deriv_diff x).hasDerivAt
    have heq : deriv B.φ x * deriv B.φ x + B.φ x * deriv (deriv B.φ) x =
        deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2 := by
      rw [B.hφ_ode x]; ring
    rwa [heq] at hprod
  have hint_c : Continuous (fun x => deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2) :=
    (B.deriv_cont.pow 2).add (((D.hu_cont.add continuous_const).mul (B.cont.pow 2)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_energy
    (hint_c.intervalIntegrable (-D.A) D.A)
  have hrhs_le : B.φ D.A * deriv B.φ D.A - B.φ (-D.A) * deriv B.φ (-D.A) ≤ 0 := by
    rw [B.hφ_right, B.hφ_left]
    nlinarith [sq_nonneg (B.φ D.A), sq_nonneg (B.φ (-D.A)), B.hκ_pos]
  have hint_le : ∫ x in (-D.A)..D.A, (deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2) ≤ 0 := by
    linarith
  have hlower : ∫ x in (-D.A)..D.A, (κ ^ 2 - D.M) * B.φ x ^ 2 ≤
      ∫ x in (-D.A)..D.A, (deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [D.hA_gt_one])
      ((continuous_const.mul (B.cont.pow 2)).intervalIntegrable _ _)
      (hint_c.intervalIntegrable _ _) fun x _ => ?_
    have hu_low : -D.M ≤ u x := (abs_le.mp (D.hu_bound x)).1
    have hphi_nn : 0 ≤ B.φ x ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (deriv B.φ x)]
  rw [intervalIntegral.integral_const_mul, B.hφ_l2, mul_one] at hlower
  linarith

lemma BoundState.h1_le {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ) :
    ∫ x in (-D.A)..D.A, deriv B.φ x ^ 2 ≤ D.M := by
  have hderiv_energy : ∀ x ∈ Set.uIcc (-D.A) D.A,
      HasDerivAt (fun t => B.φ t * deriv B.φ t)
        (deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2) x := by
    intro x _
    have hprod := (B.diff x).hasDerivAt.mul (B.deriv_diff x).hasDerivAt
    have heq : deriv B.φ x * deriv B.φ x + B.φ x * deriv (deriv B.φ) x =
        deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2 := by
      rw [B.hφ_ode x]; ring
    rwa [heq] at hprod
  have hint_c : Continuous (fun x => deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2) :=
    (B.deriv_cont.pow 2).add (((D.hu_cont.add continuous_const).mul (B.cont.pow 2)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_energy
    (hint_c.intervalIntegrable (-D.A) D.A)
  have hrhs_le : B.φ D.A * deriv B.φ D.A - B.φ (-D.A) * deriv B.φ (-D.A) ≤ 0 := by
    rw [B.hφ_right, B.hφ_left]
    nlinarith [sq_nonneg (B.φ D.A), sq_nonneg (B.φ (-D.A)), B.hκ_pos]
  have hint_le : ∫ x in (-D.A)..D.A, (deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2) ≤ 0 := by
    linarith
  have hlower : ∫ x in (-D.A)..D.A, (deriv B.φ x ^ 2 - D.M * B.φ x ^ 2) ≤
      ∫ x in (-D.A)..D.A, (deriv B.φ x ^ 2 + (u x + κ ^ 2) * B.φ x ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [D.hA_gt_one])
      (((B.deriv_cont.pow 2).sub (continuous_const.mul (B.cont.pow 2))).intervalIntegrable _ _)
      (hint_c.intervalIntegrable _ _) fun x _ => ?_
    have hu_low : -D.M ≤ u x := (abs_le.mp (D.hu_bound x)).1
    have hphi_nn : 0 ≤ B.φ x ^ 2 := sq_nonneg _
    have hkn : 0 ≤ κ ^ 2 := sq_nonneg κ
    nlinarith
  rw [intervalIntegral.integral_sub (f := fun x => deriv B.φ x ^ 2) (g := fun x => D.M * B.φ x ^ 2)
    ((B.deriv_cont.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul (B.cont.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, B.hφ_l2, mul_one] at hlower
  linarith

noncomputable def endpointC0 {u : ℝ → ℝ} (D : PotentialData u) : ℝ :=
  1 / (2 * D.A * Real.exp ((1 + 2 * D.M) * (2 * D.A)) * (1 + D.M))

lemma endpointC0_pos {u : ℝ → ℝ} (D : PotentialData u) : 0 < endpointC0 D := by
  unfold endpointC0
  have hA : 0 < D.A := lt_trans zero_lt_one D.hA_gt_one
  have hM : 0 < 1 + D.M := by linarith [D.hM_ge_one]
  positivity

lemma BoundState.endpoint_lower {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ) :
    endpointC0 D ≤ B.φ D.A ^ 2 := by
  let K : ℝ := 1 + 2 * D.M
  let H : ℝ → ℝ := fun x => Real.exp (K * x) * (B.φ x ^ 2 + deriv B.φ x ^ 2)
  let H' : ℝ → ℝ := fun x => Real.exp (K * x) *
    (K * (B.φ x ^ 2 + deriv B.φ x ^ 2) + 2 * B.φ x * deriv B.φ x * (1 + u x + κ ^ 2))
  have hH_deriv : ∀ x : ℝ, HasDerivAt H (H' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (K * t)) (Real.exp (K * x) * K) x := by
      simpa using (hasDerivAt_id x |>.const_mul K).exp
    have h2a : HasDerivAt (fun t => B.φ t ^ 2) (2 * B.φ x * deriv B.φ x) x := by
      have hmul := (B.diff x).hasDerivAt.mul (B.diff x).hasDerivAt
      have heq : (B.φ * B.φ) = fun t => B.φ t ^ 2 := by ext t; simp [pow_two]
      rw [heq] at hmul
      exact hmul.congr_deriv (by ring)
    have h2b : HasDerivAt (fun t => deriv B.φ t ^ 2)
        (2 * deriv B.φ x * deriv (deriv B.φ) x) x := by
      have hmul := (B.deriv_diff x).hasDerivAt.mul (B.deriv_diff x).hasDerivAt
      have heq : (deriv B.φ * deriv B.φ) = fun t => deriv B.φ t ^ 2 := by
        ext t; simp [pow_two]
      rw [heq] at hmul
      exact hmul.congr_deriv (by ring)
    have hprod := h1.mul (h2a.add h2b)
    exact hprod.congr_deriv (by
      dsimp only [H']
      simp only [Pi.add_apply, B.hφ_ode x]
      ring)
  have hH'_nn : ∀ x : ℝ, 0 ≤ H' x := by
    intro x
    dsimp only [H']
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hC_abs : |1 + u x + κ ^ 2| ≤ K := by
      have h1 := D.hu_bound x
      have h2 := B.kappa_sq_le
      have h3 : 0 ≤ κ ^ 2 := sq_nonneg κ
      rw [abs_le] at h1 ⊢
      dsimp only [K]
      constructor <;> linarith
    have hab : |2 * B.φ x * deriv B.φ x * (1 + u x + κ ^ 2)| ≤
        K * (B.φ x ^ 2 + deriv B.φ x ^ 2) := by
      calc |2 * B.φ x * deriv B.φ x * (1 + u x + κ ^ 2)|
          = (2 * |B.φ x| * |deriv B.φ x|) * |1 + u x + κ ^ 2| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
        _ ≤ (B.φ x ^ 2 + deriv B.φ x ^ 2) * K := by
              have hsq : 2 * |B.φ x| * |deriv B.φ x| ≤ B.φ x ^ 2 + deriv B.φ x ^ 2 := by
                have := sq_nonneg (|B.φ x| - |deriv B.φ x|)
                rw [sub_sq, sq_abs, sq_abs] at this
                linarith
              exact mul_le_mul hsq hC_abs (abs_nonneg _) (by positivity)
        _ = K * (B.φ x ^ 2 + deriv B.φ x ^ 2) := by ring
    linarith [(abs_le.mp hab).1]
  have hH'_cont : Continuous H' := by
    dsimp only [H']
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    exact (continuous_const.mul ((B.cont.pow 2).add (B.deriv_cont.pow 2))).add
      (((continuous_const.mul B.cont).mul B.deriv_cont).mul
        ((continuous_const.add D.hu_cont).add continuous_const))
  have hH_mono : ∀ x ∈ Set.Icc (-D.A) D.A, H x ≤ H D.A := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hH_deriv t) (hH'_cont.intervalIntegrable x D.A)
    have hint_nn : 0 ≤ ∫ t in x..D.A, H' t :=
      intervalIntegral.integral_nonneg hx.2 fun t _ => hH'_nn t
    linarith
  have hHA_bound : H D.A ≤ Real.exp (K * D.A) * (1 + D.M) * B.φ D.A ^ 2 := by
    dsimp only [H]
    rw [B.hφ_right]
    have hsq : deriv B.φ D.A ^ 2 = (-κ * B.φ D.A) ^ 2 := by rw [B.hφ_right]
    have hsum : B.φ D.A ^ 2 + (-κ * B.φ D.A) ^ 2 = (1 + κ ^ 2) * B.φ D.A ^ 2 := by ring
    rw [hsum]
    have hle : (1 + κ ^ 2) * B.φ D.A ^ 2 ≤ (1 + D.M) * B.φ D.A ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [B.kappa_sq_le]) (sq_nonneg _)
    calc Real.exp (K * D.A) * ((1 + κ ^ 2) * B.φ D.A ^ 2)
        ≤ Real.exp (K * D.A) * ((1 + D.M) * B.φ D.A ^ 2) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (K * D.A) * (1 + D.M) * B.φ D.A ^ 2 := by ring
  have hphi_point : ∀ x ∈ Set.Icc (-D.A) D.A,
      B.φ x ^ 2 ≤ Real.exp (K * (2 * D.A)) * (1 + D.M) * B.φ D.A ^ 2 := by
    intro x hx
    have hKnn : 0 ≤ K := by dsimp only [K]; linarith [D.hM_ge_one]
    have hexp_le : Real.exp (K * (-D.A)) ≤ Real.exp (K * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 hKnn)
    have h1 : Real.exp (K * (-D.A)) * B.φ x ^ 2 ≤ H x := by
      calc Real.exp (K * (-D.A)) * B.φ x ^ 2
          ≤ Real.exp (K * x) * B.φ x ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        _ ≤ Real.exp (K * x) * (B.φ x ^ 2 + deriv B.φ x ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Real.exp_pos _).le
    have h2 : Real.exp (K * (-D.A)) * B.φ x ^ 2 ≤
        Real.exp (K * D.A) * (1 + D.M) * B.φ D.A ^ 2 :=
      (h1.trans (hH_mono x hx)).trans hHA_bound
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (K * D.A)).le
    have hexp1 : Real.exp (K * D.A) * (Real.exp (K * (-D.A)) * B.φ x ^ 2) = B.φ x ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : K * D.A + K * (-D.A) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hexp2 : Real.exp (K * D.A) * (Real.exp (K * D.A) * (1 + D.M) * B.φ D.A ^ 2) =
        Real.exp (K * (2 * D.A)) * (1 + D.M) * B.φ D.A ^ 2 := by
      have hsum : Real.exp (K * D.A) * Real.exp (K * D.A) = Real.exp (K * (2 * D.A)) := by
        rw [← Real.exp_add]
        ring_nf
      calc Real.exp (K * D.A) * (Real.exp (K * D.A) * (1 + D.M) * B.φ D.A ^ 2)
          = (Real.exp (K * D.A) * Real.exp (K * D.A)) * (1 + D.M) * B.φ D.A ^ 2 := by ring
        _ = Real.exp (K * (2 * D.A)) * (1 + D.M) * B.φ D.A ^ 2 := by rw [hsum]
    rwa [hexp1, hexp2] at hmul
  have hint_upper : 1 ≤ (2 * D.A) * (Real.exp (K * (2 * D.A)) * (1 + D.M) * B.φ D.A ^ 2) := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun x => B.φ x ^ 2)
      (by linarith [D.hA_gt_one])
      ((B.cont.pow 2).intervalIntegrable (-D.A) D.A)
      (continuous_const.intervalIntegrable (-D.A) D.A) hphi_point
    rw [B.hφ_l2, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul] at hmono
    exact hmono
  unfold endpointC0
  have hden_pos : 0 < 2 * D.A * Real.exp (K * (2 * D.A)) * (1 + D.M) := by
    have hA : 0 < D.A := lt_trans zero_lt_one D.hA_gt_one
    have hM : 0 < 1 + D.M := by linarith [D.hM_ge_one]
    positivity
  rw [div_le_iff₀ hden_pos]
  linarith

lemma BoundState.holder_bound {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ)
    {t a b : ℝ} (ht : 0 < t) (ha : a ∈ Set.Icc (-D.A) D.A) (hb : b ∈ Set.Icc (-D.A) D.A)
    (hab : a ≤ b) :
    |B.φ b - B.φ a| ≤ D.M / (2 * t) + (t / 2) * (b - a) := by
  have hftc : B.φ b - B.φ a = ∫ s in a..b, deriv B.φ s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (B.diff x).hasDerivAt)
      (B.deriv_cont.intervalIntegrable a b)).symm
  have hsub_h1 : ∫ s in a..b, deriv B.φ s ^ 2 ≤ D.M := by
    have hsplit : ∫ s in (-D.A)..D.A, deriv B.φ s ^ 2 =
        (∫ s in (-D.A)..a, deriv B.φ s ^ 2) +
        ((∫ s in a..b, deriv B.φ s ^ 2) + (∫ s in b..D.A, deriv B.φ s ^ 2)) := by
      have hc := (B.deriv_cont.pow 2)
      rw [intervalIntegral.integral_add_adjacent_intervals
        (f := fun s => deriv B.φ s ^ 2) (hc.intervalIntegrable a b) (hc.intervalIntegrable b D.A)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (f := fun s => deriv B.φ s ^ 2) (hc.intervalIntegrable (-D.A) a)
        (hc.intervalIntegrable a D.A)).symm
    have hnn1 : 0 ≤ ∫ s in (-D.A)..a, deriv B.φ s ^ 2 :=
      intervalIntegral.integral_nonneg ha.1 fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ s in b..D.A, deriv B.φ s ^ 2 :=
      intervalIntegral.integral_nonneg hb.2 fun _ _ => sq_nonneg _
    linarith [B.h1_le]
  have hpoint : ∀ s : ℝ, |deriv B.φ s| ≤ deriv B.φ s ^ 2 / (2 * t) + t / 2 := by
    intro s
    have hsq := sq_nonneg (|deriv B.φ s| - t)
    rw [sub_sq, sq_abs] at hsq
    have hle : 2 * t * |deriv B.φ s| ≤ deriv B.φ s ^ 2 + t ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 * t)
    have hL : 2 * t * |deriv B.φ s| / (2 * t) = |deriv B.φ s| := by field_simp [ht.ne']
    have hR : (deriv B.φ s ^ 2 + t ^ 2) / (2 * t) = deriv B.φ s ^ 2 / (2 * t) + t / 2 := by
      field_simp [ht.ne']
    linarith
  have habs_int : |∫ s in a..b, deriv B.φ s| ≤ ∫ s in a..b, |deriv B.φ s| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have hint_mono : ∫ s in a..b, |deriv B.φ s| ≤
      ∫ s in a..b, (deriv B.φ s ^ 2 / (2 * t) + t / 2) :=
    intervalIntegral.integral_mono_on hab (B.deriv_cont.abs.intervalIntegrable a b)
      ((((B.deriv_cont.pow 2).div_const (2 * t)).add continuous_const).intervalIntegrable a b)
      (fun s _ => hpoint s)
  have hint_eval : ∫ s in a..b, (deriv B.φ s ^ 2 / (2 * t) + t / 2) =
      (∫ s in a..b, deriv B.φ s ^ 2) / (2 * t) + (t / 2) * (b - a) := by
    rw [intervalIntegral.integral_add (f := fun s => deriv B.φ s ^ 2 / (2 * t))
      (g := fun _ => t / 2)
      (((B.deriv_cont.pow 2).div_const _).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_div (f := fun s => deriv B.φ s ^ 2) (r := 2 * t),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hdiv_M : (∫ s in a..b, deriv B.φ s ^ 2) / (2 * t) ≤ D.M / (2 * t) :=
    div_le_div_of_nonneg_right hsub_h1 (by positivity)
  rw [hftc]
  linarith

lemma BoundState.equicont {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ)
    {η : ℝ} (hη : 0 < η) {x y : ℝ} (hx : x ∈ Set.Icc (-D.A) D.A)
    (hy : y ∈ Set.Icc (-D.A) D.A) (hxy : |x - y| ≤ η ^ 2 / D.M) :
    |B.φ x - B.φ y| ≤ η := by
  have hMpos : 0 < D.M := lt_of_lt_of_le zero_lt_one D.hM_ge_one
  let t : ℝ := D.M / η
  have ht : 0 < t := div_pos hMpos hη
  have hbound : D.M / (2 * t) + (t / 2) * |x - y| ≤ η := by
    have h1 : D.M / (2 * t) = η / 2 := by
      dsimp only [t]
      field_simp [hMpos.ne', hη.ne']
    have h2 : (t / 2) * |x - y| ≤ (t / 2) * (η ^ 2 / D.M) :=
      mul_le_mul_of_nonneg_left hxy (by positivity)
    have h3 : (t / 2) * (η ^ 2 / D.M) = η / 2 := by
      dsimp only [t]
      field_simp [hMpos.ne', hη.ne']
    linarith
  rcases le_total x y with hle | hle
  · have hb := B.holder_bound ht hx hy hle
    have hdist : y - x = |x - y| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [abs_sub_comm] at hb
    rw [hdist] at hb
    exact hb.trans hbound
  · have hb := B.holder_bound ht hy hx hle
    have hdist : x - y = |x - y| := (abs_of_nonneg (sub_nonneg.mpr hle)).symm
    rw [hdist] at hb
    exact hb.trans hbound

noncomputable def supB {u : ℝ → ℝ} (D : PotentialData u) : ℝ :=
  1 + D.M / 2 + D.A

lemma supB_ge_one {u : ℝ → ℝ} (D : PotentialData u) : 1 ≤ supB D := by
  unfold supB
  linarith [D.hA_gt_one, D.hM_ge_one]

lemma BoundState.abs_le_supB {u : ℝ → ℝ} {D : PotentialData u} {κ : ℝ} (B : BoundState D κ)
    {x : ℝ} (hx : x ∈ Set.Icc (-D.A) D.A) : |B.φ x| ≤ supB D := by
  have hne : (Set.Icc (-D.A) D.A).Nonempty := ⟨0, by linarith [D.hA_gt_one], by linarith [D.hA_gt_one]⟩
  obtain ⟨x₀, hx₀mem, hx₀min⟩ := isCompact_Icc.exists_isMinOn hne (B.cont.pow 2).continuousOn
  have hx₀_sq : B.φ x₀ ^ 2 ≤ 1 := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun _ => B.φ x₀ ^ 2) (g := fun y => B.φ y ^ 2)
      (by linarith [D.hA_gt_one])
      (continuous_const.intervalIntegrable (-D.A) D.A)
      ((B.cont.pow 2).intervalIntegrable (-D.A) D.A) (fun y hy => hx₀min hy)
    rw [B.hφ_l2, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul] at hmono
    nlinarith [D.hA_gt_one]
  have hx₀_abs : |B.φ x₀| ≤ 1 := by
    rw [← sq_abs] at hx₀_sq
    nlinarith [abs_nonneg (B.φ x₀)]
  have hdiff_abs : |B.φ x - B.φ x₀| ≤ D.M / 2 + D.A := by
    rcases le_total x x₀ with hle | hle
    · have hb := B.holder_bound zero_lt_one hx hx₀mem hle
      have hdist : x₀ - x ≤ 2 * D.A := by linarith [hx.1, hx₀mem.2]
      rw [abs_sub_comm] at hb
      nlinarith
    · have hb := B.holder_bound zero_lt_one hx₀mem hx hle
      have hdist : x - x₀ ≤ 2 * D.A := by linarith [hx.2, hx₀mem.1]
      nlinarith
  have htri : |B.φ x| ≤ |B.φ x₀| + |B.φ x - B.φ x₀| := by
    have := abs_add_le (B.φ x₀) (B.φ x - B.φ x₀)
    simpa [add_sub_cancel] using this
  unfold supB
  linarith

lemma green_identity {u : ℝ → ℝ} {D : PotentialData u} {κ₁ κ₂ : ℝ}
    (B₁ : BoundState D κ₁) (B₂ : BoundState D κ₂) (hne : κ₁ ≠ κ₂) :
    (κ₁ + κ₂) * (∫ x in (-D.A)..D.A, B₁.φ x * B₂.φ x) +
      B₁.φ D.A * B₂.φ D.A + B₁.φ (-D.A) * B₂.φ (-D.A) = 0 := by
  let W : ℝ → ℝ := fun x => deriv B₁.φ x * B₂.φ x - B₁.φ x * deriv B₂.φ x
  have hW_deriv : ∀ x ∈ Set.uIcc (-D.A) D.A,
      HasDerivAt W ((κ₁ ^ 2 - κ₂ ^ 2) * (B₁.φ x * B₂.φ x)) x := by
    intro x _
    have h1 := (B₁.deriv_diff x).hasDerivAt.mul (B₂.diff x).hasDerivAt
    have h2 := (B₁.diff x).hasDerivAt.mul (B₂.deriv_diff x).hasDerivAt
    have hsub := h1.sub h2
    have heq : (deriv (deriv B₁.φ) x * B₂.φ x + deriv B₁.φ x * deriv B₂.φ x) -
        (deriv B₁.φ x * deriv B₂.φ x + B₁.φ x * deriv (deriv B₂.φ) x) =
        (κ₁ ^ 2 - κ₂ ^ 2) * (B₁.φ x * B₂.φ x) := by
      rw [B₁.hφ_ode x, B₂.hφ_ode x]
      ring
    rwa [heq] at hsub
  have hint_c : Continuous (fun x => (κ₁ ^ 2 - κ₂ ^ 2) * (B₁.φ x * B₂.φ x)) :=
    continuous_const.mul (B₁.cont.mul B₂.cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
    (hint_c.intervalIntegrable (-D.A) D.A)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hW_sub : W D.A - W (-D.A) =
      -(κ₁ - κ₂) * (B₁.φ D.A * B₂.φ D.A + B₁.φ (-D.A) * B₂.φ (-D.A)) := by
    dsimp only [W]
    rw [B₁.hφ_right, B₂.hφ_right, B₁.hφ_left, B₂.hφ_left]
    ring
  rw [hW_sub] at hftc
  have hfac : (κ₁ - κ₂) * ((κ₁ + κ₂) * (∫ x in (-D.A)..D.A, B₁.φ x * B₂.φ x) +
      B₁.φ D.A * B₂.φ D.A + B₁.φ (-D.A) * B₂.φ (-D.A)) = 0 := by
    linarith
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

noncomputable def sepEps {u : ℝ → ℝ} (D : PotentialData u) : ℝ :=
  min (1 / (4 * D.A * supB D)) (endpointC0 D / (4 * supB D))

lemma sepEps_pos {u : ℝ → ℝ} (D : PotentialData u) : 0 < sepEps D := by
  unfold sepEps
  have hA : 0 < D.A := lt_trans zero_lt_one D.hA_gt_one
  have hB : 0 < supB D := lt_of_lt_of_le zero_lt_one (supB_ge_one D)
  have hc0 : 0 < endpointC0 D := endpointC0_pos D
  exact lt_min (by positivity) (by positivity)

lemma separation_lemma {u : ℝ → ℝ} {D : PotentialData u} {κ₁ κ₂ : ℝ}
    (B₁ : BoundState D κ₁) (B₂ : BoundState D κ₂) (hne : κ₁ ≠ κ₂) :
    ∃ x ∈ Set.Icc (-D.A) D.A, sepEps D ≤ |B₁.φ x - B₂.φ x| := by
  by_contra hlt
  simp only [not_exists, not_and, not_le] at hlt
  have hA : 0 < D.A := lt_trans zero_lt_one D.hA_gt_one
  have hB : 0 < supB D := lt_of_lt_of_le zero_lt_one (supB_ge_one D)
  have hc0 : 0 < endpointC0 D := endpointC0_pos D
  have heps1 : sepEps D ≤ 1 / (4 * D.A * supB D) := min_le_left _ _
  have heps2 : sepEps D ≤ endpointC0 D / (4 * supB D) := min_le_right _ _
  have hint_diff : |∫ x in (-D.A)..D.A, B₁.φ x * (B₂.φ x - B₁.φ x)| ≤
      (2 * D.A) * (supB D * sepEps D) := by
    have habs := intervalIntegral.abs_integral_le_integral_abs
      (μ := MeasureTheory.volume)
      (f := fun x => B₁.φ x * (B₂.φ x - B₁.φ x)) (by linarith : -D.A ≤ D.A)
    have hmono : ∫ x in (-D.A)..D.A, |B₁.φ x * (B₂.φ x - B₁.φ x)| ≤
        ∫ _x in (-D.A)..D.A, (supB D * sepEps D) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((B₁.cont.mul (B₂.cont.sub B₁.cont)).abs.intervalIntegrable (-D.A) D.A)
        (continuous_const.intervalIntegrable (-D.A) D.A) fun x hx => ?_
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (B₁.abs_le_supB hx) (hlt x hx).le (abs_nonneg _) hB.le
    rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul] at hmono
    exact habs.trans hmono
  have hint_pos : 1 / 2 ≤ ∫ x in (-D.A)..D.A, B₁.φ x * B₂.φ x := by
    have hsplit : ∫ x in (-D.A)..D.A, B₁.φ x * B₂.φ x =
        1 + ∫ x in (-D.A)..D.A, B₁.φ x * (B₂.φ x - B₁.φ x) := by
      have hrew : (fun x => B₁.φ x * B₂.φ x) =
          fun x => B₁.φ x ^ 2 + B₁.φ x * (B₂.φ x - B₁.φ x) := by
        ext x; ring
      rw [hrew, intervalIntegral.integral_add (f := fun x => B₁.φ x ^ 2)
        (g := fun x => B₁.φ x * (B₂.φ x - B₁.φ x))
        ((B₁.cont.pow 2).intervalIntegrable (-D.A) D.A)
        ((B₁.cont.mul (B₂.cont.sub B₁.cont)).intervalIntegrable (-D.A) D.A), B₁.hφ_l2]
    have hbound : 2 * D.A * (supB D * sepEps D) ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left heps1 (by positivity : (0 : ℝ) ≤ 2 * D.A * supB D)
      have hL : 2 * D.A * supB D * (1 / (4 * D.A * supB D)) = 1 / 2 := by
        field_simp [hA.ne', hB.ne']
        norm_num
      linarith
    have hlow := (abs_le.mp hint_diff).1
    linarith
  have hbd_A : endpointC0 D - supB D * sepEps D ≤ B₁.φ D.A * B₂.φ D.A := by
    have hAmem : D.A ∈ Set.Icc (-D.A) D.A := ⟨by linarith, le_rfl⟩
    have h1 : |B₁.φ D.A * (B₂.φ D.A - B₁.φ D.A)| ≤ supB D * sepEps D := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (B₁.abs_le_supB hAmem) (hlt D.A hAmem).le (abs_nonneg _) hB.le
    have hdiff := (abs_le.mp h1).1
    have hmul_eq : B₁.φ D.A * B₂.φ D.A = B₁.φ D.A ^ 2 + B₁.φ D.A * (B₂.φ D.A - B₁.φ D.A) := by
      ring
    linarith [B₁.endpoint_lower]
  have hbd_negA : -(supB D * sepEps D) ≤ B₁.φ (-D.A) * B₂.φ (-D.A) := by
    have hmAmem : -D.A ∈ Set.Icc (-D.A) D.A := ⟨le_rfl, by linarith⟩
    have h1 : |B₁.φ (-D.A) * (B₂.φ (-D.A) - B₁.φ (-D.A))| ≤ supB D * sepEps D := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (B₁.abs_le_supB hmAmem) (hlt (-D.A) hmAmem).le (abs_nonneg _) hB.le
    have hdiff := (abs_le.mp h1).1
    have hmul_eq : B₁.φ (-D.A) * B₂.φ (-D.A) =
        B₁.φ (-D.A) ^ 2 + B₁.φ (-D.A) * (B₂.φ (-D.A) - B₁.φ (-D.A)) := by
      ring
    nlinarith [sq_nonneg (B₁.φ (-D.A))]
  have hgreen := green_identity B₁ B₂ hne
  have hksum_pos : 0 < (κ₁ + κ₂) * ∫ x in (-D.A)..D.A, B₁.φ x * B₂.φ x :=
    mul_pos (add_pos B₁.hκ_pos B₂.hκ_pos) (by linarith)
  have h2eps : 2 * (supB D * sepEps D) ≤ endpointC0 D / 2 := by
    have hmul := mul_le_mul_of_nonneg_left heps2 (by positivity : (0 : ℝ) ≤ 2 * supB D)
    have hL : 2 * supB D * (endpointC0 D / (4 * supB D)) = endpointC0 D / 2 := by
      field_simp [hB.ne']
      norm_num
    linarith
  linarith

theorem finite_admissible {u : ℝ → ℝ} (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_supp : HasCompactSupport u) :
    {κ : ℝ | Admissible u κ}.Finite := by
  obtain ⟨D⟩ := exists_potentialData hu_smooth hu_supp
  let ε : ℝ := sepEps D
  have hε : 0 < ε := sepEps_pos D
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp only [η]; linarith
  let δ : ℝ := η ^ 2 / D.M
  have hMpos : 0 < D.M := lt_of_lt_of_le zero_lt_one D.hM_ge_one
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let K : ℕ := Nat.ceil (2 * D.A / δ) + 1
  let L : ℕ := Nat.ceil (2 * supB D / η) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hL_pos : 0 < L := Nat.succ_pos _
  let gridPt : Fin K → ℝ := fun i => -D.A + (i.val : ℝ) * (2 * D.A / K)
  have hA : 0 < D.A := lt_trans zero_lt_one D.hA_gt_one
  have hgrid_mem : ∀ i : Fin K, gridPt i ∈ Set.Icc (-D.A) D.A := by
    intro i
    have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi_le : (i.val : ℝ) ≤ K := by exact_mod_cast i.isLt.le
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hstep_nn : 0 ≤ 2 * D.A / K := by positivity
    constructor
    · dsimp only [gridPt]
      linarith [mul_nonneg hi_nn hstep_nn]
    · dsimp only [gridPt]
      have hmul : (i.val : ℝ) * (2 * D.A / K) ≤ (K : ℝ) * (2 * D.A / K) :=
        mul_le_mul_of_nonneg_right hi_le hstep_nn
      have hKeq : (K : ℝ) * (2 * D.A / K) = 2 * D.A := by field_simp [hKR.ne']
      linarith
  have hgrid_cover : ∀ x ∈ Set.Icc (-D.A) D.A, ∃ i : Fin K, |x - gridPt i| ≤ δ := by
    intro x hx
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hstep : 2 * D.A / K ≤ δ := by
      have hceil : 2 * D.A / δ ≤ K := by
        have : Nat.ceil (2 * D.A / δ) ≤ K := Nat.le_succ _
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      rw [div_le_iff₀ hKR]
      have := (div_le_iff₀ hδ).mp hceil
      linarith
    by_cases hxA : x = D.A
    · refine ⟨⟨K - 1, Nat.sub_lt hK_pos zero_lt_one⟩, ?_⟩
      dsimp only [gridPt]
      rw [hxA]
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub hK_pos, Nat.cast_one]
      rw [hK1]
      have hdiff : D.A - (-D.A + ((K : ℝ) - 1) * (2 * D.A / K)) = 2 * D.A / K := by
        field_simp [hKR.ne']
        ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      exact hstep
    · have hx_lt : x < D.A := lt_of_le_of_ne hx.2 hxA
      let idx : ℕ := Nat.floor ((x + D.A) / (2 * D.A / K))
      have hidx_nn : 0 ≤ (x + D.A) / (2 * D.A / K) := by
        have : 0 ≤ x + D.A := by linarith [hx.1]
        positivity
      have hidx_lt : idx < K := by
        have hlt_real : (x + D.A) / (2 * D.A / K) < (K : ℝ) := by
          rw [div_lt_iff₀ (by positivity : 0 < 2 * D.A / K)]
          have hKeq : (K : ℝ) * (2 * D.A / K) = 2 * D.A := by field_simp [hKR.ne']
          linarith
        exact (Nat.floor_lt hidx_nn).mpr hlt_real
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      dsimp only [gridPt]
      have hlo : (idx : ℝ) ≤ (x + D.A) / (2 * D.A / K) := Nat.floor_le hidx_nn
      have hhi : (x + D.A) / (2 * D.A / K) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
      have hpos_step : 0 < 2 * D.A / K := by positivity
      have h1 : (idx : ℝ) * (2 * D.A / K) ≤ x + D.A := (le_div_iff₀ hpos_step).mp hlo
      have h2 : x + D.A < ((idx : ℝ) + 1) * (2 * D.A / K) := (div_lt_iff₀ hpos_step).mp hhi
      have hsub_nn : 0 ≤ x - (-D.A + (idx : ℝ) * (2 * D.A / K)) := by linarith
      have hsub_lt : x - (-D.A + (idx : ℝ) * (2 * D.A / K)) < 2 * D.A / K := by linarith
      rw [abs_of_nonneg hsub_nn]
      exact hsub_lt.le.trans hstep
  let chooseB : {κ : ℝ // Admissible u κ} → Σ κ : ℝ, BoundState D κ :=
    fun s => ⟨s.1, (boundState_of_admissible D s.2).some⟩
  let code : {κ : ℝ // Admissible u κ} → (Fin K → Fin L) :=
    fun s i => ⟨min (L - 1) (Nat.floor (((chooseB s).2.φ (gridPt i) + supB D) / η)),
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hL_pos zero_lt_one)⟩
  have hcode_inj : Function.Injective code := by
    intro s₁ s₂ hcode
    by_contra hne
    have hne_val : s₁.1 ≠ s₂.1 := fun h => hne (Subtype.ext h)
    let B₁ : BoundState D s₁.1 := (chooseB s₁).2
    let B₂ : BoundState D s₂.1 := (chooseB s₂).2
    have hgrid_close : ∀ i : Fin K, |B₁.φ (gridPt i) - B₂.φ (gridPt i)| ≤ η := by
      intro i
      have hi_eq := congrArg (fun f => (f i).val) hcode
      dsimp only [code] at hi_eq
      change min (L - 1) (Nat.floor ((B₁.φ (gridPt i) + supB D) / η)) =
          min (L - 1) (Nat.floor ((B₂.φ (gridPt i) + supB D) / η)) at hi_eq
      have hbd : ∀ {κ' : ℝ} (B : BoundState D κ'),
          Nat.floor ((B.φ (gridPt i) + supB D) / η) ≤ L - 1 := by
        intro κ' B
        have hmem := hgrid_mem i
        have habs := B.abs_le_supB hmem
        have hle1 : (B.φ (gridPt i) + supB D) / η ≤ 2 * supB D / η := by
          refine div_le_div_of_nonneg_right ?_ hη.le
          linarith [(abs_le.mp habs).2]
        have hle2 : 2 * supB D / η ≤ (L - 1 : ℕ) := by
          have : Nat.ceil (2 * supB D / η) ≤ L - 1 := by
            dsimp only [L]; omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast this)
        exact Nat.floor_le_of_le (hle1.trans hle2)
      rw [min_eq_right (hbd B₁), min_eq_right (hbd B₂)] at hi_eq
      have hnn1 : 0 ≤ (B₁.φ (gridPt i) + supB D) / η := by
        have habs := B₁.abs_le_supB (hgrid_mem i)
        refine div_nonneg ?_ hη.le
        linarith [(abs_le.mp habs).1]
      have hnn2 : 0 ≤ (B₂.φ (gridPt i) + supB D) / η := by
        have habs := B₂.abs_le_supB (hgrid_mem i)
        refine div_nonneg ?_ hη.le
        linarith [(abs_le.mp habs).1]
      have hlo1 : (Nat.floor ((B₁.φ (gridPt i) + supB D) / η) : ℝ) ≤
          (B₁.φ (gridPt i) + supB D) / η := Nat.floor_le hnn1
      have hhi1 : (B₁.φ (gridPt i) + supB D) / η <
          (Nat.floor ((B₁.φ (gridPt i) + supB D) / η) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo2 : (Nat.floor ((B₂.φ (gridPt i) + supB D) / η) : ℝ) ≤
          (B₂.φ (gridPt i) + supB D) / η := Nat.floor_le hnn2
      have hhi2 : (B₂.φ (gridPt i) + supB D) / η <
          (Nat.floor ((B₂.φ (gridPt i) + supB D) / η) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← hi_eq] at hlo2 hhi2
      have hdiv_diff : |(B₁.φ (gridPt i) + supB D) / η - (B₂.φ (gridPt i) + supB D) / η| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hdiv_eq : (B₁.φ (gridPt i) + supB D) / η - (B₂.φ (gridPt i) + supB D) / η =
          (B₁.φ (gridPt i) - B₂.φ (gridPt i)) / η := by
        ring
      rw [hdiv_eq, abs_div, abs_of_pos hη, div_le_one hη] at hdiv_diff
      exact hdiv_diff
    obtain ⟨x, hxmem, hsep⟩ := separation_lemma B₁ B₂ hne_val
    obtain ⟨i, hi_cov⟩ := hgrid_cover x hxmem
    have h1 := B₁.equicont hη hxmem (hgrid_mem i) hi_cov
    have h2 := B₂.equicont hη hxmem (hgrid_mem i) hi_cov
    have h3 := hgrid_close i
    have htri : |B₁.φ x - B₂.φ x| ≤
        |B₁.φ x - B₁.φ (gridPt i)| + |B₁.φ (gridPt i) - B₂.φ (gridPt i)| +
          |B₂.φ x - B₂.φ (gridPt i)| := by
      have hA1 : B₁.φ x - B₂.φ x =
          (B₁.φ x - B₁.φ (gridPt i)) + (B₁.φ (gridPt i) - B₂.φ (gridPt i)) +
            (-(B₂.φ x - B₂.φ (gridPt i))) := by ring
      rw [hA1]
      calc |(B₁.φ x - B₁.φ (gridPt i)) + (B₁.φ (gridPt i) - B₂.φ (gridPt i)) +
              -(B₂.φ x - B₂.φ (gridPt i))|
          ≤ |(B₁.φ x - B₁.φ (gridPt i)) + (B₁.φ (gridPt i) - B₂.φ (gridPt i))| +
              |-(B₂.φ x - B₂.φ (gridPt i))| := abs_add_le _ _
        _ ≤ (|B₁.φ x - B₁.φ (gridPt i)| + |B₁.φ (gridPt i) - B₂.φ (gridPt i)|) +
              |B₂.φ x - B₂.φ (gridPt i)| := by
            rw [abs_neg]
            exact add_le_add (abs_add_le _ _) le_rfl
    have hlt : |B₁.φ x - B₂.φ x| ≤ 3 * η := by linarith
    have hcontra : ε ≤ 3 * η := hsep.trans hlt
    dsimp only [η] at hcontra
    linarith
  have : Finite {κ : ℝ // Admissible u κ} := Finite.of_injective code hcode_inj
  exact Set.finite_coe_iff.mp this

end Proof

end MO260860

theorem OMA.solution : type_of% @OMA.S_mo_260860.main := by
  intro u hu_smooth hu_supp
  exact MO260860.finite_admissible hu_smooth hu_supp
