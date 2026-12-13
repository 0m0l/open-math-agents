import OMAStatements.S_mo_332756

open MeasureTheory
open scoped RealInnerProductSpace

namespace Mo332756Proof

/-! ### Part 1: Elementary scalar calculus & Gronwall inequality -/

lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun x => x * Real.cosh x) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
    have h3 : HasDerivAt g (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t := h1.sub h2
    convert h3 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr
        (fun t => (hderiv t).differentiableAt.continuousAt)).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_nonneg (le_of_lt ht) (Real.sinh_nonneg_iff.mpr (le_of_lt ht))
  have h0 : g 0 ≤ g u := hmono Set.self_mem_Ici hu hu
  simp only [g, zero_mul, Real.sinh_zero, sub_self, sub_nonneg] at h0
  exact h0

lemma cosh_le_exp_half_sq {c : ℝ} (hc : 0 ≤ c) : Real.cosh c ≤ Real.exp (c ^ 2 / 2) := by
  let h : ℝ → ℝ := fun t => Real.cosh t * Real.exp (-(t ^ 2 / 2))
  have hderiv : ∀ t : ℝ, HasDerivAt h ((Real.sinh t - t * Real.cosh t) * Real.exp (-(t ^ 2 / 2))) t := by
    intro t
    have hexp : HasDerivAt (fun x => Real.exp (-(x ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t := by
      have hp : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
        have hdiv : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-(2 * t ^ (2 - 1) / 2)) t :=
          (hsq.div_const 2).neg
        convert hdiv using 1
        ring
      exact hp.exp
    have hmul : HasDerivAt h
        (Real.sinh t * Real.exp (-(t ^ 2 / 2)) + Real.cosh t * (Real.exp (-(t ^ 2 / 2)) * (-t))) t :=
      (Real.hasDerivAt_cosh t).mul hexp
    convert hmul using 1
    ring
  have hanti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr
        (fun t => (hderiv t).differentiableAt.continuousAt)).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (sinh_le_mul_cosh (le_of_lt ht))) (le_of_lt (Real.exp_pos _))
  have h0 : h c ≤ h 0 := hanti Set.self_mem_Ici hc hc
  simp only [h, Real.cosh_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero,
    Real.exp_zero, mul_one] at h0
  have hpos : 0 < Real.exp (c ^ 2 / 2) := Real.exp_pos _
  calc
    Real.cosh c = Real.cosh c * Real.exp (-(c ^ 2 / 2)) * Real.exp (c ^ 2 / 2) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (c ^ 2 / 2) := mul_le_mul_of_nonneg_right h0 (le_of_lt hpos)
    _ = Real.exp (c ^ 2 / 2) := one_mul _

lemma gronwall_cosh {φ φ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h1 : ∀ t, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t, ∃ d, HasDerivAt φ' d t ∧ d ≤ c ^ 2 * φ t) :
    φ 1 ≤ Real.cosh c * φ 0 + (Real.sinh c / c) * φ' 0 := by
  let h₁ : ℝ → ℝ := fun t => Real.exp (-c * t) * (φ' t + c * φ t)
  have hh₁_deriv : ∀ t, ∃ d₁, HasDerivAt h₁ d₁ t ∧ d₁ ≤ 0 := by
    intro t
    obtain ⟨d, hd, hdle⟩ := h2 t
    have hexp : HasDerivAt (fun x => Real.exp (-c * x)) (Real.exp (-c * t) * (-c)) t := by
      have hlin : HasDerivAt (fun x => -c * x) (-c * 1) t := (hasDerivAt_id t).const_mul (-c)
      convert hlin.exp using 1
      ring
    have hsum : HasDerivAt (fun x => φ' x + c * φ x) (d + c * φ' t) t :=
      hd.add ((h1 t).const_mul c)
    have hmul : HasDerivAt h₁
        (Real.exp (-c * t) * (-c) * (φ' t + c * φ t) + Real.exp (-c * t) * (d + c * φ' t)) t :=
      hexp.mul hsum
    refine ⟨Real.exp (-c * t) * (d - c ^ 2 * φ t), ?_, ?_⟩
    · convert hmul using 1
      ring
    · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr hdle)
  have hh₁_anti : AntitoneOn h₁ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr
        (fun t => (hh₁_deriv t).choose_spec.1.differentiableAt.continuousAt)).continuousOn
    · exact fun t _ => (hh₁_deriv t).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t _
      obtain ⟨d₁, hd₁, hd₁le⟩ := hh₁_deriv t
      rwa [hd₁.deriv]
  have hstep1 : ∀ t : ℝ, 0 ≤ t → φ' t + c * φ t ≤ Real.exp (c * t) * (φ' 0 + c * φ 0) := by
    intro t ht
    have hle : h₁ t ≤ h₁ 0 := hh₁_anti Set.self_mem_Ici ht ht
    simp only [h₁, mul_zero, Real.exp_zero, one_mul] at hle
    have hpos : 0 < Real.exp (c * t) := Real.exp_pos _
    calc
      φ' t + c * φ t = Real.exp (c * t) * (Real.exp (-c * t) * (φ' t + c * φ t)) := by
        rw [← mul_assoc, ← Real.exp_add]
        have : c * t + -c * t = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      _ ≤ Real.exp (c * t) * (φ' 0 + c * φ 0) := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
  let A₀ := φ' 0 + c * φ 0
  let h₂ : ℝ → ℝ := fun t => Real.exp (c * t) * φ t - ((Real.exp (2 * c * t) - 1) / (2 * c)) * A₀
  have hh₂_deriv : ∀ t,
      HasDerivAt h₂ (Real.exp (c * t) * (φ' t + c * φ t) - Real.exp (2 * c * t) * A₀) t := by
    intro t
    have hexp1 : HasDerivAt (fun x => Real.exp (c * x)) (Real.exp (c * t) * c) t := by
      have hlin : HasDerivAt (fun x => c * x) (c * 1) t := (hasDerivAt_id t).const_mul c
      convert hlin.exp using 1
      ring
    have hterm1 : HasDerivAt (fun x => Real.exp (c * x) * φ x)
        (Real.exp (c * t) * (φ' t + c * φ t)) t := by
      have hmul : HasDerivAt (fun x => Real.exp (c * x) * φ x)
          (Real.exp (c * t) * c * φ t + Real.exp (c * t) * φ' t) t := hexp1.mul (h1 t)
      convert hmul using 1
      ring
    have hexp2 : HasDerivAt (fun x => Real.exp (2 * c * x)) (Real.exp (2 * c * t) * (2 * c)) t := by
      have hlin : HasDerivAt (fun x => 2 * c * x) (2 * c * 1) t := (hasDerivAt_id t).const_mul (2 * c)
      convert hlin.exp using 1
      ring
    have hterm2 : HasDerivAt (fun x => ((Real.exp (2 * c * x) - 1) / (2 * c)) * A₀)
        (Real.exp (2 * c * t) * A₀) t := by
      have hmul : HasDerivAt (fun x => ((Real.exp (2 * c * x) - 1) / (2 * c)) * A₀)
          ((Real.exp (2 * c * t) * (2 * c)) / (2 * c) * A₀) t :=
        ((hexp2.sub_const 1).div_const (2 * c)).mul_const A₀
      convert hmul using 1
      have hc2 : 2 * c ≠ 0 := ne_of_gt (by linarith)
      field_simp [hc2]
    exact hterm1.sub hterm2
  have hh₂_anti : AntitoneOn h₂ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr
        (fun t => (hh₂_deriv t).differentiableAt.continuousAt)).continuousOn
    · exact fun t _ => (hh₂_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hh₂_deriv t).deriv, sub_nonpos]
      calc
        Real.exp (c * t) * (φ' t + c * φ t)
          ≤ Real.exp (c * t) * (Real.exp (c * t) * A₀) :=
            mul_le_mul_of_nonneg_left (hstep1 t (le_of_lt ht)) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (2 * c * t) * A₀ := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; ring
  have hle2 : h₂ 1 ≤ h₂ 0 := hh₂_anti Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp only [h₂, mul_one, mul_zero, Real.exp_zero, one_mul, sub_self, zero_div, zero_mul,
    sub_zero] at hle2
  have hexp_pos : 0 < Real.exp c := Real.exp_pos c
  have hstep2 : Real.exp c * φ 1 ≤ φ 0 + ((Real.exp (2 * c) - 1) / (2 * c)) * A₀ := by linarith
  have hdiv : φ 1 ≤ (φ 0 + ((Real.exp (2 * c) - 1) / (2 * c)) * A₀) / Real.exp c :=
    (le_div_iff₀ hexp_pos).mpr (by linarith)
  refine le_trans hdiv (le_of_eq ?_)
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have h2c : Real.exp (2 * c) = Real.exp c * Real.exp c := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2c]
  have hc0 : c ≠ 0 := ne_of_gt hc
  have he0 : Real.exp c ≠ 0 := ne_of_gt hexp_pos
  simp only [A₀]
  field_simp [hc0, he0]
  ring

/-! ### Part 2: Deterministic Hilbert-space `cosh` inequality -/

open scoped Classical in
/-- The smooth gradient direction `x ↦ (sinh (lam * ‖x‖) / ‖x‖) • x` (with `0` at `x = 0`). -/
noncomputable def sinhDir {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (x : H) : H :=
  if x = 0 then 0 else (Real.sinh (lam * ‖x‖) / ‖x‖) • x

lemma norm_sinhDir {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam : ℝ} (hlam : 0 ≤ lam) (x : H) :
    ‖sinhDir lam x‖ = Real.sinh (lam * ‖x‖) := by
  by_cases hx : x = 0
  · simp [sinhDir, hx]
  · simp only [sinhDir, hx, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnn : 0 ≤ Real.sinh (lam * ‖x‖) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hlam (le_of_lt hpos))
    rw [abs_of_nonneg (div_nonneg hnn (le_of_lt hpos)), div_mul_cancel₀ _ (ne_of_gt hpos)]

lemma continuous_sinhDir {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (sinhDir lam : H → H) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    have hcont : Continuous (fun y : H => Real.sinh (lam * ‖y‖)) := by fun_prop
    have h0 : ContinuousAt (fun y : H => Real.sinh (lam * ‖y‖)) 0 := hcont.continuousAt
    rw [Metric.continuousAt_iff] at h0
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := h0 ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hsy := hball hy
    have hs0 : sinhDir lam (0 : H) = 0 := by simp [sinhDir]
    rw [hs0, dist_zero_right, norm_sinhDir hlam]
    simp only [norm_zero, mul_zero, Real.sinh_zero, dist_zero_right, Real.norm_eq_abs] at hsy
    have hnn : 0 ≤ Real.sinh (lam * ‖y‖) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg hlam (norm_nonneg y))
    rwa [abs_of_nonneg hnn] at hsy
  · have hopen : IsOpen {y : H | y ≠ 0} := isOpen_ne
    have hmem : {y : H | y ≠ 0} ∈ nhds x := hopen.mem_nhds hx
    have heq : sinhDir lam =ᶠ[nhds x] fun y : H => (Real.sinh (lam * ‖y‖) / ‖y‖) • y := by
      filter_upwards [hmem] with y hy
      simp [sinhDir, hy]
    refine ContinuousAt.congr ?_ heq.symm
    have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have h1 : ContinuousAt (fun y : H => Real.sinh (lam * ‖y‖)) x := by fun_prop
    have h2 : ContinuousAt (fun y : H => ‖y‖) x := continuous_norm.continuousAt
    exact (h1.div h2 hnorm_ne).smul continuousAt_id

lemma cosh_hilbert_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) (x ξ : H) (hξ : ‖ξ‖ ≤ L) :
    Real.cosh (lam * ‖x + ξ‖) ≤
      Real.cosh (lam * L) * Real.cosh (lam * ‖x‖) +
        (Real.sinh (lam * L) / L) * ⟪sinhDir lam x, ξ⟫ := by
  have hc : 0 < lam * L := mul_pos hlam hL
  have hcs_le : ⟪x, ξ⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
    have h1 : |⟪x, ξ⟫| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
    have h2 : |⟪x, ξ⟫| ^ 2 ≤ (‖x‖ * ‖ξ‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs, mul_pow] using h2
  by_cases hstrict : ⟪x, ξ⟫ ^ 2 < ‖x‖ ^ 2 * ‖ξ‖ ^ 2
  · -- Case 1: strictly linearly independent (`x + t • ξ ≠ 0` for all `t : ℝ`)
    have hx_ne : x ≠ 0 := by
      intro h; subst h; simp at hstrict
    have hξ_ne : ξ ≠ 0 := by
      intro h; subst h; simp at hstrict
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    let q : ℝ → ℝ := fun t => ‖x‖ ^ 2 + 2 * t * ⟪x, ξ⟫ + t ^ 2 * ‖ξ‖ ^ 2
    let p : ℝ → ℝ := fun t => ⟪x, ξ⟫ + t * ‖ξ‖ ^ 2
    let r : ℝ → ℝ := fun t => Real.sqrt (q t)
    have hq_eq : ∀ t : ℝ, q t = ‖x + t • ξ‖ ^ 2 := by
      intro t
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [q]
      ring
    have hq_pos : ∀ t : ℝ, 0 < q t := by
      intro t
      have hmul : ‖ξ‖ ^ 2 * q t =
          (t * ‖ξ‖ ^ 2 + ⟪x, ξ⟫) ^ 2 + (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2) := by
        simp only [q]; ring
      have hpos : 0 < ‖ξ‖ ^ 2 * q t := by
        rw [hmul]
        linarith [sq_nonneg (t * ‖ξ‖ ^ 2 + ⟪x, ξ⟫)]
      exact pos_of_mul_pos_right hpos (sq_nonneg _)
    have hr_pos : ∀ t : ℝ, 0 < r t := fun t => Real.sqrt_pos.mpr (hq_pos t)
    have hr_eq : ∀ t : ℝ, r t = ‖x + t • ξ‖ := fun t => by
      simp only [r, hq_eq, Real.sqrt_sq (norm_nonneg _)]
    have hr_sq : ∀ t : ℝ, r t ^ 2 = q t := fun t => Real.sq_sqrt (le_of_lt (hq_pos t))
    have hq_deriv : ∀ t, HasDerivAt q (2 * p t) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ => 2 * u * ⟪x, ξ⟫) (2 * ⟪x, ξ⟫) t :=
        (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const ⟪x, ξ⟫).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u : ℝ => u ^ 2 * ‖ξ‖ ^ 2) (2 * t * ‖ξ‖ ^ 2) t :=
        ((hasDerivAt_pow 2 t).mul_const (‖ξ‖ ^ 2)).congr_deriv (by ring)
      exact ((h1.const_add (‖x‖ ^ 2)).add h2).congr_deriv (by simp only [p]; ring)
    have hp_deriv : ∀ t, HasDerivAt p (‖ξ‖ ^ 2) t := by
      intro t
      exact (((hasDerivAt_id t).mul_const (‖ξ‖ ^ 2)).const_add ⟪x, ξ⟫).congr_deriv (by ring)
    have hr_deriv : ∀ t, HasDerivAt r (p t / r t) t := by
      intro t
      have hrne : r t ≠ 0 := ne_of_gt (hr_pos t)
      exact ((hq_deriv t).sqrt (ne_of_gt (hq_pos t))).congr_deriv (by
        simp only [r]; field_simp [hrne])
    let φ : ℝ → ℝ := fun t => Real.cosh (lam * r t)
    let φ' : ℝ → ℝ := fun t => lam * Real.sinh (lam * r t) * (p t / r t)
    have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := by
      intro t
      exact ((hr_deriv t).const_mul lam).cosh.congr_deriv (by simp only [φ']; ring)
    have hφ'_deriv : ∀ t, ∃ d, HasDerivAt φ' d t ∧ d ≤ (lam * L) ^ 2 * φ t := by
      intro t
      have hrne : r t ≠ 0 := ne_of_gt (hr_pos t)
      have h1 : HasDerivAt (fun u => lam * Real.sinh (lam * r u))
          (lam ^ 2 * Real.cosh (lam * r t) * (p t / r t)) t :=
        (((hr_deriv t).const_mul lam).sinh.const_mul lam).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u => p u / r u)
          ((‖ξ‖ ^ 2 * r t - p t * (p t / r t)) / r t ^ 2) t :=
        (hp_deriv t).div (hr_deriv t) hrne
      let d := lam ^ 2 * Real.cosh (lam * r t) * (p t / r t) ^ 2 +
        lam * (Real.sinh (lam * r t) / r t) * ((‖ξ‖ ^ 2 * r t ^ 2 - p t ^ 2) / r t ^ 2)
      refine ⟨d, ?_, ?_⟩
      · exact (h1.mul h2).congr_deriv (by simp only [d]; field_simp [hrne])
      · have hdiff_nn : 0 ≤ ‖ξ‖ ^ 2 * r t ^ 2 - p t ^ 2 := by
          rw [hr_sq]
          have : ‖ξ‖ ^ 2 * q t - p t ^ 2 = ‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2 := by
            simp only [q, p]; ring
          linarith
        have hsinh_le : lam * (Real.sinh (lam * r t) / r t) ≤ lam ^ 2 * Real.cosh (lam * r t) := by
          have h0 : Real.sinh (lam * r t) ≤ lam * r t * Real.cosh (lam * r t) :=
            sinh_le_mul_cosh (le_of_lt (mul_pos hlam (hr_pos t)))
          have h1' : Real.sinh (lam * r t) / r t ≤ lam * Real.cosh (lam * r t) :=
            (div_le_iff₀ (hr_pos t)).mpr (by linarith)
          calc
            lam * (Real.sinh (lam * r t) / r t) ≤ lam * (lam * Real.cosh (lam * r t)) :=
              mul_le_mul_of_nonneg_left h1' (le_of_lt hlam)
            _ = lam ^ 2 * Real.cosh (lam * r t) := by ring
        have hterm2_le :
            lam * (Real.sinh (lam * r t) / r t) * ((‖ξ‖ ^ 2 * r t ^ 2 - p t ^ 2) / r t ^ 2) ≤
            lam ^ 2 * Real.cosh (lam * r t) * ((‖ξ‖ ^ 2 * r t ^ 2 - p t ^ 2) / r t ^ 2) :=
          mul_le_mul_of_nonneg_right hsinh_le (div_nonneg hdiff_nn (sq_nonneg _))
        have hsum_eq :
            lam ^ 2 * Real.cosh (lam * r t) * (p t / r t) ^ 2 +
            lam ^ 2 * Real.cosh (lam * r t) * ((‖ξ‖ ^ 2 * r t ^ 2 - p t ^ 2) / r t ^ 2) =
            (lam * ‖ξ‖) ^ 2 * Real.cosh (lam * r t) := by
          field_simp [hrne]; ring
        have hξL : (lam * ‖ξ‖) ^ 2 ≤ (lam * L) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (le_of_lt hlam) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hξ (le_of_lt hlam)) 2
        calc
          d ≤ (lam * ‖ξ‖) ^ 2 * Real.cosh (lam * r t) := by linarith
          _ ≤ (lam * L) ^ 2 * Real.cosh (lam * r t) :=
            mul_le_mul_of_nonneg_right hξL (le_of_lt (Real.cosh_pos _))
    have hgr := gronwall_cosh hc hφ_deriv hφ'_deriv
    have hφ0 : φ 0 = Real.cosh (lam * ‖x‖) := by simp [φ, hr_eq]
    have hφ1 : φ 1 = Real.cosh (lam * ‖x + ξ‖) := by simp [φ, hr_eq]
    have hφ'0 : φ' 0 = lam * ⟪sinhDir lam x, ξ⟫ := by
      simp only [φ', p, hr_eq, zero_smul, add_zero, zero_mul, add_zero, sinhDir, hx_ne, ↓reduceIte,
        inner_smul_left, RCLike.conj_to_real]
      ring
    rw [hφ0, hφ1, hφ'0] at hgr
    calc
      Real.cosh (lam * ‖x + ξ‖)
        ≤ Real.cosh (lam * L) * Real.cosh (lam * ‖x‖) +
            Real.sinh (lam * L) / (lam * L) * (lam * ⟪sinhDir lam x, ξ⟫) := hgr
      _ = Real.cosh (lam * L) * Real.cosh (lam * ‖x‖) +
            Real.sinh (lam * L) / L * ⟪sinhDir lam x, ξ⟫ := by
          have hlam0 : lam ≠ 0 := ne_of_gt hlam
          have hL0 : L ≠ 0 := ne_of_gt hL
          field_simp [hlam0, hL0]
  · -- Case 2: linearly dependent (`⟪x, ξ⟫² = ‖x‖² ‖ξ‖²`)
    have heq : ⟪x, ξ⟫ ^ 2 = ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := le_antisymm hcs_le (le_of_not_gt hstrict)
    by_cases hξ0 : ξ = 0
    · subst hξ0
      simp only [add_zero, inner_zero_right, mul_zero]
      have h1 : 1 ≤ Real.cosh (lam * L) := Real.one_le_cosh _
      nlinarith [Real.cosh_pos (lam * ‖x‖)]
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      have hξ_ne : ‖ξ‖ ≠ 0 := ne_of_gt hξ_pos
      let s : ℝ := ⟪x, ξ⟫ / ‖ξ‖ ^ 2
      have hxs : x = s • ξ := by
        have hsq : ‖x - s • ξ‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          simp only [s]
          field_simp [hξ_ne]
          linarith
        have h0 : ‖x - s • ξ‖ = 0 := sq_eq_zero_iff.mp hsq
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      let φ : ℝ → ℝ := fun t => Real.cosh (lam * (s + t) * ‖ξ‖)
      let φ' : ℝ → ℝ := fun t => lam * ‖ξ‖ * Real.sinh (lam * (s + t) * ‖ξ‖)
      have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := by
        intro t
        have hlin : HasDerivAt (fun u => lam * (s + u) * ‖ξ‖) (lam * ‖ξ‖) t :=
          ((((hasDerivAt_id t).const_add s).const_mul lam).mul_const ‖ξ‖).congr_deriv (by ring)
        exact hlin.cosh.congr_deriv (by simp only [φ']; ring)
      have hφ'_deriv : ∀ t, ∃ d, HasDerivAt φ' d t ∧ d ≤ (lam * L) ^ 2 * φ t := by
        intro t
        have hlin : HasDerivAt (fun u => lam * (s + u) * ‖ξ‖) (lam * ‖ξ‖) t :=
          ((((hasDerivAt_id t).const_add s).const_mul lam).mul_const ‖ξ‖).congr_deriv (by ring)
        refine ⟨(lam * ‖ξ‖) ^ 2 * φ t, ?_, ?_⟩
        · exact (hlin.sinh.const_mul (lam * ‖ξ‖)).congr_deriv (by simp only [φ]; ring)
        · have hξL : (lam * ‖ξ‖) ^ 2 ≤ (lam * L) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt hlam) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hξ (le_of_lt hlam)) 2
          exact mul_le_mul_of_nonneg_right hξL (le_of_lt (Real.cosh_pos _))
      have hgr := gronwall_cosh hc hφ_deriv hφ'_deriv
      have hφ0 : φ 0 = Real.cosh (lam * ‖x‖) := by
        simp only [φ, add_zero, hxs, norm_smul, Real.norm_eq_abs]
        have h1 : lam * (|s| * ‖ξ‖) = |lam * s * ‖ξ‖| := by
          rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos hξ_pos]; ring
        rw [h1, Real.cosh_abs]
      have hφ1 : φ 1 = Real.cosh (lam * ‖x + ξ‖) := by
        have hsum : x + ξ = (s + 1) • ξ := by rw [hxs, add_smul, one_smul]
        simp only [φ, hsum, norm_smul, Real.norm_eq_abs]
        have h1 : lam * (|s + 1| * ‖ξ‖) = |lam * (s + 1) * ‖ξ‖| := by
          rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos hξ_pos]; ring
        rw [h1, Real.cosh_abs]
      have hφ'0 : φ' 0 = lam * ⟪sinhDir lam x, ξ⟫ := by
        by_cases hs0 : s = 0
        · have hx0 : x = 0 := by rw [hxs, hs0, zero_smul]
          simp [φ', hs0, hx0, sinhDir]
        · have hx_ne : x ≠ 0 := by
            rw [hxs]; exact smul_ne_zero hs0 hξ0
          simp only [φ', add_zero, sinhDir, hx_ne, ↓reduceIte, inner_smul_left, RCLike.conj_to_real]
          rw [hxs, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              norm_smul, Real.norm_eq_abs]
          rcases lt_or_gt_of_ne hs0 with hlt | hgt
          · rw [abs_of_neg hlt]
            have hneg : lam * (-s * ‖ξ‖) = -(lam * s * ‖ξ‖) := by ring
            rw [hneg, Real.sinh_neg]
            field_simp [hs0, hξ_ne]
          · rw [abs_of_pos hgt]
            have hmul : lam * (s * ‖ξ‖) = lam * s * ‖ξ‖ := by ring
            rw [hmul]
            field_simp [hs0, hξ_ne]
      rw [hφ0, hφ1, hφ'0] at hgr
      calc
        Real.cosh (lam * ‖x + ξ‖)
          ≤ Real.cosh (lam * L) * Real.cosh (lam * ‖x‖) +
              Real.sinh (lam * L) / (lam * L) * (lam * ⟪sinhDir lam x, ξ⟫) := hgr
        _ = Real.cosh (lam * L) * Real.cosh (lam * ‖x‖) +
              Real.sinh (lam * L) / L * ⟪sinhDir lam x, ξ⟫ := by
            have hlam0 : lam ≠ 0 := ne_of_gt hlam
            have hL0 : L ≠ 0 := ne_of_gt hL
            field_simp [hlam0, hL0]

/-! ### Part 3: Ville's maximal inequality (finite & infinite horizon) -/

lemma ville_finite {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hsm : ∀ n, StronglyMeasurable[ℱ n] (M n))
    (hnonneg : ∀ n ω, 0 ≤ M n ω)
    (hint : ∀ n, Integrable (M n) μ)
    (hstep : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A → ∫ ω in A, M (n + 1) ω ∂μ ≤ ∫ ω in A, M n ω ∂μ)
    {α : ℝ} (hα : 0 < α) (K : ℕ) :
    μ (⋃ k ≤ K, {ω | α ≤ M k ω}) ≤ ENNReal.ofReal ((∫ ω, M 0 ω ∂μ) / α) := by
  let B : ℕ → Set Ω := fun k => ⋂ j ≤ k, {ω | M j ω < α}
  let E : ℕ → Set Ω := fun k =>
    match k with
    | 0 => {ω | α ≤ M 0 ω}
    | k + 1 => B k ∩ {ω | α ≤ M (k + 1) ω}
  have hM_meas : ∀ n, Measurable[ℱ n] (M n) := fun n => (hsm n).measurable
  have hB_meas : ∀ k, MeasurableSet[ℱ k] (B k) := by
    intro k
    refine MeasurableSet.biInter (Set.to_countable _) (fun j hj => ?_)
    exact ℱ.mono hj _ ((hM_meas j) measurableSet_Iio)
  have hE_meas : ∀ k, MeasurableSet[ℱ k] (E k) := by
    intro k
    cases k with
    | zero => exact (hM_meas 0) measurableSet_Ici
    | succ k =>
      exact (ℱ.mono (Nat.le_succ k) _ (hB_meas k)).inter ((hM_meas (k + 1)) measurableSet_Ici)
  have hB_succ : ∀ k, B (k + 1) = B k ∩ {ω | M (k + 1) ω < α} := by
    intro k
    ext ω
    simp only [B, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun j hj => h j (Nat.le_succ_of_le hj), h (k + 1) (le_refl _)⟩
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact h1 j (Nat.lt_succ_iff.mp hlt)
      · exact h2
  have hB_split : ∀ k, B k = E (k + 1) ∪ B (k + 1) := by
    intro k
    rw [hB_succ]
    ext ω
    simp only [E, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases le_or_gt α (M (k + 1) ω) with hle | hlt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hlt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hEB_disj : ∀ k, Disjoint (E (k + 1)) (B (k + 1)) := by
    intro k
    rw [hB_succ, Set.disjoint_left]
    intro ω h1 h2
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
    exact not_lt_of_ge h1.2 h2.2
  have hkey : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), ∫ ω in E k, M k ω ∂μ) + ∫ ω in B m, M m ω ∂μ ≤
        ∫ ω, M 0 ω ∂μ := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      have hdisj : Disjoint (E 0) (B 0) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        simp only [E, B, Set.mem_ofPred_eq, Set.mem_iInter] at h1 h2
        exact not_lt_of_ge h1 (h2 0 (le_refl 0))
      have hunion : E 0 ∪ B 0 = Set.univ := by
        ext ω
        simp only [E, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_univ, iff_true]
        rcases le_or_gt α (M 0 ω) with hle | hlt
        · exact Or.inl hle
        · exact Or.inr (fun j hj => by rw [Nat.le_zero.mp hj]; exact hlt)
      have hB0_m : MeasurableSet (B 0) := ℱ.le 0 _ (hB_meas 0)
      rw [← setIntegral_union hdisj hB0_m (hint 0).integrableOn (hint 0).integrableOn,
          hunion, setIntegral_univ]
    | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hBm_m : MeasurableSet (B (m + 1)) := ℱ.le (m + 1) _ (hB_meas (m + 1))
      rw [← setIntegral_union (hEB_disj m) hBm_m (hint (m + 1)).integrableOn (hint (m + 1)).integrableOn,
          ← hB_split m]
      linarith [hstep m (B m) (hB_meas m), ih]
  have hsum_le : ∑ k ∈ Finset.range (K + 1), ∫ ω in E k, M k ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
    have hB_nn : 0 ≤ ∫ ω in B K, M K ω ∂μ :=
      setIntegral_nonneg (ℱ.le K _ (hB_meas K)) (fun ω _ => hnonneg K ω)
    linarith [hkey K]
  have hE_lower : ∀ k, α * (μ (E k)).toReal ≤ ∫ ω in E k, M k ω ∂μ := by
    intro k
    have hle : ∫ ω in E k, (fun _ => α) ω ∂μ ≤ ∫ ω in E k, M k ω ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
        (hint k).integrableOn (ℱ.le k _ (hE_meas k)) (fun ω hω => ?_)
      cases k with
      | zero => exact hω
      | succ k => exact hω.2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  have hsum_meas : α * ∑ k ∈ Finset.range (K + 1), (μ (E k)).toReal ≤ ∫ ω, M 0 ω ∂μ := by
    rw [Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum (fun k _ => hE_lower k)) hsum_le
  have hE_disj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) E := by
    intro i hi j hj hij
    wlog hlt : i < j generalizing i j
    · exact (this hj hi hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    cases j with
    | zero => omega
    | succ j =>
      change Disjoint (E i) (E (j + 1))
      rw [Set.disjoint_left]
      intro ω hωi hωj
      have hlt_i : M i ω < α := by
        have := hωj.1
        simp only [B, Set.mem_iInter, Set.mem_ofPred_eq] at this
        exact this i (Nat.lt_succ_iff.mp hlt)
      have hge_i : α ≤ M i ω := by
        cases i with
        | zero => exact hωi
        | succ i => exact hωi.2
      exact not_lt_of_ge hge_i hlt_i
  have hunion_eq : (⋃ k ≤ K, {ω | α ≤ M k ω}) = ⋃ k ∈ Finset.range (K + 1), E k := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨k, hkK, hMk⟩
      classical
      let k₀ := Nat.find (⟨k, hMk⟩ : ∃ j, α ≤ M j ω)
      have hk₀ : α ≤ M k₀ ω := Nat.find_spec (⟨k, hMk⟩ : ∃ j, α ≤ M j ω)
      have hk₀_le : k₀ ≤ k := Nat.find_min' _ hMk
      refine ⟨k₀, le_trans hk₀_le hkK, ?_⟩
      cases h : k₀ with
      | zero =>
        rw [h] at hk₀
        exact hk₀
      | succ m =>
        rw [h] at hk₀
        refine ⟨?_, hk₀⟩
        simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]
        intro j hj
        have hlt : j < k₀ := by omega
        exact lt_of_not_ge (Nat.find_min (⟨k, hMk⟩ : ∃ j, α ≤ M j ω) hlt)
    · rintro ⟨k, hkK, hEk⟩
      refine ⟨k, hkK, ?_⟩
      cases k with
      | zero => exact hEk
      | succ k => exact hEk.2
  have hmeas_union : μ (⋃ k ≤ K, {ω | α ≤ M k ω}) = ∑ k ∈ Finset.range (K + 1), μ (E k) := by
    rw [hunion_eq, measure_biUnion_finset hE_disj (fun k _ => ℱ.le k _ (hE_meas k))]
  have htoReal : (μ (⋃ k ≤ K, {ω | α ≤ M k ω})).toReal =
      ∑ k ∈ Finset.range (K + 1), (μ (E k)).toReal := by
    rw [hmeas_union, ENNReal.toReal_sum (fun k _ => measure_ne_top μ _)]
  have hreal_le : (μ (⋃ k ≤ K, {ω | α ≤ M k ω})).toReal ≤ (∫ ω, M 0 ω ∂μ) / α := by
    rw [le_div_iff₀ hα, mul_comm, htoReal]
    exact hsum_meas
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

lemma ville_infinite {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hsm : ∀ n, StronglyMeasurable[ℱ n] (M n))
    (hnonneg : ∀ n ω, 0 ≤ M n ω)
    (hint : ∀ n, Integrable (M n) μ)
    (hstep : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A → ∫ ω in A, M (n + 1) ω ∂μ ≤ ∫ ω in A, M n ω ∂μ)
    {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n : ℕ, α ≤ M n ω} ≤ ENNReal.ofReal ((∫ ω, M 0 ω ∂μ) / α) := by
  let U : ℕ → Set Ω := fun K => ⋃ k ≤ K, {ω | α ≤ M k ω}
  have hU_mono : Monotone U := by
    intro K₁ K₂ hle ω hω
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨k, hk, hMk⟩
    exact ⟨k, le_trans hk hle, hMk⟩
  have hU_eq : {ω | ∃ n : ℕ, α ≤ M n ω} = ⋃ K : ℕ, U K := by
    ext ω
    simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, n, le_refl n, hn⟩
    · rintro ⟨_, k, _, hk⟩; exact ⟨k, hk⟩
  rw [hU_eq, hU_mono.measure_iUnion]
  exact iSup_le (fun K => ville_finite hsm hnonneg hint hstep hα K)

/-! ### Part 4: Pinelis's `cosh` supermartingale and main theorem -/

lemma pinelis_supermartingale_ville
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → H} {L lam α : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hα : 0 < α)
    (hf : Martingale f ℱ μ)
    (hf0 : ∀ᵐ ω ∂μ, f 0 ω = 0)
    (hinc : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L) :
    μ {ω | ∃ n : ℕ, α ≤ Real.cosh (lam * ‖f n ω‖) *
        Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2))} ≤
      ENNReal.ofReal (1 / α) := by
  let M : ℕ → Ω → ℝ := fun n ω =>
    Real.cosh (lam * ‖f n ω‖) * Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2))
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ (n : ℝ) * L := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hf0] with ω hω
      simp [hω]
    | succ n ih =>
      filter_upwards [ih, hinc n] with ω h1 h2
      have htri : ‖f (n + 1) ω‖ ≤ ‖f n ω‖ + ‖f (n + 1) ω - f n ω‖ := by
        calc
          ‖f (n + 1) ω‖ = ‖f n ω + (f (n + 1) ω - f n ω)‖ := by rw [add_sub_cancel]
          _ ≤ ‖f n ω‖ + ‖f (n + 1) ω - f n ω‖ := norm_add_le _ _
      push_cast
      linarith
  have hM_sm : ∀ n, StronglyMeasurable[ℱ n] (M n) := by
    intro n
    have hcont : Continuous (fun x : H =>
        Real.cosh (lam * ‖x‖) * Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2))) := by fun_prop
    exact hcont.comp_stronglyMeasurable (hf.stronglyMeasurable n)
  have hM_nonneg : ∀ n ω, 0 ≤ M n ω := fun n ω =>
    mul_nonneg (le_of_lt (Real.cosh_pos _)) (le_of_lt (Real.exp_pos _))
  have hM_int : ∀ n, Integrable (M n) μ := by
    intro n
    refine Integrable.of_bound ((hM_sm n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.cosh (lam * ((n : ℝ) * L)) * Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2))) ?_
    filter_upwards [hbound n] with ω hω
    rw [Real.norm_of_nonneg (hM_nonneg n ω)]
    have hcosh : Real.cosh (lam * ‖f n ω‖) ≤ Real.cosh (lam * ((n : ℝ) * L)) := by
      have h1 : 0 ≤ lam * ‖f n ω‖ := mul_nonneg (le_of_lt hlam) (norm_nonneg _)
      have h2 : lam * ‖f n ω‖ ≤ lam * ((n : ℝ) * L) := mul_le_mul_of_nonneg_left hω (le_of_lt hlam)
      rwa [Real.cosh_le_cosh, abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]
    exact mul_le_mul_of_nonneg_right hcosh (le_of_lt (Real.exp_pos _))
  have hM_step : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
      ∫ ω in A, M (n + 1) ω ∂μ ≤ ∫ ω in A, M n ω ∂μ := by
    intro n A hA
    let c_n : ℝ := Real.exp (-(lam ^ 2 * L ^ 2 * ((n + 1 : ℕ) : ℝ) / 2))
    have hc_n_pos : 0 < c_n := Real.exp_pos _
    let v : Ω → H := fun ω => sinhDir lam (f n ω)
    let diff : Ω → H := fun ω => f (n + 1) ω - f n ω
    have hv_sm : StronglyMeasurable[ℱ n] v :=
      (continuous_sinhDir (le_of_lt hlam)).comp_stronglyMeasurable (hf.stronglyMeasurable n)
    have hv_bound : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ Real.sinh (lam * ((n : ℝ) * L)) := by
      filter_upwards [hbound n] with ω hω
      simp only [v, norm_sinhDir (le_of_lt hlam)]
      exact Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hω (le_of_lt hlam))
    have hdiff_int : Integrable diff μ := (hf.integrable (n + 1)).sub (hf.integrable n)
    have hinner_int : Integrable (fun ω => innerSL ℝ (v ω) (diff ω)) μ :=
      (innerSL ℝ).integrable_of_bilin_of_bdd_left (Real.sinh (lam * ((n : ℝ) * L)))
        (hv_sm.mono (ℱ.le n)).aestronglyMeasurable hv_bound hdiff_int
    have hinner_zero : ∫ ω in A, ⟪v ω, diff ω⟫ ∂μ = 0 := by
      have hpull : μ[fun ω => innerSL ℝ (v ω) (diff ω) | ℱ n] =ᵐ[μ]
          fun ω => innerSL ℝ (v ω) (μ[diff | ℱ n] ω) :=
        condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) (ℱ.le n) hv_sm hdiff_int
          (Real.sinh (lam * ((n : ℝ) * L))) hv_bound
      have hce_diff : μ[diff | ℱ n] =ᵐ[μ] 0 := by
        have h1 : μ[diff | ℱ n] =ᵐ[μ] μ[f (n + 1) | ℱ n] - μ[f n | ℱ n] :=
          condExp_sub (hf.integrable (n + 1)) (hf.integrable n) (ℱ n)
        have h2 : μ[f (n + 1) | ℱ n] =ᵐ[μ] f n := hf.condExp_ae_eq (Nat.le_succ n)
        have h3 : μ[f n | ℱ n] = f n :=
          condExp_of_stronglyMeasurable (ℱ.le n) (hf.stronglyMeasurable n) (hf.integrable n)
        filter_upwards [h1, h2] with ω hω1 hω2
        simp [hω1, hω2, h3]
      have hce_zero : μ[fun ω => innerSL ℝ (v ω) (diff ω) | ℱ n] =ᵐ[μ] 0 := by
        filter_upwards [hpull, hce_diff] with ω h1 h2
        rw [h1]
        have h2' : μ[diff | ℱ n] ω = 0 := h2
        rw [h2', map_zero]
        rfl
      have hset := setIntegral_condExp (ℱ.le n) hinner_int hA
      have hzero : ∫ ω in A, (μ[fun ω => innerSL ℝ (v ω) (diff ω) | ℱ n]) ω ∂μ = 0 := by
        rw [setIntegral_congr_ae (ℱ.le n A hA) (by filter_upwards [hce_zero] with ω hω _ using hω)]
        simp
      have heq : (fun ω => ⟪v ω, diff ω⟫) = fun ω => innerSL ℝ (v ω) (diff ω) := rfl
      rw [heq]
      exact hset.symm.trans hzero
    have hcosh_int : ∀ k, Integrable (fun ω => Real.cosh (lam * ‖f k ω‖)) μ := by
      intro k
      have heq : (fun ω => Real.cosh (lam * ‖f k ω‖)) =
          fun ω => Real.exp (lam ^ 2 * L ^ 2 * (k : ℝ) / 2) * M k ω := by
        funext ω
        simp only [M]
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [heq]
      exact (hM_int k).const_mul _
    have hineq_ae : ∀ᵐ ω ∂μ,
        Real.cosh (lam * ‖f (n + 1) ω‖) ≤
          Real.cosh (lam * L) * Real.cosh (lam * ‖f n ω‖) +
            (Real.sinh (lam * L) / L) * ⟪v ω, diff ω⟫ := by
      filter_upwards [hinc n] with ω hω
      have h := cosh_hilbert_ineq hlam hL (f n ω) (diff ω) hω
      simpa only [diff, add_sub_cancel] using h
    have hinner_int' : Integrable (fun ω => ⟪v ω, diff ω⟫) μ := hinner_int
    have hrhs_int : Integrable (fun ω =>
        Real.cosh (lam * L) * Real.cosh (lam * ‖f n ω‖) +
          (Real.sinh (lam * L) / L) * ⟪v ω, diff ω⟫) μ :=
      ((hcosh_int n).const_mul _).add (hinner_int'.const_mul _)
    have hint_le : ∫ ω in A, Real.cosh (lam * ‖f (n + 1) ω‖) ∂μ ≤
        Real.cosh (lam * L) * ∫ ω in A, Real.cosh (lam * ‖f n ω‖) ∂μ := by
      have h1 := setIntegral_mono_ae (s := A) (hcosh_int (n + 1)).integrableOn hrhs_int.integrableOn hineq_ae
      rw [integral_add ((hcosh_int n).const_mul _).integrableOn
            (hinner_int'.const_mul _).integrableOn,
          integral_const_mul, integral_const_mul, hinner_zero, mul_zero, add_zero] at h1
      exact h1
    have hexp_eq : c_n * Real.cosh (lam * L) ≤ Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2)) := by
      have hcosh_le : Real.cosh (lam * L) ≤ Real.exp ((lam * L) ^ 2 / 2) :=
        cosh_le_exp_half_sq (le_of_lt (mul_pos hlam hL))
      calc
        c_n * Real.cosh (lam * L) ≤ c_n * Real.exp ((lam * L) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hcosh_le (le_of_lt hc_n_pos)
        _ = Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2)) := by
          simp only [c_n, ← Real.exp_add]
          congr 1; push_cast; ring
    have hA_nn : 0 ≤ ∫ ω in A, Real.cosh (lam * ‖f n ω‖) ∂μ :=
      setIntegral_nonneg (ℱ.le n A hA) (fun ω _ => le_of_lt (Real.cosh_pos _))
    have hM_mul : ∀ k, ∫ ω in A, M k ω ∂μ =
        Real.exp (-(lam ^ 2 * L ^ 2 * (k : ℝ) / 2)) * ∫ ω in A, Real.cosh (lam * ‖f k ω‖) ∂μ := by
      intro k
      simp only [M, mul_comm (Real.cosh _)]
      exact integral_const_mul _ _
    rw [hM_mul (n + 1), hM_mul n]
    calc
      c_n * ∫ ω in A, Real.cosh (lam * ‖f (n + 1) ω‖) ∂μ
        ≤ c_n * (Real.cosh (lam * L) * ∫ ω in A, Real.cosh (lam * ‖f n ω‖) ∂μ) :=
          mul_le_mul_of_nonneg_left hint_le (le_of_lt hc_n_pos)
      _ = (c_n * Real.cosh (lam * L)) * ∫ ω in A, Real.cosh (lam * ‖f n ω‖) ∂μ := by ring
      _ ≤ Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2)) * ∫ ω in A, Real.cosh (lam * ‖f n ω‖) ∂μ :=
          mul_le_mul_of_nonneg_right hexp_eq hA_nn
  have hM0_int : ∫ ω, M 0 ω ∂μ = 1 := by
    have hM0_ae : M 0 =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [hf0] with ω hω
      simp [M, hω]
    rw [integral_congr_ae hM0_ae, integral_const]
    simp
  have hville := ville_infinite hM_sm hM_nonneg hM_int hM_step hα
  rwa [hM0_int] at hville

lemma half_exp_le_cosh (x : ℝ) : (1 / 2 : ℝ) * Real.exp x ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

lemma infinite_tail_bound
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → H} {L : ℝ}
    (hL : 0 < L)
    (hf : Martingale f ℱ μ)
    (hf0 : ∀ᵐ ω ∂μ, f 0 ω = 0)
    (hinc : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L)
    {N : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    μ {ω | ∃ n ≥ N, ε ≤ ‖f n ω‖ / (n : ℝ)} ≤
      ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))) := by
  let lam : ℝ := ε / L ^ 2
  have hlam : 0 < lam := div_pos hε (sq_pos_of_pos hL)
  let α : ℝ := (1 / 2 : ℝ) * Real.exp ((N : ℝ) * ε ^ 2 / (2 * L ^ 2))
  have hα : 0 < α := mul_pos (by norm_num) (Real.exp_pos _)
  have hsub : {ω | ∃ n ≥ N, ε ≤ ‖f n ω‖ / (n : ℝ)} ⊆
      {ω | ∃ n : ℕ, α ≤ Real.cosh (lam * ‖f n ω‖) *
        Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2))} := by
    rintro ω ⟨n, hnN, hnε⟩
    refine ⟨n, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hnN))
    have hfn : (n : ℝ) * ε ≤ ‖f n ω‖ := by
      rwa [le_div_iff₀ hn_pos, mul_comm] at hnε
    have h1 : (n : ℝ) * ε ^ 2 / L ^ 2 ≤ lam * ‖f n ω‖ := by
      have := mul_le_mul_of_nonneg_left hfn (le_of_lt hlam)
      calc
        (n : ℝ) * ε ^ 2 / L ^ 2 = lam * ((n : ℝ) * ε) := by simp only [lam]; ring
        _ ≤ lam * ‖f n ω‖ := this
    have hexp_simpl :
        (n : ℝ) * ε ^ 2 / L ^ 2 + -(lam ^ 2 * L ^ 2 * (n : ℝ) / 2) =
          (n : ℝ) * ε ^ 2 / (2 * L ^ 2) := by
      simp only [lam]
      have hL0 : L ≠ 0 := ne_of_gt hL
      field_simp [hL0]; ring
    have hNn : (N : ℝ) * ε ^ 2 / (2 * L ^ 2) ≤ (n : ℝ) * ε ^ 2 / (2 * L ^ 2) := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (sq_nonneg ε)) (by positivity)
    calc
      α = (1 / 2 : ℝ) * Real.exp ((N : ℝ) * ε ^ 2 / (2 * L ^ 2)) := rfl
      _ ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) * ε ^ 2 / (2 * L ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNn) (by norm_num)
      _ = (1 / 2 : ℝ) * Real.exp ((n : ℝ) * ε ^ 2 / L ^ 2) *
          Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2)) := by
        rw [mul_assoc, ← Real.exp_add, hexp_simpl]
      _ ≤ (1 / 2 : ℝ) * Real.exp (lam * ‖f n ω‖) *
          Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
      _ ≤ Real.cosh (lam * ‖f n ω‖) * Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (half_exp_le_cosh _) (le_of_lt (Real.exp_pos _))
  have hville := pinelis_supermartingale_ville hL hlam hα hf hf0 hinc
  have hrhs : 1 / α = 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2)) := by
    simp only [α]
    have hexp : (Real.exp ((N : ℝ) * ε ^ 2 / (2 * L ^ 2)))⁻¹ =
        Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2)) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [one_div, mul_inv, hexp]
    ring
  rw [hrhs] at hville
  exact le_trans (measure_mono hsub) hville

lemma finite_horizon_bound
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → H} {L : ℝ}
    (hL : 0 < L)
    (hf : Martingale f ℱ μ)
    (hf0 : ∀ᵐ ω ∂μ, f 0 ω = 0)
    (hinc : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L)
    {N : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    μ {ω | ∃ n ≤ N, ε ≤ ‖f n ω‖} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * (N : ℝ) * L ^ 2))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  let lam : ℝ := ε / ((N : ℝ) * L ^ 2)
  have hlam : 0 < lam := div_pos hε (mul_pos hN_pos (sq_pos_of_pos hL))
  let α : ℝ := (1 / 2 : ℝ) * Real.exp (ε ^ 2 / (2 * (N : ℝ) * L ^ 2))
  have hα : 0 < α := mul_pos (by norm_num) (Real.exp_pos _)
  have hsub : {ω | ∃ n ≤ N, ε ≤ ‖f n ω‖} ⊆
      {ω | ∃ n : ℕ, α ≤ Real.cosh (lam * ‖f n ω‖) *
        Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2))} := by
    rintro ω ⟨n, hnN, hnε⟩
    refine ⟨n, ?_⟩
    have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
    have h1 : lam * ε ≤ lam * ‖f n ω‖ := mul_le_mul_of_nonneg_left hnε (le_of_lt hlam)
    have h2 : -(lam ^ 2 * L ^ 2 * (N : ℝ) / 2) ≤ -(lam ^ 2 * L ^ 2 * (n : ℝ) / 2) := by
      have : lam ^ 2 * L ^ 2 * (n : ℝ) / 2 ≤ lam ^ 2 * L ^ 2 * (N : ℝ) / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn_le (by positivity)) (by norm_num)
      linarith
    have hexp_eq :
        lam * ε + -(lam ^ 2 * L ^ 2 * (N : ℝ) / 2) = ε ^ 2 / (2 * (N : ℝ) * L ^ 2) := by
      simp only [lam]
      have hL0 : L ≠ 0 := ne_of_gt hL
      have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      field_simp [hL0, hN0]; ring
    calc
      α = (1 / 2 : ℝ) * Real.exp (lam * ε) * Real.exp (-(lam ^ 2 * L ^ 2 * (N : ℝ) / 2)) := by
        rw [mul_assoc, ← Real.exp_add, hexp_eq]
      _ ≤ (1 / 2 : ℝ) * Real.exp (lam * ‖f n ω‖) *
          Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2)) := by
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr h2) (le_of_lt (Real.exp_pos _)) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
      _ ≤ Real.cosh (lam * ‖f n ω‖) * Real.exp (-(lam ^ 2 * L ^ 2 * (n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (half_exp_le_cosh _) (le_of_lt (Real.exp_pos _))
  have hville := pinelis_supermartingale_ville hL hlam hα hf hf0 hinc
  have hrhs : 1 / α = 2 * Real.exp (-ε ^ 2 / (2 * (N : ℝ) * L ^ 2)) := by
    simp only [α]
    have hexp : (Real.exp (ε ^ 2 / (2 * (N : ℝ) * L ^ 2)))⁻¹ =
        Real.exp (-ε ^ 2 / (2 * (N : ℝ) * L ^ 2)) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [one_div, mul_inv, hexp]
    ring
  rw [hrhs] at hville
  exact le_trans (measure_mono hsub) hville

lemma survival_bound
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → H} {L : ℝ}
    (hL : 0 < L)
    (hf : Martingale f ℱ μ)
    (hf0 : ∀ᵐ ω ∂μ, f 0 ω = 0)
    (hinc : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L)
    {N : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))) ≤
      μ {ω | ∀ n ≥ N, ‖f n ω‖ / (n : ℝ) < ε} := by
  let S : Set Ω := {ω | ∃ n ≥ N, ε ≤ ‖f n ω‖ / (n : ℝ)}
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋃ n ≥ N, {ω | ε ≤ ‖f n ω‖ / (n : ℝ)} := by
      ext ω; simp [S]
    rw [hEq]
    refine MeasurableSet.biUnion (Set.to_countable _) (fun n _ => ?_)
    have hm : Measurable (fun ω => ‖f n ω‖ / (n : ℝ)) :=
      (((hf.stronglyMeasurable n).mono (ℱ.le n)).norm.measurable).div_const _
    exact hm measurableSet_Ici
  have hcompl : {ω | ∀ n ≥ N, ‖f n ω‖ / (n : ℝ) < ε} = Sᶜ := by
    ext ω
    simp [S]
  rw [hcompl, prob_compl_eq_one_sub hS_meas]
  have htail := infinite_tail_bound hL hf hf0 hinc hN hε
  calc
    ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2)))
      = ENNReal.ofReal 1 - ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))) :=
        ENNReal.ofReal_sub 1 (by positivity)
    _ = 1 - ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))) := by simp
    _ ≤ 1 - μ S := tsub_le_tsub_left htail 1

end Mo332756Proof

theorem OMA.solution : type_of% @OMA.S_mo_332756.main := by
  intro Ω H mΩ μ _ _ _ _ ℱ f L hL hf hf0 hinc N ε hN hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Mo332756Proof.infinite_tail_bound hL hf hf0 hinc hN hε
  · exact Mo332756Proof.survival_bound hL hf hf0 hinc hN hε
  · have h1 := Mo332756Proof.survival_bound hL hf hf0 hinc hN zero_lt_one
    simp only [one_pow, mul_one] at h1
    refine le_trans h1 (measure_mono ?_)
    intro ω hω n hn
    exact le_of_lt (hω n hn)
  · exact Mo332756Proof.finite_horizon_bound hL hf hf0 hinc hN hε
