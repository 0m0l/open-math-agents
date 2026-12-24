import OMAStatements.S_three_orbital_density_current_representability
import Mathlib

/-!
Three orbitals reproduce every admissible density and velocity field.

1. `PA.gauge_exists`: `v = grad a + (B0, B1, 0)` with `B0, B1` and their derivatives decaying like `(1 + s^2)^(-(1+d)/2)`.
2. With fast phases `n * tau (x i)`, perturbed by a parameter `z` in `C^3`, the occupations are explicit, nearly `1/3`, and
   the current identity holds exactly for every `z`.
3. The three overlaps tend to means over a torus as `n` grows (`PB.equidist`), whose linear part is invertible
   (`PC.torus_contract`), so a contraction gives a `z` with all overlaps zero (`PD.fixed_point`).
4. `PE.assemble`: the resulting orbitals have all the required properties.
-/

open MeasureTheory

namespace Orb

open OMA.S_three_orbital_density_current_representability

/-! ### Part 2: the construction -/

/-- The decay profile. -/
noncomputable def f (δ s : ℝ) : ℝ := (1 + s ^ 2) ^ (-(1 + δ) / 2)

/-- Its primitive. -/
noncomputable def tau (δ s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, f δ t

/-- The fast phases `θᵢ = n τ(xᵢ)`. -/
noncomputable def th (δ : ℝ) (n : ℕ) (i : Fin 3) (x : E) : ℝ := n * tau δ (x i)

/-- `b` and `c` as functions of the two angles `p, q` and the parameter `z ∈ ℂ³`. -/
noncomputable def bA (z : Fin 3 → ℂ) (p q : ℝ) : ℝ :=
  p + (z 0 * Complex.exp (-Complex.I * p)).re + (z 2 * Complex.exp (-Complex.I * (p - q))).re
noncomputable def cA (z : Fin 3 → ℂ) (q : ℝ) : ℝ := q + (z 1 * Complex.exp (-Complex.I * q)).re

noncomputable def bb (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) : ℝ := bA z (th δ n 0 x) (th δ n 1 x)
noncomputable def cc (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) : ℝ := cA z (th δ n 1 x)

/-- Output of the gauge step (part A): `v - ∇a₀ = (B₀, B₁, 0)` with decay. -/
structure Gauge (v : E → E) (δ : ℝ) (a₀ B₀ B₁ : E → ℝ) (K : ℝ) : Prop where
  ha : ContDiff ℝ 1 a₀
  hB₀ : ContDiff ℝ 1 B₀
  hB₁ : ContDiff ℝ 1 B₁
  eq₀ : ∀ x, v x 0 = pd 0 a₀ x + B₀ x
  eq₁ : ∀ x, v x 1 = pd 1 a₀ x + B₁ x
  eq₂ : ∀ x, v x 2 = pd 2 a₀ x
  bd₀ : ∀ x, |B₀ x| ≤ K * f δ (x 0)
  bd₁ : ∀ x, |B₁ x| ≤ K * f δ (x 1)
  dbd₀ : ∀ x i, |pd i B₀ x| ≤ K * f δ (x 0)
  dbd₁ : ∀ x i, |pd i B₁ x| ≤ K * f δ (x 1)

/-- `β₁ ∇b + β₂ ∇c = (B₀, B₁, 0)`. -/
noncomputable def be1 (δ : ℝ) (n : ℕ) (B₀ : E → ℝ) (z : Fin 3 → ℂ) (x : E) : ℝ := B₀ x / pd 0 (bb δ n z) x
noncomputable def be2 (δ : ℝ) (n : ℕ) (B₀ B₁ : E → ℝ) (z : Fin 3 → ℂ) (x : E) : ℝ :=
  (B₁ x - be1 δ n B₀ z x * pd 1 (bb δ n z) x) / pd 1 (cc δ n z) x

/-- The constants making every orbital normalised. -/
noncomputable def ka1 (ρ : E → ℝ) (δ : ℝ) (n : ℕ) (B₀ : E → ℝ) (z : Fin 3 → ℂ) : ℝ :=
  1 / 3 - (1 / 3) * ∫ x, ρ x * be1 δ n B₀ z x
noncomputable def ka2 (ρ : E → ℝ) (δ : ℝ) (n : ℕ) (B₀ B₁ : E → ℝ) (z : Fin 3 → ℂ) : ℝ :=
  1 / 3 - (1 / 3) * ∫ x, ρ x * be2 δ n B₀ B₁ z x

/-- The occupation functions `η₁, η₂, η₃`. -/
noncomputable def et (ρ : E → ℝ) (δ : ℝ) (n : ℕ) (B₀ B₁ : E → ℝ) (z : Fin 3 → ℂ) : Fin 3 → E → ℝ :=
  ![fun x => ka1 ρ δ n B₀ z + be1 δ n B₀ z x,
    fun x => ka2 ρ δ n B₀ B₁ z + be2 δ n B₀ B₁ z x,
    fun x => 1 - (ka1 ρ δ n B₀ z + be1 δ n B₀ z x) - (ka2 ρ δ n B₀ B₁ z + be2 δ n B₀ B₁ z x)]

/-- The phases `χ₁ = a + b, χ₂ = a + c, χ₃ = a` with `a = a₀ - κ₁ b - κ₂ c`. -/
noncomputable def ch (ρ : E → ℝ) (δ : ℝ) (n : ℕ) (a₀ B₀ B₁ : E → ℝ) (z : Fin 3 → ℂ) : Fin 3 → E → ℝ :=
  let a := fun x => a₀ x - ka1 ρ δ n B₀ z * bb δ n z x - ka2 ρ δ n B₀ B₁ z * cc δ n z x
  ![fun x => a x + bb δ n z x, fun x => a x + cc δ n z x, a]

/-- The three overlaps, in the order `(1,3), (2,3), (1,2)`. -/
noncomputable def ov (ρ : E → ℝ) (δ : ℝ) (n : ℕ) (B₀ B₁ : E → ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let e := et ρ δ n B₀ B₁ z
  ![∫ x, ((ρ x * √(e 0 x * e 2 x) : ℝ) : ℂ) * Complex.exp (Complex.I * (bb δ n z x : ℝ)),
    ∫ x, ((ρ x * √(e 1 x * e 2 x) : ℝ) : ℂ) * Complex.exp (Complex.I * (cc δ n z x : ℝ)),
    ∫ x, ((ρ x * √(e 0 x * e 1 x) : ℝ) : ℂ) * Complex.exp (Complex.I * ((bb δ n z x - cc δ n z x : ℝ)))]

/-- The mean of a function over the torus `[0, 2π]²`. -/
noncomputable def mean (F : ℝ → ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) ^ 2 : ℝ) * ∫ p in (0 : ℝ)..(2 * Real.pi), ∫ q in (0 : ℝ)..(2 * Real.pi), F p q

/-- The limiting overlaps as `n → ∞`. -/
noncomputable def GG (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![mean fun p q => Complex.exp (Complex.I * (bA z p q : ℝ)),
    mean fun _ q => Complex.exp (Complex.I * (cA z q : ℝ)),
    mean fun p q => Complex.exp (Complex.I * ((bA z p q - cA z q : ℝ)))]

/-- The radius of the ball of parameters. -/
noncomputable def rr : ℝ := 1 / 100

namespace PA

open MeasureTheory Set

/-! Parametric integrals -/

lemma param_hasFDeriv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    (G : H × ℝ → ℝ) (hG : ContDiff ℝ 1 G) (a b : ℝ) (y₀ : H) :
    HasFDerivAt (fun y => ∫ u in a..b, G (y, u))
      (∫ u in a..b, (fderiv ℝ G (y₀, u)).comp (ContinuousLinearMap.inl ℝ H ℝ)) y₀ := by
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hD : Continuous fun p : H × ℝ => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ H ℝ) :=
    hd.clm_comp continuous_const
  have hc : IsCompact (Metric.closedBall y₀ 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall y₀ 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hD.continuousOn
  have hGc : ∀ y : H, Continuous fun u : ℝ => G (y, u) := fun y =>
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y u => G (y, u))
    (F' := fun y u => (fderiv ℝ G (y, u)).comp (ContinuousLinearMap.inl ℝ H ℝ))
    (bound := fun _ => M) (Metric.closedBall_mem_nhds y₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun y => (hGc y).aestronglyMeasurable
  · exact (hGc y₀).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u hu y hy => ?_
    exact hM (y, u) ⟨hy, uIoc_subset_uIcc hu⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun u _ y _ => ?_
    exact ((hG.differentiable one_ne_zero) (y, u)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y u)

lemma param_contDiff {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    (G : H × ℝ → ℝ) (hG : ContDiff ℝ 1 G) (a b : ℝ) :
    ContDiff ℝ 1 (fun y => ∫ u in a..b, G (y, u)) := by
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hD : Continuous fun p : H × ℝ => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ H ℝ) :=
    hd.clm_comp continuous_const
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (param_hasFDeriv G hG a b y).differentiableAt, ?_⟩
  have e : fderiv ℝ (fun y => ∫ u in a..b, G (y, u))
      = fun y => ∫ u in a..b, (fderiv ℝ G (y, u)).comp (ContinuousLinearMap.inl ℝ H ℝ) :=
    funext fun y => (param_hasFDeriv G hG a b y).fderiv
  rw [e]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y u => (fderiv ℝ G (y, u)).comp (ContinuousLinearMap.inl ℝ H ℝ)) hD a b

/-! The operator `T k` -/

/-- Integral in the `k`-th variable from `0` to `x k`. -/
noncomputable def T (k : Fin 3) (h : E → ℝ) (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..(x k), h (Function.update x k t)

lemma update_eq (x : E) (k : Fin 3) (s : ℝ) :
    Function.update x k s = x + (s - x k) • (Pi.single k 1 : E) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

lemma contDiff_T (k : Fin 3) (h : E → ℝ) (hh : ContDiff ℝ 1 h) : ContDiff ℝ 1 (T k h) := by
  have e : T k h = fun x => x k * ∫ u in (0 : ℝ)..1, h (Function.update x k (x k * u)) := by
    funext x
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun t => h (Function.update x k t)) (x k)
    rw [mul_zero, mul_one] at this
    exact this.symm
  rw [e]
  have hG : ContDiff ℝ 1 (fun p : E × ℝ => h (Function.update p.1 k (p.1 k * p.2))) := by
    have : (fun p : E × ℝ => h (Function.update p.1 k (p.1 k * p.2)))
        = fun p : E × ℝ => h (p.1 + (p.1 k * p.2 - p.1 k) • (Pi.single k 1 : E)) := by
      funext p; rw [update_eq]
    rw [this]
    have hk : ContDiff ℝ 1 fun p : E × ℝ => p.1 k := (contDiff_apply ℝ ℝ k).comp contDiff_fst
    exact hh.comp (contDiff_fst.add (((hk.mul contDiff_snd).sub hk).smul contDiff_const))
  exact (contDiff_apply ℝ ℝ k).mul (param_contDiff _ hG 0 1)

lemma pd_eq_line (f₀ : E → ℝ) (x : E) (i : Fin 3) (d : ℝ)
    (hf : DifferentiableAt ℝ f₀ x)
    (hd : HasDerivAt (fun τ : ℝ => f₀ (x + τ • (Pi.single i 1 : E))) d 0) :
    pd i f₀ x = d := by
  have h1 : HasLineDerivAt ℝ f₀ (fderiv ℝ f₀ x (Pi.single i 1)) x (Pi.single i 1) :=
    hf.hasFDerivAt.hasLineDerivAt _
  exact HasDerivAt.unique h1 hd

lemma pd_T_self (k : Fin 3) (h : E → ℝ) (hh : ContDiff ℝ 1 h) (x : E) : pd k (T k h) x = h x := by
  refine pd_eq_line _ _ _ _ ((contDiff_T k h hh).differentiable one_ne_zero x) ?_
  have hc : Continuous fun t : ℝ => h (Function.update x k t) :=
    hh.continuous.comp (continuous_const.update k continuous_id)
  have e : (fun τ : ℝ => T k h (x + τ • (Pi.single k 1 : E)))
      = fun τ => ∫ t in (0 : ℝ)..(x k + τ), h (Function.update x k t) := by
    funext τ
    have h1 : (x + τ • (Pi.single k 1 : E)) k = x k + τ := by simp
    have h2 : ∀ t, Function.update (x + τ • (Pi.single k 1 : E)) k t = Function.update x k t := by
      intro t
      ext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    simp only [T, h1, h2]
  rw [e]
  have h3 : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, h (Function.update x k t))
      (h (Function.update x k (x k))) (x k + 0) := by
    rw [add_zero]
    exact hc.integral_hasStrictDerivAt 0 (x k) |>.hasDerivAt
  rw [Function.update_eq_self] at h3
  exact HasDerivAt.comp_const_add (x k) 0 h3

lemma contDiff_pd (i : Fin 3) (h : E → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i h) :=
  (hh.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const

lemma pd_T_ne (i k : Fin 3) (hik : i ≠ k) (h : E → ℝ) (hh : ContDiff ℝ 1 h) (x : E) :
    pd i (T k h) x = T k (pd i h) x := by
  refine pd_eq_line _ _ _ _ ((contDiff_T k h hh).differentiable one_ne_zero x) ?_
  have hu : ContDiff ℝ 1 fun t : ℝ => Function.update x k t := by
    have : (fun t : ℝ => Function.update x k t)
        = fun t => x + (t - x k) • (Pi.single k 1 : E) := funext fun t => update_eq x k t
    rw [this]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hG : ContDiff ℝ 1
      (fun p : ℝ × ℝ => h (Function.update x k p.2 + p.1 • (Pi.single i 1 : E))) :=
    hh.comp ((hu.comp contDiff_snd).add (contDiff_fst.smul contDiff_const))
  have e : (fun τ : ℝ => T k h (x + τ • (Pi.single i 1 : E)))
      = fun τ => ∫ t in (0 : ℝ)..(x k), h (Function.update x k t + τ • (Pi.single i 1 : E)) := by
    funext τ
    have h1 : (x + τ • (Pi.single i 1 : E)) k = x k := by simp [Ne.symm hik]
    have h2 : ∀ t, Function.update (x + τ • (Pi.single i 1 : E)) k t
        = Function.update x k t + τ • (Pi.single i 1 : E) := by
      intro t
      ext j
      by_cases hj : j = k
      · subst hj; simp [Ne.symm hik]
      · simp [hj]
    simp only [T, h1, h2]
  rw [e]
  have key := param_hasFDeriv _ hG 0 (x k) (0 : ℝ)
  have key' := key.hasDerivAt
  have hint : IntervalIntegrable (fun u => (fderiv ℝ
      (fun p : ℝ × ℝ => h (Function.update x k p.2 + p.1 • (Pi.single i 1 : E))) (0, u)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) volume 0 (x k) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((hG.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply hint] at key'
  refine key'.congr_deriv ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h4 : HasDerivAt (fun τ : ℝ => h (Function.update x k t + τ • (Pi.single i 1 : E)))
      (pd i h (Function.update x k t)) 0 :=
    (hh.differentiable one_ne_zero (Function.update x k t)).hasFDerivAt.hasLineDerivAt _
  have h5 := (((hG.differentiable one_ne_zero) (0, t)).hasFDerivAt.comp (0 : ℝ)
    (hasFDerivAt_prodMk_left (0 : ℝ) t)).hasDerivAt
  exact h5.unique h4

/-! Restriction to `x k = 0` -/

noncomputable def R (k : Fin 3) (h : E → ℝ) (x : E) : ℝ := h (Function.update x k 0)

lemma contDiff_R (k : Fin 3) (h : E → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (R k h) := by
  have : R k h = fun x => h (x + (0 - x k) • (Pi.single k 1 : E)) := by
    funext x; simp only [R, update_eq]
  rw [this]
  exact hh.comp (contDiff_id.add
    ((contDiff_const.sub (contDiff_apply ℝ ℝ k)).smul contDiff_const))

lemma pd_R_self (k : Fin 3) (h : E → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E) :
    pd k (R k h) x = 0 := by
  refine pd_eq_line _ _ _ _ ((contDiff_R k h hh).differentiable (by simp) x) ?_
  have e : (fun τ : ℝ => R k h (x + τ • (Pi.single k 1 : E))) = fun _ => R k h x := by
    funext τ
    unfold R
    congr 1
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [e]
  exact hasDerivAt_const _ _

lemma pd_R_ne (i k : Fin 3) (hik : i ≠ k) (h : E → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E) :
    pd i (R k h) x = R k (pd i h) x := by
  refine pd_eq_line _ _ _ _ ((contDiff_R k h hh).differentiable (by simp) x) ?_
  have e : (fun τ : ℝ => R k h (x + τ • (Pi.single i 1 : E)))
      = fun τ => h (Function.update x k 0 + τ • (Pi.single i 1 : E)) := by
    funext τ
    unfold R
    congr 1
    ext j
    by_cases hj : j = k
    · subst hj; simp [Ne.symm hik]
    · simp [hj]
  rw [e]
  exact (hh.differentiable (by simp) (Function.update x k 0)).hasFDerivAt.hasLineDerivAt _

/-- Fundamental theorem of calculus in the `k`-th variable. -/
lemma ftc_T (k : Fin 3) (h : E → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E) :
    T k (pd k h) x = h x - R k h x := by
  have hu : ∀ t : ℝ, HasDerivAt (fun s => h (Function.update x k s))
      (pd k h (Function.update x k t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Function.update x k s) (Pi.single k 1 : E) t :=
      hasDerivAt_update x k t
    exact (hh.differentiable (by simp) (Function.update x k t)).hasFDerivAt.comp_hasDerivAt t h1
  have hc : Continuous fun t : ℝ => pd k h (Function.update x k t) :=
    (contDiff_pd k h hh).continuous.comp (continuous_const.update k continuous_id)
  unfold T R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hu t) (hc.intervalIntegrable _ _),
    Function.update_eq_self]

/-! The decay profile -/

lemma f_pos (δ s : ℝ) : 0 < f δ s := by
  unfold f; positivity

lemma f_le_one (δ s : ℝ) (hδ : 0 < δ) : f δ s ≤ 1 := by
  unfold f
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)

lemma f_integrable (δ : ℝ) (hδ : 0 < δ) : Integrable (f δ) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 1 + δ) (by simp [hδ])
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [f, Real.norm_eq_abs, sq_abs]

/-- The integral bound: if `|h|` is at most `A f(t)` along the line, then `|T k h| ≤ A ∫ f`. -/
lemma abs_T_le (δ : ℝ) (hδ : 0 < δ) (k : Fin 3) (h : E → ℝ) (x : E) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ t, |h (Function.update x k t)| ≤ A * f δ t) :
    |T k h x| ≤ A * ∫ t, f δ t := by
  have hi : Integrable fun t => A * f δ t := (f_integrable δ hδ).const_mul A
  have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume)
    (a := 0) (b := x k) (f := fun t => h (Function.update x k t))
  have h2 : (∫ t in uIoc 0 (x k), ‖h (Function.update x k t)‖)
      ≤ ∫ t in uIoc 0 (x k), A * f δ t := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
      hi.integrableOn (Filter.Eventually.of_forall fun t => ?_)
    simpa only [Real.norm_eq_abs] using hb t
  have h3 : (∫ t in uIoc 0 (x k), A * f δ t) ≤ ∫ t, A * f δ t :=
    setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun t => mul_nonneg hA (f_pos δ t).le)
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact le_trans h1 (le_trans h2 h3)

/-! The gauge step -/

theorem gauge_exists {ρ : E → ℝ} {v : E → E} (h : Admissible ρ v) :
    ∃ δ > 0, ∃ (a₀ B₀ B₁ : E → ℝ) (K : ℝ), Gauge v δ a₀ B₀ B₁ K := by
  obtain ⟨δ, hδ, C, hC⟩ := h.decay
  have hv : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y => v y j) := fun j =>
    contDiff_pi.1 h.smooth_v j
  obtain ⟨v0, hv0⟩ : ∃ g : E → ℝ, g = fun y => v y 0 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ g : E → ℝ, g = fun y => v y 1 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ g : E → ℝ, g = fun y => v y 2 := ⟨_, rfl⟩
  have s0 : ContDiff ℝ (⊤ : ℕ∞) v0 := hv0 ▸ hv 0
  have s1 : ContDiff ℝ (⊤ : ℕ∞) v1 := hv1 ▸ hv 1
  have s2 : ContDiff ℝ (⊤ : ℕ∞) v2 := hv2 ▸ hv 2
  obtain ⟨w0, hw0⟩ : ∃ g : E → ℝ, g = fun y => curl v y 0 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ g : E → ℝ, g = fun y => curl v y 1 := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ g : E → ℝ, g = fun y => curl v y 2 := ⟨_, rfl⟩
  have e0 : w0 = fun x => pd 1 v2 x - pd 2 v1 x := by
    rw [hw0, hv1, hv2]; funext x; simp [curl]
  have e1 : w1 = fun x => pd 2 v0 x - pd 0 v2 x := by
    rw [hw1, hv0, hv2]; funext x; simp [curl]
  have e2 : w2 = fun x => pd 0 v1 x - pd 1 v0 x := by
    rw [hw2, hv0, hv1]; funext x; simp [curl]
  have t0 : ContDiff ℝ (⊤ : ℕ∞) w0 := by
    rw [e0]; exact (contDiff_pd 1 _ s2).sub (contDiff_pd 2 _ s1)
  have t1 : ContDiff ℝ (⊤ : ℕ∞) w1 := by
    rw [e1]; exact (contDiff_pd 2 _ s0).sub (contDiff_pd 0 _ s2)
  have t2 : ContDiff ℝ (⊤ : ℕ∞) w2 := by
    rw [e2]; exact (contDiff_pd 0 _ s1).sub (contDiff_pd 1 _ s0)
  have one : ∀ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ 1 g := fun g hg =>
    hg.of_le (by exact_mod_cast le_top)
  -- the bounds on the curl
  have hC0 : 0 ≤ C := by
    have h1 := le_trans (abs_nonneg _) (hC 0 0).1
    have h2 : 0 < ∏ m : Fin 3, (1 + ((0 : E) m) ^ 2) ^ (-(1 + δ) / 2) :=
      Finset.prod_pos fun m _ => f_pos δ _
    exact nonneg_of_mul_nonneg_left h1 h2
  have prod_le : ∀ (x : E) (k l : Fin 3), k ≠ l →
      C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2) ≤ C * f δ (x k) * f δ (x l) := by
    intro x k l hkl
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    change ∏ m, f δ (x m) ≤ f δ (x k) * f δ (x l)
    have hle : ∀ m, f δ (x m) ≤ 1 := fun m => f_le_one δ _ hδ
    have h0 : ∀ m, 0 ≤ f δ (x m) := fun m => (f_pos δ _).le
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) _
        (Finset.mem_erase.2 ⟨hkl.symm, Finset.mem_univ l⟩), ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (h0 k) (h0 l))
      (Finset.prod_le_one (fun m _ => h0 m) (fun m _ => hle m))
  -- a bound for a function dominated by the product
  have dom : ∀ g : E → ℝ, (∀ x, |g x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2)) →
      ∀ (x : E) (k l : Fin 3), k ≠ l → |g x| ≤ C * f δ (x k) * f δ (x l) :=
    fun g hg x k l hkl => le_trans (hg x) (prod_le x k l hkl)
  have dom1 : ∀ g : E → ℝ, (∀ x, |g x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2)) →
      ∀ (x : E) (k : Fin 3), |g x| ≤ C * f δ (x k) := by
    intro g hg x k
    obtain ⟨l, hl⟩ := exists_ne k
    exact le_trans (dom g hg x k l hl.symm)
      (mul_le_of_le_one_right (mul_nonneg hC0 (f_pos δ _).le) (f_le_one δ _ hδ))
  have domT : ∀ g : E → ℝ, (∀ x, |g x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2)) →
      ∀ (x : E) (k l : Fin 3), k ≠ l → |T l g x| ≤ C * f δ (x k) * ∫ t, f δ t := by
    intro g hg x k l hkl
    refine abs_T_le δ hδ l g x _ (mul_nonneg hC0 (f_pos δ _).le) fun t => ?_
    have := dom g hg (Function.update x l t) k l hkl
    rwa [Function.update_of_ne hkl, Function.update_self] at this
  have b0 : ∀ x, |w0 x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2) := by
    intro x; rw [hw0]; exact (hC x 0).1
  have b1 : ∀ x, |w1 x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2) := by
    intro x; rw [hw1]; exact (hC x 1).1
  have b2 : ∀ x, |w2 x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2) := by
    intro x; rw [hw2]; exact (hC x 2).1
  have d0 : ∀ i x, |pd i w0 x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2) := by
    intro i x; rw [hw0]; exact (hC x 0).2 i
  have d1 : ∀ i x, |pd i w1 x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2) := by
    intro i x; rw [hw1]; exact (hC x 1).2 i
  have d2 : ∀ i x, |pd i w2 x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2) := by
    intro i x; rw [hw2]; exact (hC x 2).2 i
  -- the potential and the remainders
  have r2v0 := contDiff_R 2 _ s0
  have r2v1 := contDiff_R 2 _ s1
  have r12v0 := contDiff_R 1 _ r2v0
  have r2w2 := contDiff_R 2 _ t2
  obtain ⟨a₀, ha₀⟩ : ∃ a : E → ℝ, a = fun x => T 1 (R 2 v1) x + T 0 (R 1 (R 2 v0)) x + T 2 v2 x :=
    ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ a : E → ℝ, a = fun x => T 2 w1 x - T 1 (R 2 w2) x := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ a : E → ℝ, a = fun x => -T 2 w0 x := ⟨_, rfl⟩
  have c1 : ContDiff ℝ 1 (T 1 (R 2 v1)) := contDiff_T _ _ (one _ r2v1)
  have c2 : ContDiff ℝ 1 (T 0 (R 1 (R 2 v0))) := contDiff_T _ _ (one _ r12v0)
  have c3 : ContDiff ℝ 1 (T 2 v2) := contDiff_T _ _ (one _ s2)
  have c4 : ContDiff ℝ 1 (T 2 w1) := contDiff_T _ _ (one _ t1)
  have c5 : ContDiff ℝ 1 (T 1 (R 2 w2)) := contDiff_T _ _ (one _ r2w2)
  have c6 : ContDiff ℝ 1 (T 2 w0) := contDiff_T _ _ (one _ t0)
  have pda : ∀ i x, pd i a₀ x
      = pd i (T 1 (R 2 v1)) x + pd i (T 0 (R 1 (R 2 v0))) x + pd i (T 2 v2) x := by
    intro i x
    have h1 := (c1.differentiable one_ne_zero x)
    have h2 := (c2.differentiable one_ne_zero x)
    have h3 := (c3.differentiable one_ne_zero x)
    rw [ha₀]
    unfold pd
    rw [fderiv_fun_add (h1.fun_add h2) h3, fderiv_fun_add h1 h2]
    rfl
  have T_zero : ∀ (k : Fin 3) (g : E → ℝ), (∀ x, g x = 0) → ∀ x, T k g x = 0 := by
    intro k g hg x
    simp [T, hg]
  have pdT : ∀ (i k : Fin 3), i ≠ k → ∀ (g : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → ∀ x,
      pd i (T k g) x = T k (pd i g) x :=
    fun i k hik g hg x => pd_T_ne i k hik g (one _ hg) x
  refine ⟨δ, hδ, a₀, B₀, B₁, 2 * C * ((∫ t, f δ t) + 1), ?_⟩
  have hI : 0 ≤ ∫ t, f δ t := integral_nonneg fun t => (f_pos δ t).le
  have K1 : ∀ s, C * f δ s * (∫ t, f δ t) ≤ 2 * C * ((∫ t, f δ t) + 1) * f δ s := by
    intro s
    nlinarith [mul_nonneg hC0 (f_pos δ s).le, mul_nonneg (mul_nonneg hC0 (f_pos δ s).le) hI]
  have K2 : ∀ s, C * f δ s ≤ 2 * C * ((∫ t, f δ t) + 1) * f δ s := by
    intro s
    nlinarith [mul_nonneg hC0 (f_pos δ s).le, mul_nonneg (mul_nonneg hC0 (f_pos δ s).le) hI]
  have K3 : ∀ s, C * f δ s * (∫ t, f δ t) + C * f δ s * (∫ t, f δ t)
      ≤ 2 * C * ((∫ t, f δ t) + 1) * f δ s := by
    intro s
    nlinarith [mul_nonneg hC0 (f_pos δ s).le]
  have K4 : ∀ s, C * f δ s + C * f δ s * (∫ t, f δ t)
      ≤ 2 * C * ((∫ t, f δ t) + 1) * f δ s := by
    intro s
    nlinarith [mul_nonneg hC0 (f_pos δ s).le, mul_nonneg (mul_nonneg hC0 (f_pos δ s).le) hI]
  have K5 : ∀ s, C * f δ s * (∫ t, f δ t) + C * f δ s
      ≤ 2 * C * ((∫ t, f δ t) + 1) * f δ s := by
    intro s; rw [add_comm]; exact K4 s
  -- the term with `R 2`
  have rT : ∀ g : E → ℝ, (∀ x, |g x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2)) →
      ∀ x, |T 1 (R 2 g) x| ≤ C * f δ (x 0) * ∫ t, f δ t := by
    intro g hg x
    refine abs_T_le δ hδ 1 (R 2 g) x _ (mul_nonneg hC0 (f_pos δ _).le) fun t => ?_
    have := dom g hg (Function.update (Function.update x 1 t) 2 0) 0 1 (by decide)
    rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self] at this
    exact this
  have rP : ∀ g : E → ℝ, (∀ x, |g x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2)) →
      ∀ x, |R 2 g x| ≤ C * f δ (x 0) := by
    intro g hg x
    have := dom1 g hg (Function.update x 2 0) 0
    rwa [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha₀]; exact (c1.add c2).add c3
  · rw [hB₀]; exact c4.sub c5
  · rw [hB₁]; exact c6.neg
  · intro x
    have q0 : v x 0 = v0 x := by rw [hv0]
    have a1 : pd 0 (T 1 (R 2 v1)) x = T 1 (R 2 (pd 0 v1)) x := by
      rw [pdT 0 1 (by decide) _ r2v1]
      congr 1
      funext y
      exact pd_R_ne 0 2 (by decide) v1 s1 y
    have a2 : pd 0 (T 0 (R 1 (R 2 v0))) x = R 1 (R 2 v0) x :=
      pd_T_self 0 _ (one _ r12v0) x
    have a3 : pd 0 (T 2 v2) x = T 2 (pd 0 v2) x := pdT 0 2 (by decide) _ s2 x
    have f1 : T 2 w1 x = v0 x - R 2 v0 x - T 2 (pd 0 v2) x := by
      rw [← ftc_T 2 v0 s0 x, e1]
      unfold T
      refine intervalIntegral.integral_sub ?_ ?_
      · exact ((contDiff_pd 2 _ s0).continuous.comp
          (continuous_const.update 2 continuous_id)).intervalIntegrable _ _
      · exact ((contDiff_pd 0 _ s2).continuous.comp
          (continuous_const.update 2 continuous_id)).intervalIntegrable _ _
    have f2 : T 1 (R 2 w2) x = T 1 (R 2 (pd 0 v1)) x - (R 2 v0 x - R 1 (R 2 v0) x) := by
      have g1 : T 1 (pd 1 (R 2 v0)) x = R 2 v0 x - R 1 (R 2 v0) x := ftc_T 1 _ r2v0 x
      have g2 : pd 1 (R 2 v0) = R 2 (pd 1 v0) :=
        funext fun y => pd_R_ne 1 2 (by decide) v0 s0 y
      rw [← g1, g2, e2]
      unfold T
      refine intervalIntegral.integral_sub ?_ ?_
      · exact ((contDiff_R 2 _ (contDiff_pd 0 _ s1)).continuous.comp
          (continuous_const.update 1 continuous_id)).intervalIntegrable _ _
      · exact ((contDiff_R 2 _ (contDiff_pd 1 _ s0)).continuous.comp
          (continuous_const.update 1 continuous_id)).intervalIntegrable _ _
    rw [q0, pda, a1, a2, a3, hB₀]
    simp only [f1, f2]
    ring
  · intro x
    have q1 : v x 1 = v1 x := by rw [hv1]
    have a1 : pd 1 (T 1 (R 2 v1)) x = R 2 v1 x := pd_T_self 1 _ (one _ r2v1) x
    have a2 : pd 1 (T 0 (R 1 (R 2 v0))) x = 0 := by
      rw [pdT 1 0 (by decide) _ r12v0]
      exact T_zero 0 _ (fun y => pd_R_self 1 _ r2v0 y) x
    have a3 : pd 1 (T 2 v2) x = T 2 (pd 1 v2) x := pdT 1 2 (by decide) _ s2 x
    have f1 : T 2 w0 x = T 2 (pd 1 v2) x - (v1 x - R 2 v1 x) := by
      rw [← ftc_T 2 v1 s1 x, e0]
      unfold T
      refine intervalIntegral.integral_sub ?_ ?_
      · exact ((contDiff_pd 1 _ s2).continuous.comp
          (continuous_const.update 2 continuous_id)).intervalIntegrable _ _
      · exact ((contDiff_pd 2 _ s1).continuous.comp
          (continuous_const.update 2 continuous_id)).intervalIntegrable _ _
    rw [q1, pda, a1, a2, a3, hB₁]
    simp only [f1]
    ring
  · intro x
    have q2 : v x 2 = v2 x := by rw [hv2]
    have a1 : pd 2 (T 1 (R 2 v1)) x = 0 := by
      rw [pdT 2 1 (by decide) _ r2v1]
      exact T_zero 1 _ (fun y => pd_R_self 2 _ s1 y) x
    have a2 : pd 2 (T 0 (R 1 (R 2 v0))) x = 0 := by
      rw [pdT 2 0 (by decide) _ r12v0]
      refine T_zero 0 _ (fun y => ?_) x
      rw [pd_R_ne 2 1 (by decide) _ r2v0]
      exact pd_R_self 2 _ s0 _
    have a3 : pd 2 (T 2 v2) x = v2 x := pd_T_self 2 _ (one _ s2) x
    rw [q2, pda, a1, a2, a3, zero_add, zero_add]
  · intro x
    rw [hB₀]
    exact le_trans (abs_sub _ _)
      (le_trans (add_le_add (domT w1 b1 x 0 2 (by decide)) (rT w2 b2 x)) (K3 _))
  · intro x
    rw [hB₁]
    simp only [abs_neg]
    exact le_trans (domT w0 b0 x 1 2 (by decide)) (K1 _)
  · intro x i
    have hsub : pd i B₀ x = pd i (T 2 w1) x - pd i (T 1 (R 2 w2)) x := by
      rw [hB₀]
      unfold pd
      rw [fderiv_fun_sub (c4.differentiable one_ne_zero x) (c5.differentiable one_ne_zero x)]
      rfl
    rw [hsub]
    refine le_trans (abs_sub _ _) ?_
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · have p1 : pd 0 (T 2 w1) x = T 2 (pd 0 w1) x := pdT 0 2 (by decide) _ t1 x
      have p2 : pd 0 (T 1 (R 2 w2)) x = T 1 (R 2 (pd 0 w2)) x := by
        rw [pdT 0 1 (by decide) _ r2w2]
        congr 1
        funext y
        exact pd_R_ne 0 2 (by decide) w2 t2 y
      rw [p1, p2]
      exact le_trans (add_le_add (domT _ (d1 0) x 0 2 (by decide)) (rT _ (d2 0) x)) (K3 _)
    · have p1 : pd 1 (T 2 w1) x = T 2 (pd 1 w1) x := pdT 1 2 (by decide) _ t1 x
      have p2 : pd 1 (T 1 (R 2 w2)) x = R 2 w2 x := pd_T_self 1 _ (one _ r2w2) x
      rw [p1, p2]
      exact le_trans (add_le_add (domT _ (d1 1) x 0 2 (by decide)) (rP w2 b2 x)) (K5 _)
    · have p1 : pd 2 (T 2 w1) x = w1 x := pd_T_self 2 _ (one _ t1) x
      have p2 : pd 2 (T 1 (R 2 w2)) x = 0 := by
        rw [pdT 2 1 (by decide) _ r2w2]
        exact T_zero 1 _ (fun y => pd_R_self 2 _ t2 y) x
      rw [p1, p2, abs_zero, add_zero]
      exact le_trans (dom1 w1 b1 x 0) (K2 _)
  · intro x i
    have hneg : pd i B₁ x = -pd i (T 2 w0) x := by
      rw [hB₁]
      unfold pd
      rw [fderiv_fun_neg]
      rfl
    rw [hneg, abs_neg]
    by_cases hi : i = 2
    · subst hi
      have p1 : pd 2 (T 2 w0) x = w0 x := pd_T_self 2 _ (one _ t0) x
      rw [p1]
      exact le_trans (dom1 w0 b0 x 1) (K2 _)
    · rw [pdT i 2 hi _ t0]
      exact le_trans (domT _ (d0 i) x 1 2 (by decide)) (K1 _)

end PA

namespace PB

open MeasureTheory Filter Topology

lemma f_pos (δ s : ℝ) : 0 < f δ s := Real.rpow_pos_of_pos (by positivity) _

lemma f_continuous (δ : ℝ) : Continuous (f δ) := by
  unfold f
  exact Continuous.rpow_const (by fun_prop) fun s => Or.inl (by positivity)

lemma tau_hasDerivAt (δ s : ℝ) : HasDerivAt (tau δ) (f δ s) s := by
  unfold tau
  exact ((f_continuous δ).integral_hasStrictDerivAt 0 s).hasDerivAt

lemma tau_strictMono (δ : ℝ) : StrictMono (tau δ) :=
  strictMono_of_hasDerivAt_pos (tau_hasDerivAt δ) (f_pos δ)

/-- The change of variables, as a map of `ℝ³`. -/
noncomputable def Phi (δ : ℝ) (x : E) : E := ![tau δ (x 0), tau δ (x 1), x 2]

noncomputable def Jac (δ : ℝ) (x : E) : E := ![f δ (x 0), f δ (x 1), 1]

noncomputable def DPhi (δ : ℝ) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.pi fun i => Jac δ x i • ContinuousLinearMap.proj i

lemma Phi_hasFDerivAt (δ : ℝ) (x : E) : HasFDerivAt (Phi δ) (DPhi δ x) x := by
  unfold DPhi
  rw [hasFDerivAt_pi']
  intro i
  have key : ∀ j : Fin 3, HasFDerivAt (fun y : E => tau δ (y j))
      (f δ (x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x := fun j =>
    HasDerivAt.comp_hasFDerivAt (h₂ := tau δ) (f := fun y : E => y j) x (tau_hasDerivAt δ (x j))
      (hasFDerivAt_apply j x)
  rw [ContinuousLinearMap.proj_pi]
  fin_cases i
  · simpa [Phi, Jac] using key 0
  · simpa [Phi, Jac] using key 1
  · simpa [Phi, Jac] using hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 x

lemma DPhi_det (δ : ℝ) (x : E) : |(DPhi δ x).det| = f δ (x 0) * f δ (x 1) := by
  have h : (DPhi δ x : E →ₗ[ℝ] E) = Matrix.toLin' (Matrix.diagonal (Jac δ x)) := by
    refine LinearMap.ext fun y => funext fun i => ?_
    simp [DPhi, Matrix.mulVec_diagonal]
  have h2 : (DPhi δ x).det = f δ (x 0) * f δ (x 1) := by
    rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]
    simp [Jac]
  rw [h2, abs_of_pos (mul_pos (f_pos _ _) (f_pos _ _))]

lemma Phi_injective (δ : ℝ) : Function.Injective (Phi δ) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [Phi] at h0 h1 h2
  funext i
  fin_cases i
  · exact (tau_strictMono δ).injective h0
  · exact (tau_strictMono δ).injective h1
  · exact h2

/-- The density in the new variables. -/
lemma exists_pushed (g : E → ℝ) (hg : Integrable g) (δ : ℝ) :
    ∃ G : E → ℝ, Integrable G ∧ ∀ H : E → ℂ, ∫ y, (G y : ℂ) * H y = ∫ x, (g x : ℂ) * H (Phi δ x) := by
  classical
  set G0 : E → ℝ := fun y => g (Function.invFun (Phi δ) y) /
    (f δ (Function.invFun (Phi δ) y 0) * f δ (Function.invFun (Phi δ) y 1)) with hG0
  have hcomp : ∀ x, G0 (Phi δ x) = g x / (f δ (x 0) * f δ (x 1)) := by
    intro x
    have := Function.leftInverse_invFun (Phi_injective δ) x
    simp only [hG0, this]
  have hD : ∀ x ∈ (Set.univ : Set E), HasFDerivWithinAt (Phi δ) (DPhi δ x) Set.univ x :=
    fun x _ => (Phi_hasFDerivAt δ x).hasFDerivWithinAt
  have hne : ∀ x : E, f δ (x 0) * f δ (x 1) ≠ 0 := fun x => (mul_pos (f_pos _ _) (f_pos _ _)).ne'
  have hint : IntegrableOn G0 (Phi δ '' Set.univ) := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ hD
      (Phi_injective δ).injOn]
    have : (fun x => |(DPhi δ x).det| • G0 (Phi δ x)) = g := by
      funext x
      rw [DPhi_det, hcomp, smul_eq_mul, mul_div_cancel₀ _ (hne x)]
    rw [this]
    exact hg.integrableOn
  have hmeas : MeasurableSet (Phi δ '' Set.univ) :=
    measurable_image_of_fderivWithin MeasurableSet.univ hD (Phi_injective δ).injOn
  refine ⟨(Phi δ '' Set.univ).indicator G0, hint.integrable_indicator hmeas, fun H => ?_⟩
  have e1 : (fun y => (((Phi δ '' Set.univ).indicator G0 y : ℝ) : ℂ) * H y)
      = (Phi δ '' Set.univ).indicator (fun y => (G0 y : ℂ) * H y) := by
    funext y
    by_cases hy : y ∈ Phi δ '' Set.univ
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      simp
  rw [e1, integral_indicator hmeas, integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hD (Phi_injective δ).injOn, setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [DPhi_det, hcomp, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hne x)]

/-- Translations are continuous in `L¹`. -/
lemma translate_L1 (G : E → ℝ) (hG : Integrable G) (v : ℝ × ℝ → E) (hv : Continuous v)
    (hv0 : v 0 = 0) : Tendsto (fun s => ∫ y, |G (y + v s) - G y|) (𝓝 0) (𝓝 0) := by
  set τ : ℝ × ℝ → C(E, E) := fun s => ⟨fun y => y + v s, by fun_prop⟩ with hτ
  have hτc : Continuous τ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : (ℝ × ℝ) × E => p.2 + v p.1
    fun_prop
  have hmp : ∀ s, MeasurePreserving (τ s) volume volume := fun s =>
    measurePreserving_add_right volume (v s)
  set u : Lp ℝ 1 (volume : Measure E) := (memLp_one_iff_integrable.2 hG).toLp G with hu
  have hc : Continuous fun s => Lp.compMeasurePreserving (τ s) (hmp s) u :=
    Continuous.compMeasurePreservingLp continuous_const hτc hmp ENNReal.one_ne_top
  have h0 : Lp.compMeasurePreserving (τ 0) (hmp 0) u = u := by
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving u (hmp 0)).trans ?_
    have : (τ 0 : E → E) = id := by
      funext y
      simp [hτ, hv0]
    rw [this]
    rfl
  have ht := tendsto_iff_norm_sub_tendsto_zero.1 (hc.tendsto 0)
  rw [h0] at ht
  refine ht.congr fun s => ?_
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  have huG : u =ᵐ[volume] G := MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (τ s) (hmp s) u) u,
    Lp.coeFn_compMeasurePreserving u (hmp s), huG,
    (hmp s).quasiMeasurePreserving.ae_eq_comp huG] with y h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h4, h3, Real.norm_eq_abs]
  rfl

/-- The average of `F (n (u + s))` over a period cell is the mean of `F`. -/
lemma cell_average (F : ℝ → ℝ → ℂ)
    (hp : ∀ p q, F (p + 2 * Real.pi) q = F p q) (hq : ∀ p q, F p (q + 2 * Real.pi) = F p q)
    (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi / n), ∫ t in (0 : ℝ)..(2 * Real.pi / n), F (a + n * s) (b + n * t)
      = (((2 * Real.pi / n) ^ 2 : ℝ) : ℂ) * mean F := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hmul : (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi := by field_simp
  have one : ∀ (h : ℝ → ℂ), Function.Periodic h (2 * Real.pi) → ∀ c : ℝ,
      ∫ t in (0 : ℝ)..(2 * Real.pi / n), h (c + n * t)
        = (n : ℝ)⁻¹ • ∫ q in (0 : ℝ)..(2 * Real.pi), h q := by
    intro h hh c
    rw [intervalIntegral.integral_comp_add_mul h hn0 c, mul_zero, add_zero, hmul,
      hh.intervalIntegral_add_eq c 0, zero_add]
  have hH : Function.Periodic (fun p => ∫ q in (0 : ℝ)..(2 * Real.pi), F p q) (2 * Real.pi) := by
    intro p
    simp only [hp]
  have inner : ∀ s : ℝ, ∫ t in (0 : ℝ)..(2 * Real.pi / n), F (a + n * s) (b + n * t)
      = (n : ℝ)⁻¹ • ∫ q in (0 : ℝ)..(2 * Real.pi), F (a + n * s) q :=
    fun s => one (F (a + n * s)) (hq _) b
  simp only [inner]
  rw [intervalIntegral.integral_smul, one _ hH a, smul_smul, mean, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  field_simp

theorem equidist (g : E → ℝ) (hg : Integrable g) (δ : ℝ) : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    ∀ F : ℝ → ℝ → ℂ, Measurable (Function.uncurry F) →
    (∀ p q, F (p + 2 * Real.pi) q = F p q) → (∀ p q, F p (q + 2 * Real.pi) = F p q) →
    (∀ p q, ‖F p q‖ ≤ 1) →
    ‖(∫ x, (g x : ℂ) * F (th δ n 0 x) (th δ n 1 x)) - ((∫ x, g x : ℝ) : ℂ) * mean F‖ ≤ ε := by
  intro ε hε
  obtain ⟨G, hG, hGH⟩ := exists_pushed g hg δ
  set v : ℝ × ℝ → E := fun s => ![s.1, s.2, 0] with hv
  have hvc : Continuous v := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hv0 : v 0 = 0 := by
    funext i
    fin_cases i <;> simp [hv]
  have hmass : ((∫ x, g x : ℝ) : ℂ) = ∫ y, (G y : ℂ) := by
    have := hGH (fun _ => 1)
    simp only [mul_one] at this
    rw [this, integral_complex_ofReal]
  obtain ⟨r, hr, hω⟩ := Metric.tendsto_nhds_nhds.1 (translate_L1 G hG v hvc hv0) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / r)
  refine ⟨max N 1, fun n hn F hF hp hq hb => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  set T : ℝ := 2 * Real.pi / n with hT
  have hT0 : 0 < T := by
    have := Real.pi_pos
    positivity
  have hTr : T < r := by
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
    have h2 := lt_of_lt_of_le hN h1
    rw [div_lt_iff₀ hr] at h2
    rw [hT, div_lt_iff₀ hnr]
    linarith
  -- the integral in the new variables
  set H : ℝ × ℝ → E → ℂ := fun s y => F (n * (y 0 + s.1)) (n * (y 1 + s.2)) with hH
  have hHm : Measurable (Function.uncurry H) := by
    have : Function.uncurry H = Function.uncurry F ∘ fun z : (ℝ × ℝ) × E =>
        ((n : ℝ) * (z.2 0 + z.1.1), (n : ℝ) * (z.2 1 + z.1.2)) := rfl
    rw [this]
    exact hF.comp (by fun_prop)
  set I : ℂ := ∫ y, (G y : ℂ) * H 0 y with hI
  have hIx : (∫ x, (g x : ℂ) * F (th δ n 0 x) (th δ n 1 x)) = I := by
    rw [hI, hGH]
    simp [hH, Phi, th]
  set ν : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))
    with hν
  have hνr : ν.real Set.univ = T ^ 2 := by
    rw [hν, ← Set.univ_prod_univ, measureReal_prod_prod]
    simp [hT0.le, sq]
  have hGc : Integrable fun y => (G y : ℂ) := hG.ofReal
  have hHs : ∀ s, Measurable (H s) := fun s => hHm.comp measurable_prodMk_left
  have hGHint : ∀ s, Integrable fun y => (G y : ℂ) * H s y := fun s =>
    hGc.mul_bdd (hHs s).aestronglyMeasurable (Eventually.of_forall fun y => hb _ _)
  have hprod : Integrable (Function.uncurry fun s y => (G y : ℂ) * H s y) (ν.prod volume) := by
    refine (hGc.comp_snd ν).mul_bdd (c := 1) hHm.aestronglyMeasurable
      (Eventually.of_forall fun z => hb _ _)
  set J : ℝ × ℝ → ℂ := fun s => ∫ y, (G y : ℂ) * H s y with hJ
  have hJint : Integrable J ν := hprod.integral_prod_left
  have hcell : ∀ y : E, ∫ s, H s y ∂ν = ((T ^ 2 : ℝ) : ℂ) * mean F := by
    intro y
    have hint : Integrable (fun s => H s y) ν := by
      refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun s => hb _ _)
      exact (hHm.comp measurable_prodMk_right).aestronglyMeasurable
    have := cell_average F hp hq n hn1 (n * y 0) (n * y 1)
    rw [← hT] at this
    rw [← this, hν, integral_prod _ hint, intervalIntegral.integral_of_le hT0.le]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [intervalIntegral.integral_of_le hT0.le, hH, mul_add]
  have hJsum : ∫ s, J s ∂ν = ((T ^ 2 : ℝ) : ℂ) * (((∫ x, g x : ℝ) : ℂ) * mean F) := by
    rw [hJ, integral_integral_swap hprod]
    simp only [integral_const_mul, hcell]
    rw [integral_mul_const, ← hmass]
    ring
  have hclose : ∀ᵐ s ∂ν, ‖I - J s‖ ≤ ε := by
    have hmem : ∀ᵐ s ∂ν, s ∈ Set.Ioc 0 T ×ˢ Set.Ioc 0 T := by
      rw [hν, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with s hs
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hs
    have hsr : dist s 0 < r := by
      rw [dist_zero_right, Prod.norm_def, Real.norm_of_nonneg h1.le, Real.norm_of_nonneg h3.le]
      exact lt_of_le_of_lt (max_le h2 h4) hTr
    have hsmall := hω hsr
    rw [Real.dist_eq, sub_zero] at hsmall
    have hshift : I = ∫ y, (G (y + v s) : ℂ) * H s y := by
      rw [hI, ← integral_add_right_eq_self (fun y => (G y : ℂ) * H 0 y) (v s)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have e : H 0 (y + v s) = H s y := by simp [hH, hv, Matrix.vecHead, Matrix.vecTail]
      simp only [e]
    have hGs : Integrable fun y => (G (y + v s) : ℂ) := hGc.comp_add_right (v s)
    have hGsH : Integrable fun y => (G (y + v s) : ℂ) * H s y :=
      hGs.mul_bdd (hHs s).aestronglyMeasurable (Eventually.of_forall fun y => hb _ _)
    rw [hshift, hJ, ← integral_sub hGsH (hGHint s)]
    refine le_trans (norm_integral_le_of_norm_le
      (g := fun y => |G (y + v s) - G y|) ((hG.comp_add_right (v s)).sub hG).abs
      (Eventually.of_forall fun y => ?_)) (le_trans (le_abs_self _) hsmall.le)
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _ _)
  have hfin := norm_integral_le_of_norm_le_const hclose
  have hIc : Integrable (fun _ : ℝ × ℝ => I) ν := by
    rw [hν]
    exact integrable_const I
  rw [integral_sub hIc hJint, integral_const, hνr, hJsum, Complex.real_smul,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg T), mul_comm ε] at hfin
  rw [hIx]
  exact le_of_mul_le_mul_left hfin (by positivity)

end PB

namespace PC

open MeasureTheory

/-! ### Helpers on `mean` -/

theorem mean_inner_cont {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun p => ∫ q in (0 : ℝ)..(2 * Real.pi), F p q :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _

theorem mean_add {F G : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) :
    mean (fun p q => F p q + G p q) = mean F + mean G := by
  unfold mean
  rw [← mul_add, ← intervalIntegral.integral_add ((mean_inner_cont hF).intervalIntegrable _ _)
    ((mean_inner_cont hG).intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun p _ => ?_
  have h1 : Continuous (F p) := hF.comp (Continuous.prodMk_right p)
  have h2 : Continuous (G p) := hG.comp (Continuous.prodMk_right p)
  exact intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)

theorem mean_const_mul (c : ℂ) (F : ℝ → ℝ → ℂ) :
    mean (fun p q => c * F p q) = c * mean F := by
  unfold mean
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem mean_sub {F G : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) :
    mean (fun p q => F p q - G p q) = mean F - mean G := by
  have hG' : Continuous (Function.uncurry fun p q => (-1 : ℂ) * G p q) :=
    continuous_const.mul hG
  have h := mean_add hF hG'
  rw [mean_const_mul] at h
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem norm_mean_le {F : ℝ → ℝ → ℂ} {C : ℝ} (h : ∀ p q, ‖F p q‖ ≤ C) : ‖mean F‖ ≤ C := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : ∀ p, ‖∫ q in (0 : ℝ)..(2 * Real.pi), F p q‖ ≤ C * (2 * Real.pi) := by
    intro p
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (C := C) (f := F p) (fun q _ => h p q)
    rwa [sub_zero, abs_of_pos hpi] at this
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (C := C * (2 * Real.pi)) (f := fun p => ∫ q in (0 : ℝ)..(2 * Real.pi), F p q)
    (fun p _ => h1 p)
  rw [sub_zero, abs_of_pos hpi] at h2
  unfold mean
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_of_eq ?_)
  field_simp

/-! ### Characters -/

theorem integral_char (m : ℤ) :
    ∫ p in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (p : ℂ)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr h)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I m]
      congr 1
      push_cast
      ring
    rw [h1]
    simp

theorem mean_char (m n : ℤ) :
    mean (fun p q => Complex.exp (Complex.I * ((m : ℂ) * (p : ℂ) + (n : ℂ) * (q : ℂ)))) =
      if m = 0 ∧ n = 0 then 1 else 0 := by
  have h : ∀ p q : ℝ, Complex.exp (Complex.I * ((m : ℂ) * (p : ℂ) + (n : ℂ) * (q : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (p : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * (q : ℂ)) := by
    intro p q
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold mean
  simp only [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_char]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
  field_simp

/-! ### The phases -/

namespace Torus

/-- One real-linear term `Re (w e^{-i(cp+dq)})`. -/
noncomputable def tm (w : ℂ) (c d : ℤ) (p q : ℝ) : ℝ :=
  (w * Complex.exp (-(Complex.I * ((c : ℂ) * (p : ℂ) + (d : ℂ) * (q : ℂ))))).re

/-- The perturbation of the phase. -/
noncomputable def PP (w : Fin 3 → ℂ) (p q : ℝ) : ℝ :=
  tm (w 0) 1 0 p q + tm (w 1) 0 1 p q + tm (w 2) 1 (-1) p q

/-- The character `e^{i(ap+bq)}`. -/
noncomputable def chr (a b : ℤ) (p q : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((a : ℂ) * (p : ℂ) + (b : ℂ) * (q : ℂ)))

/-- The second order remainder of `e^{it}`. -/
noncomputable def Rm (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)

theorem cont_tm (w : ℂ) (c d : ℤ) : Continuous fun x : ℝ × ℝ => tm w c d x.1 x.2 := by
  unfold tm
  fun_prop

theorem cont_PP (w : Fin 3 → ℂ) : Continuous fun x : ℝ × ℝ => PP w x.1 x.2 :=
  ((cont_tm _ _ _).add (cont_tm _ _ _)).add (cont_tm _ _ _)

theorem cont_chr (a b : ℤ) : Continuous fun x : ℝ × ℝ => chr a b x.1 x.2 := by
  unfold chr
  fun_prop

theorem cont_Rm : Continuous Rm := by
  unfold Rm
  fun_prop

theorem norm_chr (a b : ℤ) (p q : ℝ) : ‖chr a b p q‖ = 1 := by
  have h : Complex.I * ((a : ℂ) * (p : ℂ) + (b : ℂ) * (q : ℂ)) =
      (((a : ℝ) * p + (b : ℝ) * q : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold chr
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem abs_tm_le (w : ℂ) (c d : ℤ) (p q : ℝ) : |tm w c d p q| ≤ ‖w‖ := by
  refine le_trans (Complex.abs_re_le_norm _) (le_of_eq ?_)
  have h : -(Complex.I * ((c : ℂ) * (p : ℂ) + (d : ℂ) * (q : ℂ))) =
      ((-((c : ℝ) * p + (d : ℝ) * q) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem abs_PP_le (w : Fin 3 → ℂ) (p q : ℝ) : |PP w p q| ≤ 3 * ‖w‖ := by
  have h0 := le_trans (abs_tm_le (w 0) 1 0 p q) (norm_le_pi_norm w 0)
  have h1 := le_trans (abs_tm_le (w 1) 0 1 p q) (norm_le_pi_norm w 1)
  have h2 := le_trans (abs_tm_le (w 2) 1 (-1) p q) (norm_le_pi_norm w 2)
  have h3 := abs_add_three (tm (w 0) 1 0 p q) (tm (w 1) 0 1 p q) (tm (w 2) 1 (-1) p q)
  unfold PP
  linarith

theorem PP_sub (w w' : Fin 3 → ℂ) (p q : ℝ) : PP w p q - PP w' p q = PP (w - w') p q := by
  simp only [PP, tm, Pi.sub_apply, sub_mul, Complex.sub_re]
  ring

theorem Rm_lip (s t : ℝ) : ‖Rm s - Rm t‖ ≤ max |s| |t| * |s - t| := by
  have hd : ∀ x : ℝ, HasDerivAt Rm (Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) Complex.I x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul Complex.I
    have h2 := (h1.cexp.sub_const 1).sub h1
    refine h2.congr_deriv ?_
    ring
  have hb : ∀ x ∈ Set.uIcc t s,
      ‖Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)‖ ≤ max |s| |t| := by
    intro x hx
    rw [norm_mul, Complex.norm_I, one_mul]
    refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs, max_comm]
    obtain ⟨h1, h2⟩ := Set.mem_uIcc.mp hx |>.imp id id |> fun h =>
      show min t s ≤ x ∧ x ≤ max t s from
        h.elim (fun h => ⟨le_trans (min_le_left _ _) h.1, le_trans h.2 (le_max_right _ _)⟩)
          (fun h => ⟨le_trans (min_le_right _ _) h.1, le_trans h.2 (le_max_left _ _)⟩)
    rw [abs_le]
    constructor
    · refine le_trans ?_ h1
      exact le_min (by
        have := neg_abs_le t
        have := le_max_left |t| |s|
        linarith) (by
        have := neg_abs_le s
        have := le_max_right |t| |s|
        linarith)
    · exact le_trans h2 (max_le_max (le_abs_self _) (le_abs_self _))
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hb (convex_uIcc t s) Set.left_mem_uIcc
    Set.right_mem_uIcc
  rwa [Real.norm_eq_abs] at this

/-! ### The linear term -/

theorem ofReal_tm (w : ℂ) (c d : ℤ) (p q : ℝ) :
    (tm w c d p q : ℂ) = (w * chr (-c) (-d) p q + starRingEnd ℂ w * chr c d p q) / 2 := by
  unfold tm chr
  rw [Complex.re_eq_add_conj, map_mul, ← Complex.exp_conj]
  congr 3
  · congr 1
    push_cast
    ring
  · congr 1
    simp only [map_neg, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    ring

theorem chr_mul (a b c d : ℤ) (p q : ℝ) : chr a b p q * chr c d p q = chr (a + c) (b + d) p q := by
  unfold chr
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mean_chr (a b : ℤ) : mean (chr a b) = if a = 0 ∧ b = 0 then 1 else 0 :=
  mean_char a b

theorem mean_term (a b c d : ℤ) (w : ℂ) :
    mean (fun p q => chr a b p q * (Complex.I * (tm w c d p q : ℂ))) =
      Complex.I / 2 * (w * (if a + -c = 0 ∧ b + -d = 0 then 1 else 0) +
        starRingEnd ℂ w * (if a + c = 0 ∧ b + d = 0 then 1 else 0)) := by
  have h : (fun p q => chr a b p q * (Complex.I * (tm w c d p q : ℂ))) = fun p q =>
      (Complex.I / 2 * w) * chr (a + -c) (b + -d) p q +
        (Complex.I / 2 * starRingEnd ℂ w) * chr (a + c) (b + d) p q := by
    funext p q
    rw [ofReal_tm, ← chr_mul a b (-c) (-d), ← chr_mul a b c d]
    ring
  rw [h, mean_add, mean_const_mul, mean_const_mul, mean_chr, mean_chr]
  · ring
  · exact continuous_const.mul (cont_chr _ _)
  · exact continuous_const.mul (cont_chr _ _)

theorem cont_term (a b c d : ℤ) (w : ℂ) :
    Continuous fun x : ℝ × ℝ => chr a b x.1 x.2 * (Complex.I * (tm w c d x.1 x.2 : ℂ)) :=
  (cont_chr a b).mul (continuous_const.mul (Complex.continuous_ofReal.comp (cont_tm w c d)))

theorem cont_rem (a b : ℤ) (w : Fin 3 → ℂ) :
    Continuous fun x : ℝ × ℝ => chr a b x.1 x.2 * Rm (PP w x.1 x.2) :=
  (cont_chr a b).mul (cont_Rm.comp (cont_PP w))

/-! ### The decomposition of `GG` -/

/-- Frequencies of the unperturbed phases `p, q, p - q`. -/
def fa : Fin 3 → ℤ := ![1, 0, 1]
def fb : Fin 3 → ℤ := ![0, 1, -1]

/-- The coefficients of the perturbation of the `j`-th phase. -/
noncomputable def WW (j : Fin 3) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![![z 0, 0, z 2], ![0, z 1, 0], ![z 0, -z 1, z 2]] j

theorem norm_WW_le (j : Fin 3) (z : Fin 3 → ℂ) : ‖WW j z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k
  fin_cases j <;> fin_cases k <;> simp [WW, norm_le_pi_norm]

theorem WW_sub (j : Fin 3) (z z' : Fin 3 → ℂ) : WW j z - WW j z' = WW j (z - z') := by
  funext k
  fin_cases j <;> fin_cases k <;> simp [WW] <;> ring

theorem GG_eq (z : Fin 3 → ℂ) (j : Fin 3) :
    GG z j = mean fun p q => chr (fa j) (fb j) p q *
      Complex.exp (Complex.I * (PP (WW j z) p q : ℂ)) := by
  have key : ∀ (a b : ℤ) (w : Fin 3 → ℂ) (p q s : ℝ),
      s = (a : ℝ) * p + (b : ℝ) * q + PP w p q →
      Complex.exp (Complex.I * (s : ℂ)) =
        chr a b p q * Complex.exp (Complex.I * (PP w p q : ℂ)) := by
    intro a b w p q s hs
    unfold chr
    rw [← Complex.exp_add, hs]
    congr 1
    push_cast
    ring
  have e0 : ∀ p : ℝ, -Complex.I * (p : ℂ) = -(Complex.I * (p : ℂ)) := fun p => by ring
  have e1 : ∀ p q : ℝ, -Complex.I * ((p : ℂ) - (q : ℂ)) = -(Complex.I * ((p : ℂ) + -(q : ℂ))) :=
    fun p q => by ring
  fin_cases j
  · change mean (fun p q => Complex.exp (Complex.I * (bA z p q : ℂ))) = _
    congr 1
    funext p q
    refine key _ _ _ p q _ ?_
    unfold bA PP tm
    rw [e0, e1]
    simp [WW, fa, fb]
    ring
  · change mean (fun _ q => Complex.exp (Complex.I * (cA z q : ℂ))) = _
    congr 1
    funext p q
    refine key _ _ _ p q _ ?_
    unfold cA PP tm
    rw [e0]
    simp [WW, fa, fb]
  · change mean (fun p q => Complex.exp (Complex.I * ((bA z p q - cA z q : ℝ) : ℂ))) = _
    congr 1
    funext p q
    refine key _ _ _ p q _ ?_
    unfold bA cA PP tm
    rw [e0, e0, e1]
    simp [WW, fa, fb]
    ring

/-- The key identity: the linear part cancels `z j`. -/
theorem main_identity (z : Fin 3 → ℂ) (j : Fin 3) :
    z j + 2 * Complex.I * GG z j =
      2 * Complex.I * mean fun p q => chr (fa j) (fb j) p q * Rm (PP (WW j z) p q) := by
  set w := WW j z with hw
  set a := fa j with ha
  set b := fb j with hb
  have hsplit : (fun p q => chr a b p q * Complex.exp (Complex.I * (PP w p q : ℂ))) =
      fun p q => chr a b p q +
        (chr a b p q * (Complex.I * (tm (w 0) 1 0 p q : ℂ)) +
          chr a b p q * (Complex.I * (tm (w 1) 0 1 p q : ℂ)) +
          chr a b p q * (Complex.I * (tm (w 2) 1 (-1) p q : ℂ))) +
        chr a b p q * Rm (PP w p q) := by
    funext p q
    have h : (PP w p q : ℂ) = (tm (w 0) 1 0 p q : ℂ) + (tm (w 1) 0 1 p q : ℂ) +
        (tm (w 2) 1 (-1) p q : ℂ) := by
      unfold PP
      push_cast
      ring
    unfold Rm
    rw [h]
    ring
  have c0 := cont_term a b 1 0 (w 0)
  have c1 := cont_term a b 0 1 (w 1)
  have c2 := cont_term a b 1 (-1) (w 2)
  have cl := (c0.add c1).add c2
  have hmean : mean (fun p q => chr a b p q * Complex.exp (Complex.I * (PP w p q : ℂ))) =
      mean (chr a b) +
        (mean (fun p q => chr a b p q * (Complex.I * (tm (w 0) 1 0 p q : ℂ))) +
          mean (fun p q => chr a b p q * (Complex.I * (tm (w 1) 0 1 p q : ℂ))) +
          mean (fun p q => chr a b p q * (Complex.I * (tm (w 2) 1 (-1) p q : ℂ)))) +
        mean (fun p q => chr a b p q * Rm (PP w p q)) := by
    rw [hsplit]
    refine Eq.trans (mean_add ?_ ?_) ?_
    · exact (cont_chr a b).add cl
    · exact cont_rem a b w
    congr 1
    refine Eq.trans (mean_add ?_ ?_) ?_
    · exact cont_chr a b
    · exact cl
    congr 1
    refine Eq.trans (mean_add ?_ ?_) ?_
    · exact c0.add c1
    · exact c2
    congr 1
    refine mean_add ?_ ?_
    · exact c0
    · exact c1
  rw [GG_eq z j, ← hw, ← ha, ← hb, hmean, mean_term, mean_term, mean_term, mean_chr]
  have hlin : ∀ r : ℂ, z j + 2 * Complex.I * (Complex.I / 2 * z j + r) = 2 * Complex.I * r := by
    intro r
    linear_combination (z j) * Complex.I_mul_I
  refine Eq.trans ?_ (hlin _)
  congr 2
  rw [hw, ha, hb]
  fin_cases j <;> simp [WW, fa, fb] <;> ring

end Torus

open Torus in
theorem torus_contract : ∀ z z' : Fin 3 → ℂ, ‖z‖ ≤ rr → ‖z'‖ ≤ rr → ∀ j,
    ‖(z j + 2 * Complex.I * GG z j) - (z' j + 2 * Complex.I * GG z' j)‖ ≤
      (1/4) * ‖z - z'‖ := by
  intro z z' hz hz' j
  have hr : rr = 1 / 100 := rfl
  have hsub := mean_sub (F := fun p q => chr (fa j) (fb j) p q * Rm (PP (WW j z) p q))
    (G := fun p q => chr (fa j) (fb j) p q * Rm (PP (WW j z') p q))
    (cont_rem _ _ _) (cont_rem _ _ _)
  rw [main_identity, main_identity, ← mul_sub, ← hsub]
  have hb : ∀ p q : ℝ, ‖chr (fa j) (fb j) p q * Rm (PP (WW j z) p q) -
      chr (fa j) (fb j) p q * Rm (PP (WW j z') p q)‖ ≤ (3 * rr) * (3 * ‖z - z'‖) := by
    intro p q
    rw [← mul_sub, norm_mul, norm_chr, one_mul]
    refine le_trans (Rm_lip _ _) (mul_le_mul ?_ ?_ (abs_nonneg _) (by rw [hr]; norm_num))
    · have h1 := abs_PP_le (WW j z) p q
      have h2 := abs_PP_le (WW j z') p q
      have h3 := norm_WW_le j z
      have h4 := norm_WW_le j z'
      exact max_le (by linarith) (by linarith)
    · rw [PP_sub, WW_sub]
      have h1 := abs_PP_le (WW j (z - z')) p q
      have h2 := norm_WW_le j (z - z')
      linarith
  have h := norm_mean_le hb
  have h2 : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  rw [norm_mul, h2]
  rw [hr] at h
  have h0 := norm_nonneg (z - z')
  linarith

open Torus in
theorem GG_zero : GG 0 = 0 := by
  funext j
  have h := main_identity 0 j
  have hW : WW j 0 = 0 := by
    have := norm_WW_le j 0
    rw [norm_zero] at this
    exact norm_le_zero_iff.mp this
  have hR : (fun p q => chr (fa j) (fb j) p q * Rm (PP (WW j 0) p q)) =
      fun p q => (0 : ℂ) * chr (fa j) (fb j) p q := by
    funext p q
    have : PP (WW j 0) p q = 0 := by
      rw [hW]
      simp [PP, tm]
    rw [this]
    simp [Rm]
  rw [hR, mean_const_mul] at h
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left h2

end PC

namespace PD

open MeasureTheory

lemma f_pos (δ s : ℝ) : 0 < f δ s := by
  unfold f; apply Real.rpow_pos_of_pos; positivity

lemma f_cont (δ : ℝ) : Continuous (f δ) := by
  unfold f
  apply Continuous.rpow_const
  · fun_prop
  · intro x; left; positivity

lemma tau_deriv (δ s : ℝ) : HasDerivAt (tau δ) (f δ s) s :=
  ((f_cont δ).integral_hasStrictDerivAt 0 s).hasDerivAt

noncomputable def Rw (w : ℂ) (t : ℝ) : ℝ := w.re * Real.cos t + w.im * Real.sin t
noncomputable def Dr (w : ℂ) (t : ℝ) : ℝ := Rw w (t + Real.pi / 2)

lemma Rw_eq (w : ℂ) (t : ℝ) : (w * Complex.exp (-Complex.I * t)).re = Rw w t := by
  rw [Complex.mul_re, Complex.exp_re, Complex.exp_im]
  simp [Rw]

lemma Rw_le (w : ℂ) (t : ℝ) : |Rw w t| ≤ ‖w‖ := by
  rw [← Rw_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp]
  simp

lemma Rw_sub (w w' : ℂ) (t : ℝ) : Rw w t - Rw w' t = Rw (w - w') t := by
  simp [Rw]; ring

lemma Rw_per (w : ℂ) (t : ℝ) : Rw w (t + 2 * Real.pi) = Rw w t := by
  simp [Rw]

lemma Rw_deriv (w : ℂ) (t : ℝ) : HasDerivAt (Rw w) (Dr w t) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul w.re).add ((Real.hasDerivAt_sin t).const_mul w.im)
  have e : Dr w t = w.re * -Real.sin t + w.im * Real.cos t := by
    simp [Dr, Rw, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [e]
  exact h

lemma Rw_cont (w : ℂ) : Continuous (Rw w) := by
  unfold Rw; fun_prop

lemma bA_eq (z : Fin 3 → ℂ) (p q : ℝ) : bA z p q = p + Rw (z 0) p + Rw (z 2) (p - q) := by
  unfold bA
  rw [← Complex.ofReal_sub, Rw_eq, Rw_eq]

lemma cA_eq (z : Fin 3 → ℂ) (q : ℝ) : cA z q = q + Rw (z 1) q := by
  unfold cA
  rw [Rw_eq]

lemma th_fderiv (δ : ℝ) (n : ℕ) (i : Fin 3) (x : E) :
    HasFDerivAt (th δ n i) (((n : ℝ) * f δ (x i)) • ContinuousLinearMap.proj (R := ℝ) i) x := by
  have hp : HasFDerivAt (fun y : E => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have h := ((tau_deriv δ (x i)).comp_hasFDerivAt x hp).const_mul (n : ℝ)
  rw [smul_smul] at h
  exact h

lemma th_cont (δ : ℝ) (n : ℕ) (i : Fin 3) : Continuous (th δ n i) :=
  continuous_iff_continuousAt.2 fun x => (th_fderiv δ n i x).continuousAt

noncomputable def AA (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) : ℝ :=
  1 + Dr (z 0) (th δ n 0 x) + Dr (z 2) (th δ n 0 x - th δ n 1 x)
noncomputable def CC (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) : ℝ := 1 + Dr (z 1) (th δ n 1 x)
noncomputable def EE (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) : ℝ := -Dr (z 2) (th δ n 0 x - th δ n 1 x)

lemma bb_fderiv (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) :
    pd 0 (bb δ n z) x = n * f δ (x 0) * AA δ n z x ∧ pd 1 (bb δ n z) x = n * f δ (x 1) * EE δ n z x := by
  have h0 := th_fderiv δ n 0 x
  have h1 := th_fderiv δ n 1 x
  have h := (h0.add ((Rw_deriv (z 0) _).comp_hasFDerivAt x h0)).add
    ((Rw_deriv (z 2) _).comp_hasFDerivAt x (h0.sub h1))
  have e : bb δ n z = fun y => th δ n 0 y + Rw (z 0) (th δ n 0 y) + Rw (z 2) (th δ n 0 y - th δ n 1 y) := by
    funext y; rw [bb, bA_eq]
  unfold pd
  rw [(h.congr_of_eventuallyEq (f₁ := bb δ n z) (Filter.Eventually.of_forall fun y => congrFun e y)).fderiv]
  constructor
  · simp [AA]; ring
  · simp [EE]; ring

lemma cc_fderiv (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) :
    pd 1 (cc δ n z) x = n * f δ (x 1) * CC δ n z x := by
  have h1 := th_fderiv δ n 1 x
  have h := h1.add ((Rw_deriv (z 1) _).comp_hasFDerivAt x h1)
  have e : cc δ n z = fun y => th δ n 1 y + Rw (z 1) (th δ n 1 y) := by
    funext y; rw [cc, cA_eq]
  unfold pd
  rw [(h.congr_of_eventuallyEq (f₁ := cc δ n z) (Filter.Eventually.of_forall fun y => congrFun e y)).fderiv]
  simp [CC]; ring

lemma Dr_le {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (i : Fin 3) (t : ℝ) : |Dr (z i) t| ≤ 1 / 100 := by
  refine (Rw_le _ _).trans ((norm_le_pi_norm z i).trans ?_)
  unfold rr at hz; exact hz

lemma Dr_lip (z z' : Fin 3 → ℂ) (i : Fin 3) (t : ℝ) : |Dr (z i) t - Dr (z' i) t| ≤ ‖z - z'‖ := by
  unfold Dr
  rw [Rw_sub]
  exact (Rw_le _ _).trans (norm_le_pi_norm (z - z') i)

lemma AA_ge (δ : ℝ) (n : ℕ) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (x : E) : 98 / 100 ≤ AA δ n z x := by
  unfold AA
  have a := abs_le.1 (Dr_le hz 0 (th δ n 0 x))
  have b := abs_le.1 (Dr_le hz 2 (th δ n 0 x - th δ n 1 x))
  linarith [a.1, b.1]

lemma CC_ge (δ : ℝ) (n : ℕ) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (x : E) : 99 / 100 ≤ CC δ n z x := by
  unfold CC
  have a := abs_le.1 (Dr_le hz 1 (th δ n 1 x))
  linarith [a.1]

lemma EE_le (δ : ℝ) (n : ℕ) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (x : E) : |EE δ n z x| ≤ 1 / 100 := by
  unfold EE; rw [abs_neg]; exact Dr_le hz 2 _

lemma AA_lip (δ : ℝ) (n : ℕ) (z z' : Fin 3 → ℂ) (x : E) : |AA δ n z x - AA δ n z' x| ≤ 2 * ‖z - z'‖ := by
  unfold AA
  have a := abs_le.1 (Dr_lip z z' 0 (th δ n 0 x))
  have b := abs_le.1 (Dr_lip z z' 2 (th δ n 0 x - th δ n 1 x))
  rw [abs_le]; constructor <;> linarith [a.1, b.1, a.2, b.2]

lemma CC_lip (δ : ℝ) (n : ℕ) (z z' : Fin 3 → ℂ) (x : E) : |CC δ n z x - CC δ n z' x| ≤ ‖z - z'‖ := by
  unfold CC
  have a := Dr_lip z z' 1 (th δ n 1 x)
  rwa [add_sub_add_left_eq_sub]

lemma EE_lip (δ : ℝ) (n : ℕ) (z z' : Fin 3 → ℂ) (x : E) : |EE δ n z x - EE δ n z' x| ≤ ‖z - z'‖ := by
  unfold EE
  rw [neg_sub_neg, abs_sub_comm]
  exact Dr_lip z z' 2 _

/-- `u / (n A)` estimates. -/
lemma quot_est {u K n A A' d c m : ℝ} (hu : |u| ≤ K) (hn : 0 < n) (hm : 0 < m) (hA : m ≤ A) (hA' : m ≤ A')
    (hd : |A - A'| ≤ d) (hc : 1 ≤ c * m) :
    |u / (n * A)| ≤ c * K / n ∧ |u / (n * A) - u / (n * A')| ≤ c * c * K * d / n := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hu
  have hc0 : 0 < c := by
    by_contra h
    have : c * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hm.le
    linarith
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hA0 : 0 < A := hm.trans_le hA
  have hA0' : 0 < A' := hm.trans_le hA'
  have inv : ∀ B, m ≤ B → 1 / B ≤ c := by
    intro B hB
    rw [div_le_iff₀ (hm.trans_le hB)]
    exact hc.trans (mul_le_mul_of_nonneg_left hB hc0.le)
  constructor
  · have e : |u / (n * A)| = |u| * (1 / A) / n := by
      rw [abs_div, abs_of_pos (mul_pos hn hA0)]
      field_simp
    rw [e, mul_comm c K]
    gcongr
    exact inv A hA
  · have e : u / (n * A) - u / (n * A') = u * (A' - A) * (1 / A) * (1 / A') / n := by
      field_simp
    have e2 : |u * (A' - A) * (1 / A) * (1 / A') / n| = |u| * |A - A'| * (1 / A) * (1 / A') / n := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hn, abs_of_pos (one_div_pos.2 hA0),
        abs_of_pos (one_div_pos.2 hA0'), abs_sub_comm]
    rw [e, e2, show c * c * K * d = K * d * c * c by ring]
    gcongr
    · exact inv A hA
    · exact inv A' hA'

lemma prod3_est {a b c a' b' c' A B C da db dc : ℝ} (ha : |a| ≤ A) (ha' : |a'| ≤ A) (hb : |b| ≤ B) (hb' : |b'| ≤ B)
    (hc : |c| ≤ C) (da_ : |a - a'| ≤ da) (db_ : |b - b'| ≤ db) (dc_ : |c - c'| ≤ dc) :
    |a * b * c - a' * b' * c'| ≤ da * B * C + A * db * C + A * B * dc := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hda : 0 ≤ da := (abs_nonneg _).trans da_
  have hdb : 0 ≤ db := (abs_nonneg _).trans db_
  have e : a * b * c - a' * b' * c' = (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  gcongr

section

variable {v : E → E} {δ : ℝ} {a₀ B₀ B₁ : E → ℝ} {K : ℝ}

lemma K_nonneg (hg : Gauge v δ a₀ B₀ B₁ K) : 0 ≤ K := by
  have h := (abs_nonneg _).trans (hg.bd₀ 0)
  exact nonneg_of_mul_nonneg_left h (f_pos _ _)

lemma be1_eq (n : ℕ) (z : Fin 3 → ℂ) (x : E) :
    be1 δ n B₀ z x = (B₀ x / f δ (x 0)) / (n * AA δ n z x) := by
  unfold be1
  rw [(bb_fderiv δ n z x).1, div_div]
  ring_nf

lemma be2_eq {n : ℕ} (hn : 1 ≤ n) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (x : E) :
    be2 δ n B₀ B₁ z x = (B₁ x / f δ (x 1)) / (n * CC δ n z x)
      - be1 δ n B₀ z x * EE δ n z x * (1 / CC δ n z x) := by
  unfold be2
  rw [(bb_fderiv δ n z x).2, cc_fderiv]
  have h1 : (n : ℝ) ≠ 0 := by positivity
  have h2 := (f_pos δ (x 1)).ne'
  have h3 : CC δ n z x ≠ 0 := by have := CC_ge δ n hz x; positivity
  field_simp

lemma ratio_le (hg : Gauge v δ a₀ B₀ B₁ K) (x : E) : |B₀ x / f δ (x 0)| ≤ K ∧ |B₁ x / f δ (x 1)| ≤ K := by
  constructor
  · rw [abs_div, abs_of_pos (f_pos _ _), div_le_iff₀ (f_pos _ _)]; exact hg.bd₀ x
  · rw [abs_div, abs_of_pos (f_pos _ _), div_le_iff₀ (f_pos _ _)]; exact hg.bd₁ x

lemma be_est (hg : Gauge v δ a₀ B₀ B₁ K) {n : ℕ} (hn : 1 ≤ n) {z z' : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (hz' : ‖z'‖ ≤ rr)
    (x : E) :
    |be1 δ n B₀ z x| ≤ 4 * K / n ∧ |be1 δ n B₀ z x - be1 δ n B₀ z' x| ≤ 4 * K * ‖z - z'‖ / n ∧
    |be2 δ n B₀ B₁ z x| ≤ 4 * K / n ∧ |be2 δ n B₀ B₁ z x - be2 δ n B₀ B₁ z' x| ≤ 4 * K * ‖z - z'‖ / n := by
  have hK := K_nonneg hg
  have hn0 : (0 : ℝ) < n := by positivity
  have hd := norm_nonneg (z - z')
  have hr := ratio_le hg x
  have A1 := quot_est (c := 21 / 20) hr.1 hn0 (by norm_num : (0:ℝ) < 98 / 100) (AA_ge δ n hz x) (AA_ge δ n hz' x)
    (AA_lip δ n z z' x) (by norm_num)
  have A1' := quot_est (c := 21 / 20) hr.1 hn0 (by norm_num : (0:ℝ) < 98 / 100) (AA_ge δ n hz' x) (AA_ge δ n hz x)
    (AA_lip δ n z' z x) (by norm_num)
  have C1 := quot_est (c := 11 / 10) hr.2 hn0 (by norm_num : (0:ℝ) < 99 / 100) (CC_ge δ n hz x) (CC_ge δ n hz' x)
    (CC_lip δ n z z' x) (by norm_num)
  rw [← be1_eq, ← be1_eq] at A1
  rw [← be1_eq] at A1'
  have Ci : ∀ w : Fin 3 → ℂ, ‖w‖ ≤ rr → |1 / CC δ n w x| ≤ 11 / 10 := by
    intro w hw
    have := CC_ge δ n hw x
    have h0 : 0 < CC δ n w x := by positivity
    rw [abs_of_pos (one_div_pos.2 h0), div_le_iff₀ h0]; linarith
  have dCi : |1 / CC δ n z x - 1 / CC δ n z' x| ≤ 2 * ‖z - z'‖ := by
    have h := (quot_est (c := 11 / 10) (u := 1) (K := 1) (n := 1) (by norm_num) one_pos
      (by norm_num : (0:ℝ) < 99 / 100) (CC_ge δ n hz x) (CC_ge δ n hz' x) (CC_lip δ n z z' x) (by norm_num)).2
    simp only [one_mul, mul_one, div_one] at h
    linarith
  have P := prod3_est (A1.1) (A1'.1) (EE_le δ n hz x) (EE_le δ n hz' x) (Ci z hz) A1.2 (EE_lip δ n z z' x) dCi
  have Q : |be1 δ n B₀ z x * EE δ n z x * (1 / CC δ n z x)| ≤ 21 / 20 * K / n * (1 / 100) * (11 / 10) := by
    rw [abs_mul, abs_mul]
    gcongr
    · exact A1.1
    · exact EE_le δ n hz x
    · exact Ci z hz
  have hKn : 0 ≤ K / n := by positivity
  have hKd : 0 ≤ K / n * ‖z - z'‖ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine A1.1.trans ?_
    gcongr; norm_num
  · refine A1.2.trans ?_
    ring_nf at hKd ⊢
    linarith [hKd]
  · rw [be2_eq hn hz]
    refine (abs_sub _ _).trans ((add_le_add C1.1 Q).trans ?_)
    ring_nf at hKn ⊢
    linarith [hKn]
  · rw [be2_eq hn hz, be2_eq hn hz']
    have key : ∀ a b c d : ℝ, |a - b - (c - d)| ≤ |a - c| + |b - d| := by
      intro a b c d
      have := abs_sub (a - c) (b - d)
      rwa [show a - c - (b - d) = a - b - (c - d) by ring] at this
    refine (key _ _ _ _).trans ((add_le_add C1.2 P).trans ?_)
    ring_nf at hKd ⊢
    linarith [hKd]

lemma be_cont (hg : Gauge v δ a₀ B₀ B₁ K) {n : ℕ} (hn : 1 ≤ n) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) :
    Continuous (be1 δ n B₀ z) ∧ Continuous (be2 δ n B₀ B₁ z) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hf : ∀ i : Fin 3, Continuous fun x : E => f δ (x i) := fun i => (f_cont δ).comp (continuous_apply i)
  have hf0 : ∀ i : Fin 3, ∀ x : E, f δ (x i) ≠ 0 := fun i x => (f_pos _ _).ne'
  have h0 := th_cont δ n 0
  have h1 := th_cont δ n 1
  have hDr : ∀ w, Continuous (Dr w) := fun w => (Rw_cont w).comp (continuous_id.add continuous_const)
  have hA : Continuous (AA δ n z) :=
    (continuous_const.add ((hDr _).comp h0)).add ((hDr _).comp (h0.sub h1))
  have hC : Continuous (CC δ n z) := continuous_const.add ((hDr _).comp h1)
  have hE : Continuous (EE δ n z) := ((hDr _).comp (h0.sub h1)).neg
  have hA0 : ∀ x, AA δ n z x ≠ 0 := fun x => by have := AA_ge δ n hz x; positivity
  have hC0 : ∀ x, CC δ n z x ≠ 0 := fun x => by have := CC_ge δ n hz x; positivity
  have c1 : Continuous (be1 δ n B₀ z) := by
    rw [show be1 δ n B₀ z = _ from funext (be1_eq n z)]
    exact (hg.hB₀.continuous.div (hf 0) (hf0 0)).div (continuous_const.mul hA)
      fun x => mul_ne_zero hn0.ne' (hA0 x)
  refine ⟨c1, ?_⟩
  rw [show be2 δ n B₀ B₁ z = _ from funext (be2_eq hn hz)]
  exact ((hg.hB₁.continuous.div (hf 1) (hf0 1)).div (continuous_const.mul hC)
    fun x => mul_ne_zero hn0.ne' (hC0 x)).sub ((c1.mul hE).mul (continuous_const.div hC hC0))

end

/-- The three angle functions. -/
noncomputable def Wf (z : Fin 3 → ℂ) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun p q => bA z p q, fun _ q => cA z q, fun p q => bA z p q - cA z q]

noncomputable def ex (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

lemma ex_norm (t : ℝ) : ‖ex t‖ = 1 := by
  unfold ex; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

lemma ex_cont : Continuous ex := by
  unfold ex; fun_prop

lemma ex_lip (a b : ℝ) : ‖ex a - ex b‖ ≤ |a - b| := by
  have e : ex a - ex b = ex b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold ex
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, ex_norm, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma ex_per (t : ℝ) : ex (t + 2 * Real.pi) = ex t := by
  unfold ex
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * (Real.pi : ℂ)), Complex.exp_two_pi_mul_I, mul_one]

lemma ex_per_neg (t : ℝ) : ex (t - 2 * Real.pi) = ex t := by
  have h := ex_per (t - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

lemma Wf_per (z : Fin 3 → ℂ) (j : Fin 3) (p q : ℝ) :
    ex (Wf z j (p + 2 * Real.pi) q) = ex (Wf z j p q) ∧ ex (Wf z j p (q + 2 * Real.pi)) = ex (Wf z j p q) := by
  have hb1 : ∀ p q, bA z (p + 2 * Real.pi) q = bA z p q + 2 * Real.pi := by
    intro p q
    rw [bA_eq, bA_eq, Rw_per, show p + 2 * Real.pi - q = p - q + 2 * Real.pi by ring, Rw_per]
    ring
  have hb2 : ∀ p q, bA z p (q + 2 * Real.pi) = bA z p q := by
    intro p q
    have h := Rw_per (z 2) (p - (q + 2 * Real.pi))
    rw [show p - (q + 2 * Real.pi) + 2 * Real.pi = p - q by ring] at h
    rw [bA_eq, bA_eq, h]
  have hc : ∀ q, cA z (q + 2 * Real.pi) = cA z q + 2 * Real.pi := by
    intro q
    rw [cA_eq, cA_eq, Rw_per]; ring
  fin_cases j
  · simp [Wf, hb1, hb2, ex_per]
  · simp [Wf, hc, ex_per]
  · refine ⟨?_, ?_⟩
    · show ex (bA z (p + 2 * Real.pi) q - cA z q) = ex (bA z p q - cA z q)
      rw [hb1, show bA z p q + 2 * Real.pi - cA z q = bA z p q - cA z q + 2 * Real.pi by ring, ex_per]
    · show ex (bA z p (q + 2 * Real.pi) - cA z (q + 2 * Real.pi)) = ex (bA z p q - cA z q)
      rw [hb2, hc, show bA z p q - (cA z q + 2 * Real.pi) = bA z p q - cA z q - 2 * Real.pi by ring, ex_per_neg]

lemma Wf_cont (z : Fin 3 → ℂ) (j : Fin 3) : Continuous (Function.uncurry (Wf z j)) := by
  have h1 : Continuous fun a : ℝ × ℝ => bA z a.1 a.2 := by
    simp only [bA_eq]
    have := Rw_cont (z 0)
    have := Rw_cont (z 2)
    fun_prop
  have h2 : Continuous fun a : ℝ × ℝ => cA z a.2 := by
    simp only [cA_eq]
    have := Rw_cont (z 1)
    fun_prop
  fin_cases j
  · exact h1
  · exact h2
  · exact h1.sub h2

lemma Wf_lip (z z' : Fin 3 → ℂ) (j : Fin 3) (p q : ℝ) : |Wf z j p q - Wf z' j p q| ≤ 3 * ‖z - z'‖ := by
  have r : ∀ (i : Fin 3) (t : ℝ), |Rw (z i) t - Rw (z' i) t| ≤ ‖z - z'‖ := by
    intro i t
    rw [Rw_sub]
    exact (Rw_le _ _).trans (norm_le_pi_norm (z - z') i)
  have hd := norm_nonneg (z - z')
  have a := abs_le.1 (r 0 p)
  have b := abs_le.1 (r 2 (p - q))
  have c := abs_le.1 (r 1 q)
  rw [abs_le]
  fin_cases j <;> simp [Wf, bA_eq, cA_eq] <;> constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

lemma GG_eq (z : Fin 3 → ℂ) (j : Fin 3) : GG z j = mean (fun p q => ex (Wf z j p q)) := by
  fin_cases j <;> rfl

lemma mean_quot (F G : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (c : ℂ) : mean (fun p q => (F p q - G p q) / c) = (mean F - mean G) / c := by
  have iF : ∀ p, Continuous (F p) := fun p => hF.comp (Continuous.prodMk_right p)
  have iG : ∀ p, Continuous (G p) := fun p => hG.comp (Continuous.prodMk_right p)
  have oF : Continuous fun p => ∫ q in (0 : ℝ)..(2 * Real.pi), F p q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  have oG : Continuous fun p => ∫ q in (0 : ℝ)..(2 * Real.pi), G p q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG _ _
  have e : ∀ p, (∫ q in (0 : ℝ)..(2 * Real.pi), (F p q - G p q) / c)
      = ((∫ q in (0 : ℝ)..(2 * Real.pi), F p q) - ∫ q in (0 : ℝ)..(2 * Real.pi), G p q) / c := by
    intro p
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((iF p).intervalIntegrable _ _)
      ((iG p).intervalIntegrable _ _)]
  unfold mean
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (oF.intervalIntegrable _ _)
    (oG.intervalIntegrable _ _)]
  ring

lemma sqrt_est {a b a' b' m d : ℝ} (ha : |a - 1 / 3| ≤ m) (hb : |b - 1 / 3| ≤ m) (hm : m ≤ 1 / 12)
    (ha' : |a' - 1 / 3| ≤ m) (hb' : |b' - 1 / 3| ≤ m) (da : |a - a'| ≤ d) (db : |b - b'| ≤ d) :
    |√(a * b) - 1 / 3| ≤ 2 * m ∧ |√(a * b) - √(a' * b')| ≤ 2 * d := by
  have A := abs_le.1 ha
  have B := abs_le.1 hb
  have A' := abs_le.1 ha'
  have B' := abs_le.1 hb'
  have hm0 : 0 ≤ m := (abs_nonneg _).trans ha
  have hd0 : 0 ≤ d := (abs_nonneg _).trans da
  have low : ∀ x y : ℝ, 1 / 4 ≤ x → 1 / 4 ≤ y → 1 / 4 ≤ √(x * y) := by
    intro x y hx hy
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have s := low a b (by linarith) (by linarith)
  have s' := low a' b' (by linarith) (by linarith)
  have q : √(a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have q' : √(a' * b') ^ 2 = a' * b' := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  constructor
  · have h : |a * b - 1 / 9| ≤ 3 / 4 * m := by
      rw [show a * b - 1 / 9 = (a - 1 / 3) * b + 1 / 3 * (b - 1 / 3) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 3)]
      have : |a - 1 / 3| * b ≤ m * (5 / 12) := mul_le_mul ha (by linarith) (by linarith) hm0
      linarith
    have e : (√(a * b) - 1 / 3) * (√(a * b) + 1 / 3) = a * b - 1 / 9 := by
      linear_combination q
    have h2 : |√(a * b) - 1 / 3| * (7 / 12) ≤ 3 / 4 * m := by
      refine le_trans ?_ h
      rw [← e, abs_mul]
      gcongr
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith
  · have h : |a * b - a' * b'| ≤ 5 / 6 * d := by
      rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b), abs_of_nonneg (by linarith : (0:ℝ) ≤ a')]
      have h1 : |a - a'| * b ≤ d * (5 / 12) := mul_le_mul da (by linarith) (by linarith) hd0
      have h2 : a' * |b - b'| ≤ 5 / 12 * d := mul_le_mul (by linarith) db (abs_nonneg _) (by norm_num)
      linarith
    have e : (√(a * b) - √(a' * b')) * (√(a * b) + √(a' * b')) = a * b - a' * b' := by
      linear_combination q - q'
    have h2 : |√(a * b) - √(a' * b')| * (1 / 2) ≤ 5 / 6 * d := by
      refine le_trans ?_ h
      rw [← e, abs_mul]
      gcongr
      rw [abs_of_nonneg (by positivity)]
      linarith
    linarith

section

variable {ρ : E → ℝ} {v : E → E} {δ : ℝ} {a₀ B₀ B₁ : E → ℝ} {K : ℝ}

lemma int_mul (h : Admissible ρ v) {g : E → ℝ} (hg : Continuous g) {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    Integrable fun x => ρ x * g x :=
  h.integrable_ρ.mul_bdd (c := c) hg.aestronglyMeasurable (Filter.Eventually.of_forall hc)

lemma int_mulC (h : Admissible ρ v) {g : E → ℂ} (hg : Continuous g) {c : ℝ} (hc : ∀ x, ‖g x‖ ≤ c) :
    Integrable fun x => (ρ x : ℂ) * g x :=
  h.integrable_ρ.ofReal.mul_bdd (c := c) hg.aestronglyMeasurable (Filter.Eventually.of_forall hc)

lemma int_bound (h : Admissible ρ v) {g : E → ℂ} {c : ℝ} (hc : ∀ x, ‖g x‖ ≤ c) :
    ‖∫ x, (ρ x : ℂ) * g x‖ ≤ 3 * c := by
  have hb : ∀ x, ‖(ρ x : ℂ) * g x‖ ≤ ρ x * c := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.pos x).le]
    exact mul_le_mul_of_nonneg_left (hc x) (h.pos x).le
  refine (norm_integral_le_of_norm_le (h.integrable_ρ.mul_const c) (Filter.Eventually.of_forall hb)).trans ?_
  rw [integral_mul_const, h.mass]

lemma int_boundR (h : Admissible ρ v) {g : E → ℝ} {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    |∫ x, ρ x * g x| ≤ 3 * c := by
  have hb : ∀ x, ‖ρ x * g x‖ ≤ ρ x * c := by
    intro x
    rw [norm_mul, Real.norm_of_nonneg (h.pos x).le]
    exact mul_le_mul_of_nonneg_left (hc x) (h.pos x).le
  refine (Real.norm_eq_abs _).symm.le.trans
    ((norm_integral_le_of_norm_le (h.integrable_ρ.mul_const c) (Filter.Eventually.of_forall hb)).trans ?_)
  rw [integral_mul_const, h.mass]

lemma et_est (h : Admissible ρ v) (hg : Gauge v δ a₀ B₀ B₁ K) {n : ℕ} (hn : 1 ≤ n) {z z' : Fin 3 → ℂ}
    (hz : ‖z‖ ≤ rr) (hz' : ‖z'‖ ≤ rr) (k : Fin 3) (x : E) :
    |et ρ δ n B₀ B₁ z k x - 1 / 3| ≤ 16 * K / n ∧
    |et ρ δ n B₀ B₁ z k x - et ρ δ n B₀ B₁ z' k x| ≤ 16 * K * ‖z - z'‖ / n := by
  have c := be_cont hg hn hz
  have c' := be_cont hg hn hz'
  have e := fun y => be_est hg hn hz hz' y
  have e' := fun y => be_est hg hn hz' hz y
  have i1 := int_mul h c.1 (fun y => (e y).1)
  have i1' := int_mul h c'.1 (fun y => (e' y).1)
  have i2 := int_mul h c.2 (fun y => (e y).2.2.1)
  have i2' := int_mul h c'.2 (fun y => (e' y).2.2.1)
  have J1 := abs_le.1 (int_boundR h (fun y => (e y).1))
  have J2 := abs_le.1 (int_boundR h (fun y => (e y).2.2.1))
  have D1 : |(∫ y, ρ y * be1 δ n B₀ z y) - ∫ y, ρ y * be1 δ n B₀ z' y| ≤ 3 * (4 * K * ‖z - z'‖ / n) := by
    rw [← integral_sub i1 i1']
    simp only [← mul_sub]
    exact int_boundR h (fun y => (e y).2.1)
  have D2 : |(∫ y, ρ y * be2 δ n B₀ B₁ z y) - ∫ y, ρ y * be2 δ n B₀ B₁ z' y| ≤ 3 * (4 * K * ‖z - z'‖ / n) := by
    rw [← integral_sub i2 i2']
    simp only [← mul_sub]
    exact int_boundR h (fun y => (e y).2.2.2)
  have D1' := abs_le.1 D1
  have D2' := abs_le.1 D2
  have b1 := abs_le.1 (e x).1
  have b2 := abs_le.1 (e x).2.2.1
  have d1 := abs_le.1 (e x).2.1
  have d2 := abs_le.1 (e x).2.2.2
  have hK := K_nonneg hg
  have p : 0 ≤ K / n := by positivity
  have pd' : 0 ≤ K / n * ‖z - z'‖ := by positivity
  have r1 : 16 * K / (n:ℝ) = 16 * (K / n) := by ring
  have r2 : 16 * K * ‖z - z'‖ / (n:ℝ) = 16 * (K / n * ‖z - z'‖) := by ring
  have r3 : 4 * K / (n:ℝ) = 4 * (K / n) := by ring
  have r4 : 4 * K * ‖z - z'‖ / (n:ℝ) = 4 * (K / n * ‖z - z'‖) := by ring
  rw [r3] at J1 J2 b1 b2
  rw [r4] at D1' D2' d1 d2
  rw [r1, r2]
  fin_cases k <;> simp [et, ka1, ka2] <;> refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    linarith [J1.1, J1.2, J2.1, J2.2, D1'.1, D1'.2, D2'.1, D2'.2, b1.1, b1.2, b2.1, b2.2, d1.1, d1.2, d2.1, d2.2]

lemma et_cont (hg : Gauge v δ a₀ B₀ B₁ K) {n : ℕ} (hn : 1 ≤ n) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (k : Fin 3) :
    Continuous (et ρ δ n B₀ B₁ z k) := by
  have c := be_cont hg hn hz
  have c1 := c.1
  have c2 := c.2
  fin_cases k
  · show Continuous fun x => ka1 ρ δ n B₀ z + be1 δ n B₀ z x
    fun_prop
  · show Continuous fun x => ka2 ρ δ n B₀ B₁ z + be2 δ n B₀ B₁ z x
    fun_prop
  · show Continuous fun x => 1 - (ka1 ρ δ n B₀ z + be1 δ n B₀ z x) - (ka2 ρ δ n B₀ B₁ z + be2 δ n B₀ B₁ z x)
    fun_prop

def i1f : Fin 3 → Fin 3 := ![0, 1, 0]
def i2f : Fin 3 → Fin 3 := ![2, 2, 1]

noncomputable def sq (ρ : E → ℝ) (δ : ℝ) (n : ℕ) (B₀ B₁ : E → ℝ) (z : Fin 3 → ℂ) (j : Fin 3) (x : E) : ℝ :=
  √(et ρ δ n B₀ B₁ z (i1f j) x * et ρ δ n B₀ B₁ z (i2f j) x)

lemma ov_eq (n : ℕ) (z : Fin 3 → ℂ) (j : Fin 3) :
    ov ρ δ n B₀ B₁ z j
      = ∫ x, ((ρ x * sq ρ δ n B₀ B₁ z j x : ℝ) : ℂ) * ex (Wf z j (th δ n 0 x) (th δ n 1 x)) := by
  fin_cases j <;> rfl

/-- The estimates on the overlaps once `n` is large. -/
lemma ov_est (h : Admissible ρ v) (hg : Gauge v δ a₀ B₀ B₁ K) {n : ℕ} (hn : 1 ≤ n) (hM : 16 * K / n ≤ 1 / 12)
    {ε : ℝ}
    (hB : ∀ F : ℝ → ℝ → ℂ, Measurable (Function.uncurry F) →
      (∀ p q, F (p + 2 * Real.pi) q = F p q) → (∀ p q, F p (q + 2 * Real.pi) = F p q) → (∀ p q, ‖F p q‖ ≤ 1) →
      ‖(∫ x, (ρ x : ℂ) * F (th δ n 0 x) (th δ n 1 x)) - ((∫ x, ρ x : ℝ) : ℂ) * mean F‖ ≤ ε)
    (hC0 : GG 0 = 0) {z z' : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (hz' : ‖z'‖ ≤ rr) (j : Fin 3) :
    ‖(ov ρ δ n B₀ B₁ z j - ov ρ δ n B₀ B₁ z' j) - (GG z j - GG z' j)‖ ≤ (12 * (32 * K / n) + ε) * ‖z - z'‖ ∧
    ‖ov ρ δ n B₀ B₁ 0 j‖ ≤ 3 * (32 * K / n) + ε / 3 := by
  have hK := K_nonneg hg
  have h0 : ‖(0 : Fin 3 → ℂ)‖ ≤ rr := by rw [norm_zero]; unfold rr; norm_num
  have est : ∀ (w w' : Fin 3 → ℂ), ‖w‖ ≤ rr → ‖w'‖ ≤ rr → ∀ x,
      |sq ρ δ n B₀ B₁ w j x - 1 / 3| ≤ 32 * K / n ∧
      |sq ρ δ n B₀ B₁ w j x - sq ρ δ n B₀ B₁ w' j x| ≤ 32 * K * ‖w - w'‖ / n := by
    intro w w' hw hw' x
    have a := et_est h hg hn hw hw' (i1f j) x
    have b := et_est h hg hn hw hw' (i2f j) x
    have a' := et_est h hg hn hw' hw (i1f j) x
    have b' := et_est h hg hn hw' hw (i2f j) x
    have s := sqrt_est a.1 b.1 hM a'.1 b'.1 a.2 b.2
    unfold sq
    refine ⟨s.1.trans (le_of_eq (by ring)), s.2.trans (le_of_eq (by ring))⟩
  have scont : ∀ w : Fin 3 → ℂ, ‖w‖ ≤ rr → Continuous (sq ρ δ n B₀ B₁ w j) := fun w hw =>
    ((et_cont hg hn hw _).mul (et_cont hg hn hw _)).sqrt
  have Wc : ∀ w : Fin 3 → ℂ, Continuous fun x => ex (Wf w j (th δ n 0 x) (th δ n 1 x)) := fun w =>
    ex_cont.comp ((Wf_cont w j).comp ((th_cont δ n 0).prodMk (th_cont δ n 1)))
  -- decomposition
  have dec : ∀ w : Fin 3 → ℂ, ‖w‖ ≤ rr →
      (Integrable fun x => (ρ x : ℂ) * (((sq ρ δ n B₀ B₁ w j x - 1 / 3 : ℝ) : ℂ) * ex (Wf w j (th δ n 0 x) (th δ n 1 x)))) ∧
      (Integrable fun x => (ρ x : ℂ) * ex (Wf w j (th δ n 0 x) (th δ n 1 x))) ∧
      ov ρ δ n B₀ B₁ w j
        = (∫ x, (ρ x : ℂ) * (((sq ρ δ n B₀ B₁ w j x - 1 / 3 : ℝ) : ℂ) * ex (Wf w j (th δ n 0 x) (th δ n 1 x))))
          + (1 / 3) * ∫ x, (ρ x : ℂ) * ex (Wf w j (th δ n 0 x) (th δ n 1 x)) := by
    intro w hw
    have i1 : Integrable fun x => (ρ x : ℂ) * (((sq ρ δ n B₀ B₁ w j x - 1 / 3 : ℝ) : ℂ)
        * ex (Wf w j (th δ n 0 x) (th δ n 1 x))) := by
      refine int_mulC h (c := 32 * K / n) ?_ ?_
      · exact (Complex.continuous_ofReal.comp ((scont w hw).sub continuous_const)).mul (Wc w)
      · intro x
        rw [norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact (est w w hw hw x).1
    have i2 : Integrable fun x => (ρ x : ℂ) * ex (Wf w j (th δ n 0 x) (th δ n 1 x)) :=
      int_mulC h (c := 1) (Wc w) (fun x => (ex_norm _).le)
    refine ⟨i1, i2, ?_⟩
    rw [ov_eq, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    congr 1
    funext x
    push_cast
    ring
  constructor
  · rcases eq_or_ne z z' with rfl | hne
    · simp
    have hd : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨i1, i2, q⟩ := dec z hz
    obtain ⟨i1', i2', q'⟩ := dec z' hz'
    have P1 : ‖(∫ x, (ρ x : ℂ) * (((sq ρ δ n B₀ B₁ z j x - 1 / 3 : ℝ) : ℂ) * ex (Wf z j (th δ n 0 x) (th δ n 1 x))))
        - ∫ x, (ρ x : ℂ) * (((sq ρ δ n B₀ B₁ z' j x - 1 / 3 : ℝ) : ℂ) * ex (Wf z' j (th δ n 0 x) (th δ n 1 x)))‖
        ≤ 3 * (4 * (32 * K / n) * ‖z - z'‖) := by
      rw [← integral_sub i1 i1']
      simp only [← mul_sub]
      apply int_bound h
      intro x
      have key : ∀ (s s' : ℝ) (u u' : ℂ), ((s - 1 / 3 : ℝ) : ℂ) * u - ((s' - 1 / 3 : ℝ) : ℂ) * u'
          = ((s - s' : ℝ) : ℂ) * u + ((s' - 1 / 3 : ℝ) : ℂ) * (u - u') := by
        intro s s' u u'; push_cast; ring
      rw [key]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, ex_norm, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have a := (est z z' hz hz' x).2
      have b := (est z' z hz' hz x).1
      have c := (ex_lip _ _).trans (Wf_lip z z' j (th δ n 0 x) (th δ n 1 x))
      refine (add_le_add a (mul_le_mul b c (norm_nonneg _) (by positivity))).trans (le_of_eq (by ring))
    have P2 : ‖(1 / 3 : ℂ) * ((∫ x, (ρ x : ℂ) * ex (Wf z j (th δ n 0 x) (th δ n 1 x)))
          - ∫ x, (ρ x : ℂ) * ex (Wf z' j (th δ n 0 x) (th δ n 1 x))) - (GG z j - GG z' j)‖ ≤ ε * ‖z - z'‖ := by
      have c3 : ((3 * ‖z - z'‖ : ℝ) : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero]; positivity
      have Fc : ∀ w : Fin 3 → ℂ, Continuous (Function.uncurry fun p q => ex (Wf w j p q)) := fun w =>
        ex_cont.comp (Wf_cont w j)
      have H := hB (fun p q => (ex (Wf z j p q) - ex (Wf z' j p q)) / ((3 * ‖z - z'‖ : ℝ) : ℂ))
        (((Fc z).sub (Fc z')).div_const _).measurable
        (fun p q => by simp only [(Wf_per z j p q).1, (Wf_per z' j p q).1])
        (fun p q => by simp only [(Wf_per z j p q).2, (Wf_per z' j p q).2])
        (fun p q => by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
          exact (ex_lip _ _).trans (Wf_lip z z' j p q))
      have M := mean_quot _ _ (Fc z) (Fc z') ((3 * ‖z - z'‖ : ℝ) : ℂ)
      have I : (∫ x, (ρ x : ℂ) * ((ex (Wf z j (th δ n 0 x) (th δ n 1 x)) - ex (Wf z' j (th δ n 0 x) (th δ n 1 x)))
            / ((3 * ‖z - z'‖ : ℝ) : ℂ)))
          = ((∫ x, (ρ x : ℂ) * ex (Wf z j (th δ n 0 x) (th δ n 1 x)))
            - ∫ x, (ρ x : ℂ) * ex (Wf z' j (th δ n 0 x) (th δ n 1 x))) / ((3 * ‖z - z'‖ : ℝ) : ℂ) := by
        rw [← integral_sub i2 i2', ← integral_div]
        congr 1
        funext x
        ring
      rw [I, M, h.mass, ← GG_eq, ← GG_eq] at H
      have e : ∀ X Y c : ℂ, c ≠ 0 → X / c - ((3 : ℝ) : ℂ) * (Y / c) = ((1 / 3 : ℂ) * X - Y) * (3 / c) := by
        intro X Y c hc
        push_cast
        field_simp
      rw [e _ _ _ c3, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at H
      have t : ‖(3 : ℂ)‖ / (3 * ‖z - z'‖) = 1 / ‖z - z'‖ := by
        rw [show ‖(3 : ℂ)‖ = 3 by norm_num]; field_simp
      rw [t, mul_one_div, div_le_iff₀ hd] at H
      exact H
    have e : ∀ a b a' b' g : ℂ, (a + (1 / 3) * b - (a' + (1 / 3) * b')) - g
        = (a - a') + ((1 / 3) * (b - b') - g) := by
      intro a b a' b' g; ring
    rw [q, q', e]
    refine (norm_add_le _ _).trans ((add_le_add P1 P2).trans (le_of_eq (by ring)))
  · obtain ⟨i1, i2, q⟩ := dec 0 h0
    have P1 : ‖∫ x, (ρ x : ℂ) * (((sq ρ δ n B₀ B₁ 0 j x - 1 / 3 : ℝ) : ℂ) * ex (Wf 0 j (th δ n 0 x) (th δ n 1 x)))‖
        ≤ 3 * (32 * K / n) := by
      apply int_bound h
      intro x
      rw [norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (est 0 0 h0 h0 x).1
    have H := hB (fun p q => ex (Wf 0 j p q)) (ex_cont.comp (Wf_cont 0 j)).measurable
      (fun p q => (Wf_per 0 j p q).1) (fun p q => (Wf_per 0 j p q).2) (fun p q => (ex_norm _).le)
    have g0 : mean (fun p q => ex (Wf 0 j p q)) = 0 := by
      rw [← GG_eq, hC0]; rfl
    rw [g0, mul_zero, sub_zero] at H
    rw [q]
    refine (norm_add_le _ _).trans (add_le_add P1 ?_)
    rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    linarith

end

theorem fixed_point {ρ : E → ℝ} {v : E → E} {δ : ℝ} {a₀ B₀ B₁ : E → ℝ} {K : ℝ} (h : Admissible ρ v) (hδ : 0 < δ)
    (hg : Gauge v δ a₀ B₀ B₁ K)
    (hB : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ F : ℝ → ℝ → ℂ, Measurable (Function.uncurry F) →
      (∀ p q, F (p + 2 * Real.pi) q = F p q) → (∀ p q, F p (q + 2 * Real.pi) = F p q) → (∀ p q, ‖F p q‖ ≤ 1) →
      ‖(∫ x, (ρ x : ℂ) * F (th δ n 0 x) (th δ n 1 x)) - ((∫ x, ρ x : ℝ) : ℂ) * mean F‖ ≤ ε)
    (hC : ∀ z z' : Fin 3 → ℂ, ‖z‖ ≤ rr → ‖z'‖ ≤ rr → ∀ j,
      ‖(z j + 2 * Complex.I * GG z j) - (z' j + 2 * Complex.I * GG z' j)‖ ≤ (1 / 4) * ‖z - z'‖)
    (hC0 : GG 0 = 0) :
    ∃ (n : ℕ) (z : Fin 3 → ℂ), 1 ≤ n ∧ ‖z‖ ≤ rr ∧ (∀ k x, 1 / 4 ≤ et ρ δ n B₀ B₁ z k x) ∧
      ov ρ δ n B₀ B₁ z = 0 := by
  have hK := K_nonneg hg
  obtain ⟨N, hN⟩ := hB (1 / 400) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge (115200 * K)
  set n := N + M + 1 with hndef
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hnK : 115200 * K ≤ n := hM.trans (by exact_mod_cast (by omega : M ≤ n))
  have hq : K / n ≤ 1 / 115200 := by
    rw [div_le_iff₀ hn0]; linarith
  have hq0 : 0 ≤ K / n := by positivity
  have h16 : 16 * K / (n:ℝ) ≤ 1 / 12 := by
    rw [mul_div_assoc]; linarith
  have h32 : 32 * K / (n:ℝ) ≤ 1 / 3600 := by
    rw [mul_div_assoc]; linarith
  have h320 : 0 ≤ 32 * K / (n:ℝ) := by positivity
  have est := fun (z z' : Fin 3 → ℂ) (hz : ‖z‖ ≤ rr) (hz' : ‖z'‖ ≤ rr) (j : Fin 3) =>
    ov_est h hg hn h16 (ε := 1 / 400) (hN n (by omega)) hC0 hz hz' j
  set T : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z j => z j + 2 * Complex.I * ov ρ δ n B₀ B₁ z j with hT
  set s : Set (Fin 3 → ℂ) := Metric.closedBall 0 rr with hs
  have mem : ∀ z, z ∈ s ↔ ‖z‖ ≤ rr := fun z => mem_closedBall_zero_iff
  have rr0 : (0 : ℝ) ≤ rr := by unfold rr; norm_num
  have h0 : ‖(0 : Fin 3 → ℂ)‖ ≤ rr := by rw [norm_zero]; exact rr0
  have n2 : ‖2 * Complex.I‖ = 2 := by simp
  have lip : ∀ z z', ‖z‖ ≤ rr → ‖z'‖ ≤ rr → ‖T z - T z'‖ ≤ (1 / 2) * ‖z - z'‖ := by
    intro z z' hz hz'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have a := hC z z' hz hz' j
    have b := (est z z' hz hz' j).1
    have c : (12 * (32 * K / n) + 1 / 400) * ‖z - z'‖ ≤ (1 / 8) * ‖z - z'‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith
    have e : (T z - T z') j = ((z j + 2 * Complex.I * GG z j) - (z' j + 2 * Complex.I * GG z' j))
        + 2 * Complex.I * ((ov ρ δ n B₀ B₁ z j - ov ρ δ n B₀ B₁ z' j) - (GG z j - GG z' j)) := by
      simp only [hT, Pi.sub_apply]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (2 * Complex.I), n2]
    linarith
  have T0 : ‖T 0‖ ≤ rr / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have b := (est 0 0 h0 h0 j).2
    have e : T 0 j = 2 * Complex.I * ov ρ δ n B₀ B₁ 0 j := by
      simp [hT]
    rw [e, norm_mul, n2]
    unfold rr
    linarith
  have maps : Set.MapsTo T s s := by
    intro z hz
    rw [mem] at hz ⊢
    have a := lip z 0 hz h0
    rw [sub_zero] at a
    have b := norm_le_norm_sub_add (T z) (T 0)
    linarith
  have contr : ContractingWith (1 / 2) (maps.restrict T s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have := lip a.1 b.1 ((mem _).1 a.2) ((mem _).1 b.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨z, hz, hfix, -⟩ := contr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) maps
    (x := 0) ((mem _).2 h0) (edist_ne_top _ _)
  rw [mem] at hz
  refine ⟨n, z, hn, hz, ?_, ?_⟩
  · intro k x
    have a := abs_le.1 ((et_est h hg hn hz hz k x).1.trans h16)
    linarith [a.1]
  · funext j
    have a : z j + 2 * Complex.I * ov ρ δ n B₀ B₁ z j = z j := congrFun hfix j
    have b : 2 * Complex.I * ov ρ δ n B₀ B₁ z j = 0 := by
      linear_combination a
    exact (mul_eq_zero.1 b).resolve_left (by simp)

end PD

namespace PE

open MeasureTheory

/-! ### Bounded C¹ functions -/

lemma pd_of {g : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (h : HasFDerivAt g L x) (i : Fin 3) :
    pd i g x = L (Pi.single i 1) := by
  rw [pd, h.fderiv]

lemma dAt {g : E → ℝ} (h : ContDiff ℝ 1 g) (x : E) : HasFDerivAt g (fderiv ℝ g x) x :=
  (h.differentiable one_ne_zero x).hasFDerivAt

lemma pd_comp {g : E → ℝ} (h : ContDiff ℝ 1 g) {φ : ℝ → ℝ} {φ' : ℝ} {x : E} (hφ : HasDerivAt φ φ' (g x))
    (i : Fin 3) : pd i (fun y => φ (g y)) x = φ' * pd i g x := by
  have := hφ.comp_hasFDerivAt x (dAt h x)
  rw [show (fun y => φ (g y)) = φ ∘ g from rfl, pd_of this]
  rfl

lemma pd_add {g h : E → ℝ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (i : Fin 3) (x : E) :
    pd i (fun y => g y + h y) x = pd i g x + pd i h x := by
  rw [pd_of ((dAt hg x).fun_add (dAt hh x))]
  rfl

lemma pd_sub {g h : E → ℝ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (i : Fin 3) (x : E) :
    pd i (fun y => g y - h y) x = pd i g x - pd i h x := by
  rw [pd_of ((dAt hg x).fun_sub (dAt hh x))]
  rfl

lemma pd_mul {g h : E → ℝ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (i : Fin 3) (x : E) :
    pd i (fun y => g y * h y) x = g x * pd i h x + h x * pd i g x := by
  rw [pd_of ((dAt hg x).fun_mul (dAt hh x))]
  rfl

lemma pd_const (c : ℝ) (i : Fin 3) (x : E) : pd i (fun _ => c) x = 0 := by
  simp [pd]

/-- C¹ with bounded partial derivatives. -/
def BD (g : E → ℝ) : Prop := ContDiff ℝ 1 g ∧ ∃ M, ∀ x i, |pd i g x| ≤ M

/-- `BD` and bounded. -/
def BC (g : E → ℝ) : Prop := BD g ∧ ∃ M, ∀ x, |g x| ≤ M

lemma BC.cd {g : E → ℝ} (h : BC g) : ContDiff ℝ 1 g := h.1.1

lemma BC.const (c : ℝ) : BC (fun _ => c) :=
  ⟨⟨contDiff_const, 0, fun x i => by simp [pd_const]⟩, |c|, fun _ => le_rfl⟩

lemma BD.add {g h : E → ℝ} (hg : BD g) (hh : BD h) : BD (fun x => g x + h x) := by
  obtain ⟨cg, M, hM⟩ := hg
  obtain ⟨ch, N, hN⟩ := hh
  refine ⟨cg.add ch, M + N, fun x i => ?_⟩
  rw [pd_add cg ch]
  exact (abs_add_le _ _).trans (add_le_add (hM x i) (hN x i))

lemma BD.sub {g h : E → ℝ} (hg : BD g) (hh : BD h) : BD (fun x => g x - h x) := by
  obtain ⟨cg, M, hM⟩ := hg
  obtain ⟨ch, N, hN⟩ := hh
  refine ⟨cg.sub ch, M + N, fun x i => ?_⟩
  rw [pd_sub cg ch]
  exact (abs_sub _ _).trans (add_le_add (hM x i) (hN x i))

lemma BC.add {g h : E → ℝ} (hg : BC g) (hh : BC h) : BC (fun x => g x + h x) := by
  obtain ⟨dg, M, hM⟩ := hg
  obtain ⟨dh, N, hN⟩ := hh
  exact ⟨dg.add dh, M + N, fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hN x))⟩

lemma BC.sub {g h : E → ℝ} (hg : BC g) (hh : BC h) : BC (fun x => g x - h x) := by
  obtain ⟨dg, M, hM⟩ := hg
  obtain ⟨dh, N, hN⟩ := hh
  exact ⟨dg.sub dh, M + N, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩

lemma BC.mul {g h : E → ℝ} (hg : BC g) (hh : BC h) : BC (fun x => g x * h x) := by
  obtain ⟨⟨cg, M', hM'⟩, M, hM⟩ := hg
  obtain ⟨⟨ch, N', hN'⟩, N, hN⟩ := hh
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  refine ⟨⟨cg.mul ch, M * N' + N * M', fun x i => ?_⟩, M * N, fun x => ?_⟩
  · rw [pd_mul cg ch]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hM x) (hN' x i) (abs_nonneg _) hM0
    · rw [abs_mul]; exact mul_le_mul (hN x) (hM' x i) (abs_nonneg _) hN0
  · rw [abs_mul]; exact mul_le_mul (hM x) (hN x) (abs_nonneg _) hM0

lemma BC.inv {g : E → ℝ} (hg : BC g) {c : ℝ} (hc : 0 < c) (h : ∀ x, c ≤ g x) : BC (fun x => (g x)⁻¹) := by
  obtain ⟨⟨cg, M, hM⟩, _⟩ := hg
  have hne : ∀ x, g x ≠ 0 := fun x => (hc.trans_le (h x)).ne'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  refine ⟨⟨cg.inv hne, M / c ^ 2, fun x i => ?_⟩, c⁻¹, fun x => ?_⟩
  · rw [pd_comp cg (hasDerivAt_inv (hne x)), neg_mul, abs_neg, abs_mul, abs_inv, abs_pow,
      div_eq_inv_mul]
    have : c ≤ |g x| := (h x).trans (le_abs_self _)
    exact mul_le_mul (by gcongr) (hM x i) (abs_nonneg _) (by positivity)
  · rw [abs_inv]
    exact inv_anti₀ hc ((h x).trans (le_abs_self _))

lemma BC.trig {g : E → ℝ} (hg : BD g) : BC (fun x => Real.cos (g x)) ∧ BC (fun x => Real.sin (g x)) := by
  obtain ⟨cg, M, hM⟩ := hg
  refine ⟨⟨⟨Real.contDiff_cos.comp cg, M, fun x i => ?_⟩, 1, fun x => Real.abs_cos_le_one _⟩,
    ⟨⟨Real.contDiff_sin.comp cg, M, fun x i => ?_⟩, 1, fun x => Real.abs_sin_le_one _⟩⟩
  · rw [pd_comp cg (Real.hasDerivAt_cos _), abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hM x i)
  · rw [pd_comp cg (Real.hasDerivAt_sin _), abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hM x i)

/-! ### The profile and the phases -/

lemma f_pos (δ s : ℝ) : 0 < f δ s := Real.rpow_pos_of_pos (by positivity) _

lemma f_le_one {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : f δ s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg s]) (by linarith)

lemma f_smooth (δ : ℝ) : ContDiff ℝ 1 (f δ) :=
  ContDiff.rpow_const_of_ne (by fun_prop) (fun s => by positivity)

lemma f_deriv {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : ∃ d, HasDerivAt (f δ) d s ∧ |d| ≤ (1 + δ) * f δ s := by
  have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  have h2 := h1.rpow_const (p := -(1 + δ) / 2) (Or.inl hpos.ne')
  refine ⟨_, h2, ?_⟩
  rw [Real.rpow_sub_one hpos.ne']
  have e : 2 * s * (-(1 + δ) / 2) * ((1 + s ^ 2) ^ (-(1 + δ) / 2) / (1 + s ^ 2))
      = -((1 + δ) * f δ s * (s / (1 + s ^ 2))) := by
    unfold f; ring
  have h3 : |s / (1 + s ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
  have h4 : 0 ≤ (1 + δ) * f δ s := mul_nonneg (by linarith) (f_pos _ _).le
  rw [e, abs_neg, abs_mul, abs_of_nonneg h4]
  exact mul_le_of_le_one_right h4 h3

lemma th_hasFDeriv (δ : ℝ) (n : ℕ) (i : Fin 3) (x : E) :
    HasFDerivAt (th δ n i) (((n : ℝ) * f δ (x i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
  have hc : Continuous (f δ) := (f_smooth δ).continuous
  have h1 : HasDerivAt (tau δ) (f δ (x i)) (x i) :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h2 := h1.const_mul (n : ℝ)
  exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t => (n : ℝ) * tau δ t) (f := fun y : E => y i) x h2
    (hasFDerivAt_apply i x)

lemma pd_th (δ : ℝ) (n : ℕ) (i j : Fin 3) (x : E) :
    pd j (th δ n i) x = if i = j then (n : ℝ) * f δ (x i) else 0 := by
  rw [pd_of (th_hasFDeriv δ n i x)]
  simp [Pi.single_apply]

lemma th_BD {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (i : Fin 3) : BD (th δ n i) := by
  refine ⟨?_, n, fun x j => ?_⟩
  · have htau : ContDiff ℝ 1 (tau δ) := by
      have hc : Continuous (f δ) := (f_smooth δ).continuous
      have h1 : ∀ s, HasDerivAt (tau δ) (f δ s) s := fun s =>
        intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
          hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
      rw [contDiff_one_iff_deriv]
      refine ⟨fun s => (h1 s).differentiableAt, ?_⟩
      rw [show deriv (tau δ) = f δ from funext fun s => (h1 s).deriv]
      exact hc
    exact contDiff_const.mul (htau.comp (contDiff_apply ℝ ℝ i))
  · rw [pd_th]
    split
    · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (f_pos _ _).le)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (f_le_one hδ _)
    · simp

/-! ### The trigonometric perturbations -/

noncomputable def H (w : ℂ) (p : ℝ) : ℝ := w.re * Real.cos p + w.im * Real.sin p
noncomputable def H' (w : ℂ) (p : ℝ) : ℝ := w.im * Real.cos p - w.re * Real.sin p

lemma H_eq (w : ℂ) (p : ℝ) : (w * Complex.exp (-Complex.I * p)).re = H w p := by
  have e : -Complex.I * (p : ℂ) = ((-p : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp [H, Real.cos, Real.sin]

lemma H'_le (w : ℂ) (p : ℝ) : |H' w p| ≤ ‖w‖ := by
  have h : H' w p = (w * Complex.exp (-Complex.I * p)).im := by
    have e : -Complex.I * (p : ℂ) = ((-p : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp [H', Real.cos, Real.sin]; ring
  rw [h]
  refine (Complex.abs_im_le_norm _).trans ?_
  have e : -Complex.I * (p : ℂ) = ((-p : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma H_deriv (w : ℂ) (p : ℝ) : HasDerivAt (H w) (H' w p) p := by
  have h := ((Real.hasDerivAt_cos p).const_mul w.re).add ((Real.hasDerivAt_sin p).const_mul w.im)
  have e : H' w p = w.re * -Real.sin p + w.im * Real.cos p := by unfold H'; ring
  rw [e]
  exact h

lemma H_BD (w : ℂ) {g : E → ℝ} (hg : BD g) : BD (fun x => H w (g x)) :=
  ((BC.const w.re).mul (BC.trig hg).1 |>.add ((BC.const w.im).mul (BC.trig hg).2)).1

lemma H'_BC (w : ℂ) {g : E → ℝ} (hg : BD g) : BC (fun x => H' w (g x)) :=
  ((BC.const w.im).mul (BC.trig hg).1).sub ((BC.const w.re).mul (BC.trig hg).2)

noncomputable def Pf (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) : ℝ :=
  1 + H' (z 0) (th δ n 0 x) + H' (z 2) (th δ n 0 x - th δ n 1 x)
noncomputable def Qf (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) : ℝ :=
  0 - H' (z 2) (th δ n 0 x - th δ n 1 x)
noncomputable def Rf (δ : ℝ) (n : ℕ) (z : Fin 3 → ℂ) (x : E) : ℝ := 1 + H' (z 1) (th δ n 1 x)

section
variable {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (z : Fin 3 → ℂ)
include hδ

lemma Pf_BC : BC (Pf δ n z) :=
  ((BC.const 1).add (H'_BC _ (th_BD hδ n 0))).add (H'_BC _ ((th_BD hδ n 0).sub (th_BD hδ n 1)))

lemma Qf_BC : BC (Qf δ n z) :=
  (BC.const 0).sub (H'_BC _ ((th_BD hδ n 0).sub (th_BD hδ n 1)))

lemma Rf_BC : BC (Rf δ n z) := (BC.const 1).add (H'_BC _ (th_BD hδ n 1))

lemma bb_eq : bb δ n z = fun x => th δ n 0 x + H (z 0) (th δ n 0 x) + H (z 2) (th δ n 0 x - th δ n 1 x) := by
  funext x
  have e : (th δ n 0 x : ℂ) - (th δ n 1 x : ℂ) = ((th δ n 0 x - th δ n 1 x : ℝ) : ℂ) := by push_cast; ring
  unfold bb bA
  rw [e, H_eq, H_eq]

lemma cc_eq : cc δ n z = fun x => th δ n 1 x + H (z 1) (th δ n 1 x) := by
  funext x
  unfold cc cA
  rw [H_eq]

lemma bb_BD : BD (bb δ n z) := by
  rw [bb_eq hδ]
  exact ((th_BD hδ n 0).add (H_BD _ (th_BD hδ n 0))).add (H_BD _ ((th_BD hδ n 0).sub (th_BD hδ n 1)))

lemma cc_BD : BD (cc δ n z) := by
  rw [cc_eq hδ]
  exact (th_BD hδ n 1).add (H_BD _ (th_BD hδ n 1))

lemma pd_bb (j : Fin 3) (x : E) :
    pd j (bb δ n z) x = Pf δ n z x * pd j (th δ n 0) x + Qf δ n z x * pd j (th δ n 1) x := by
  have h0 := th_BD hδ n 0
  have h1 := th_BD hδ n 1
  have hd := h0.sub h1
  have a := H_BD (z 0) h0
  have b := H_BD (z 2) hd
  rw [bb_eq hδ, pd_add (h0.add a).1 b.1, pd_add h0.1 a.1,
    pd_comp h0.1 (H_deriv _ _),
    pd_comp (g := fun y => th δ n 0 y - th δ n 1 y) hd.1 (H_deriv _ _), pd_sub h0.1 h1.1]
  unfold Pf Qf
  ring

lemma pd_cc (j : Fin 3) (x : E) : pd j (cc δ n z) x = Rf δ n z x * pd j (th δ n 1) x := by
  have h1 := th_BD hδ n 1
  rw [cc_eq hδ, pd_add h1.1 (H_BD (z 1) h1).1, pd_comp h1.1 (H_deriv _ _)]
  unfold Rf
  ring

end

lemma z_le {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (k : Fin 3) (p : ℝ) : |H' (z k) p| ≤ 1 / 100 :=
  (H'_le _ _).trans ((norm_le_pi_norm z k).trans (le_of_le_of_eq hz rfl))

lemma Pf_ge (δ : ℝ) (n : ℕ) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (x : E) : (1 / 2 : ℝ) ≤ Pf δ n z x := by
  have h0 := abs_le.mp (z_le hz 0 (th δ n 0 x))
  have h2 := abs_le.mp (z_le hz 2 (th δ n 0 x - th δ n 1 x))
  unfold Pf; linarith [h0.1, h2.1]

lemma Rf_ge (δ : ℝ) (n : ℕ) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr) (x : E) : (1 / 2 : ℝ) ≤ Rf δ n z x := by
  have h1 := abs_le.mp (z_le hz 1 (th δ n 1 x))
  unfold Rf; linarith [h1.1]

/-! ### `B i / f` is bounded with bounded derivative -/

lemma quot_BC {δ K : ℝ} (hδ : 0 < δ) (j : Fin 3) {B : E → ℝ} (hB : ContDiff ℝ 1 B)
    (bd : ∀ x, |B x| ≤ K * f δ (x j)) (dbd : ∀ x i, |pd i B x| ≤ K * f δ (x j)) :
    BC (fun x => B x * (f δ (x j))⁻¹) := by
  have hf : ContDiff ℝ 1 (fun x : E => f δ (x j)) := (f_smooth δ).comp (contDiff_apply ℝ ℝ j)
  have hfi : ContDiff ℝ 1 (fun x : E => (f δ (x j))⁻¹) := hf.inv (fun x => (f_pos _ _).ne')
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bd 0)) (f_pos _ _)
  have h0 : ∀ x, |B x * (f δ (x j))⁻¹| ≤ K := fun x => by
    rw [abs_mul, abs_inv, abs_of_pos (f_pos _ _), ← div_eq_mul_inv, div_le_iff₀ (f_pos _ _)]
    exact bd x
  refine ⟨⟨hB.mul hfi, K * (1 + δ) + K, fun x i => ?_⟩, K, h0⟩
  have hp := f_pos δ (x j)
  obtain ⟨d, hd, hdle⟩ := f_deriv hδ (x j)
  have hg : HasDerivAt (fun t => (f δ t)⁻¹) (-d / (f δ (x j)) ^ 2) (x j) := hd.fun_inv hp.ne'
  have e : pd i (fun y : E => (f δ (y j))⁻¹) x = -d / (f δ (x j)) ^ 2 * pd i (fun y : E => y j) x :=
    pd_comp (g := fun y : E => y j) (contDiff_apply ℝ ℝ j) hg i
  have e1 : |pd i (fun y : E => y j) x| ≤ 1 := by
    rw [pd_of (hasFDerivAt_apply j x)]
    simp only [ContinuousLinearMap.proj_apply, Pi.single_apply]
    split <;> simp
  rw [pd_mul hB hfi, e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h2 : B x * (-d / (f δ (x j)) ^ 2 * pd i (fun y : E => y j) x)
        = (B x * (f δ (x j))⁻¹) * (-d * (f δ (x j))⁻¹) * pd i (fun y : E => y j) x := by
      field_simp
    have h3 : |-d * (f δ (x j))⁻¹| ≤ 1 + δ := by
      rw [abs_mul, abs_neg, abs_inv, abs_of_pos hp, ← div_eq_mul_inv, div_le_iff₀ hp]
      exact hdle
    rw [h2, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) e1).trans
      (mul_le_mul (h0 x) h3 (abs_nonneg _) hK)
  · rw [abs_mul, abs_inv, abs_of_pos hp, inv_mul_eq_div, div_le_iff₀ hp]
    exact dbd x i

/-! ### beta -/

section
variable {v : E → E} {δ : ℝ} {a₀ B₀ B₁ : E → ℝ} {K : ℝ} (hδ : 0 < δ) (hg : Gauge v δ a₀ B₀ B₁ K)
  {n : ℕ} (hn : 1 ≤ n) {z : Fin 3 → ℂ} (hz : ‖z‖ ≤ rr)
include hδ hg hn hz

lemma be1_eq (x : E) : be1 δ n B₀ z x = (B₀ x * (f δ (x 0))⁻¹ * (n : ℝ)⁻¹) * (Pf δ n z x)⁻¹ := by
  have : (n : ℝ) ≠ 0 := by positivity
  have := (f_pos δ (x 0)).ne'
  have : Pf δ n z x ≠ 0 := by have := Pf_ge δ n hz x; positivity
  unfold be1
  rw [pd_bb hδ, pd_th, pd_th, if_pos rfl, if_neg (by decide)]
  field_simp
  ring

lemma be2_eq (x : E) : be2 δ n B₀ B₁ z x
    = (B₁ x * (f δ (x 1))⁻¹ * (n : ℝ)⁻¹ - be1 δ n B₀ z x * Qf δ n z x) * (Rf δ n z x)⁻¹ := by
  have : (n : ℝ) ≠ 0 := by positivity
  have := (f_pos δ (x 1)).ne'
  have : Rf δ n z x ≠ 0 := by have := Rf_ge δ n hz x; positivity
  unfold be2
  rw [pd_bb hδ, pd_cc hδ, pd_th, pd_th, if_neg (by decide), if_pos rfl]
  field_simp
  ring

lemma be1_BC : BC (be1 δ n B₀ z) := by
  rw [funext (be1_eq hδ hg hn hz)]
  exact ((quot_BC hδ 0 hg.hB₀ hg.bd₀ hg.dbd₀).mul (BC.const _)).mul
    ((Pf_BC hδ n z).inv (by norm_num) (Pf_ge δ n hz))

lemma be2_BC : BC (be2 δ n B₀ B₁ z) := by
  rw [funext (be2_eq hδ hg hn hz)]
  exact (((quot_BC hδ 1 hg.hB₁ hg.bd₁ hg.dbd₁).mul (BC.const _)).sub
    ((be1_BC hδ hg hn hz).mul (Qf_BC hδ n z))).mul
    ((Rf_BC hδ n z).inv (by norm_num) (Rf_ge δ n hz))

lemma be_bb_0 (x : E) : be1 δ n B₀ z x * pd 0 (bb δ n z) x + be2 δ n B₀ B₁ z x * pd 0 (cc δ n z) x = B₀ x := by
  have h : pd 0 (bb δ n z) x ≠ 0 := by
    have : (0 : ℝ) < n := by positivity
    have := f_pos δ (x 0)
    have : 0 < Pf δ n z x := by have := Pf_ge δ n hz x; linarith
    rw [pd_bb hδ, pd_th, pd_th, if_pos rfl, if_neg (by decide), mul_zero, add_zero]
    positivity
  have h2 : pd 0 (cc δ n z) x = 0 := by rw [pd_cc hδ, pd_th, if_neg (by decide), mul_zero]
  rw [h2, mul_zero, add_zero, be1, div_mul_cancel₀ _ h]

lemma be_bb_1 (x : E) : be1 δ n B₀ z x * pd 1 (bb δ n z) x + be2 δ n B₀ B₁ z x * pd 1 (cc δ n z) x = B₁ x := by
  have h : pd 1 (cc δ n z) x ≠ 0 := by
    have : (0 : ℝ) < n := by positivity
    have := f_pos δ (x 1)
    have : 0 < Rf δ n z x := by have := Rf_ge δ n hz x; linarith
    rw [pd_cc hδ, pd_th, if_pos rfl]
    positivity
  rw [be2, div_mul_cancel₀ _ h]
  ring

lemma be_bb_2 (x : E) : be1 δ n B₀ z x * pd 2 (bb δ n z) x + be2 δ n B₀ B₁ z x * pd 2 (cc δ n z) x = 0 := by
  have h1 : pd 2 (bb δ n z) x = 0 := by
    rw [pd_bb hδ, pd_th, pd_th, if_neg (by decide), if_neg (by decide), mul_zero, mul_zero, add_zero]
  have h2 : pd 2 (cc δ n z) x = 0 := by rw [pd_cc hδ, pd_th, if_neg (by decide), mul_zero]
  rw [h1, h2, mul_zero, mul_zero, add_zero]

end

/-! ### Assembly -/

lemma int_mul_BC {ρ g : E → ℝ} (hρ : Integrable ρ) (hg : BC g) : Integrable (fun x => ρ x * g x) := by
  obtain ⟨⟨c, _⟩, M, hM⟩ := hg
  exact hρ.mul_bdd c.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hM)

theorem assemble {ρ : E → ℝ} {v : E → E} {δ : ℝ} {a₀ B₀ B₁ : E → ℝ} {K : ℝ} {n : ℕ} {z : Fin 3 → ℂ}
    (h : Admissible ρ v) (hδ : 0 < δ) (hg : Gauge v δ a₀ B₀ B₁ K) (hn : 1 ≤ n) (hz : ‖z‖ ≤ rr)
    (he : ∀ k x, 1/4 ≤ et ρ δ n B₀ B₁ z k x) (ho : ov ρ δ n B₀ B₁ z = 0) : Representable ρ v := by
  have hρ := h.integrable_ρ
  have b1 := be1_BC hδ hg hn hz
  have b2 := be2_BC hδ hg hn hz
  have bbD := bb_BD hδ n z
  have ccD := cc_BD hδ n z
  set κ1 := ka1 ρ δ n B₀ z with hκ1
  set κ2 := ka2 ρ δ n B₀ B₁ z with hκ2
  set η := et ρ δ n B₀ B₁ z with hη
  set χ := ch ρ δ n a₀ B₀ B₁ z with hχ
  have η0 : η 0 = fun x => κ1 + be1 δ n B₀ z x := rfl
  have η1 : η 1 = fun x => κ2 + be2 δ n B₀ B₁ z x := rfl
  have η2 : η 2 = fun x => 1 - (κ1 + be1 δ n B₀ z x) - (κ2 + be2 δ n B₀ B₁ z x) := rfl
  have ηBC : ∀ k, BC (η k) := by
    intro k
    fin_cases k
    · exact (BC.const κ1).add b1
    · exact (BC.const κ2).add b2
    · exact ((BC.const 1).sub ((BC.const κ1).add b1)).sub ((BC.const κ2).add b2)
  have ηpos : ∀ k x, 0 < η k x := fun k x => lt_of_lt_of_le (by norm_num) (he k x)
  have ηsum : ∀ x, ∑ k, η k x = 1 := fun x => by
    rw [Fin.sum_univ_three, η0, η1, η2]; ring
  -- phases
  set a : E → ℝ := fun x => a₀ x - κ1 * bb δ n z x - κ2 * cc δ n z x with ha
  have χ0 : χ 0 = fun x => a x + bb δ n z x := rfl
  have χ1 : χ 1 = fun x => a x + cc δ n z x := rfl
  have χ2 : χ 2 = a := rfl
  have ac : ContDiff ℝ 1 a :=
    (hg.ha.sub (contDiff_const.mul bbD.1)).sub (contDiff_const.mul ccD.1)
  have χc : ∀ k, ContDiff ℝ 1 (χ k) := by
    intro k
    fin_cases k
    · exact ac.add bbD.1
    · exact ac.add ccD.1
    · exact ac
  have pda : ∀ i x, pd i a x = pd i a₀ x - κ1 * pd i (bb δ n z) x - κ2 * pd i (cc δ n z) x := by
    intro i x
    have h1 : ContDiff ℝ 1 (fun x => κ1 * bb δ n z x) := contDiff_const.mul bbD.1
    have h2 : ContDiff ℝ 1 (fun x => κ2 * cc δ n z x) := contDiff_const.mul ccD.1
    rw [ha, pd_sub (g := fun x => a₀ x - κ1 * bb δ n z x) (hg.ha.sub h1) h2, pd_sub hg.ha h1,
      pd_mul contDiff_const bbD.1, pd_mul contDiff_const ccD.1, pd_const, pd_const]
    ring
  have pd0 : ∀ i x, pd i (χ 0) x = pd i a x + pd i (bb δ n z) x := fun i x => by
    rw [χ0, pd_add ac bbD.1]
  have pd1 : ∀ i x, pd i (χ 1) x = pd i a x + pd i (cc δ n z) x := fun i x => by
    rw [χ1, pd_add ac ccD.1]
  have va : ∀ i x, pd i a₀ x + (be1 δ n B₀ z x * pd i (bb δ n z) x
      + be2 δ n B₀ B₁ z x * pd i (cc δ n z) x) = v x i := by
    intro i x
    fin_cases i
    · change pd 0 a₀ x + (be1 δ n B₀ z x * pd 0 (bb δ n z) x
        + be2 δ n B₀ B₁ z x * pd 0 (cc δ n z) x) = v x 0
      rw [be_bb_0 hδ hg hn hz, hg.eq₀]
    · change pd 1 a₀ x + (be1 δ n B₀ z x * pd 1 (bb δ n z) x
        + be2 δ n B₀ B₁ z x * pd 1 (cc δ n z) x) = v x 1
      rw [be_bb_1 hδ hg hn hz, hg.eq₁]
    · change pd 2 a₀ x + (be1 δ n B₀ z x * pd 2 (bb δ n z) x
        + be2 δ n B₀ B₁ z x * pd 2 (cc δ n z) x) = v x 2
      rw [be_bb_2 hδ hg hn hz, hg.eq₂, add_zero]
  have current : ∀ i x, ∑ k, η k x * pd i (χ k) x = v x i := by
    intro i x
    rw [Fin.sum_univ_three, pd0, pd1, χ2, η0, η1, η2, ← va i x, pda]
    ring
  -- boundedness of the phase gradients minus v
  have χbd : ∀ k, ∃ M, ∀ x i, |pd i (χ k) x - v x i| ≤ M := by
    obtain ⟨Mb, hMb⟩ := bbD.2
    obtain ⟨Mc, hMc⟩ := ccD.2
    have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hg.bd₀ 0)) (f_pos _ _)
    have hB : ∀ x i, |v x i - pd i a₀ x| ≤ K := by
      intro x i
      fin_cases i
      · change |v x 0 - pd 0 a₀ x| ≤ K
        rw [hg.eq₀, add_sub_cancel_left]
        exact (hg.bd₀ x).trans (mul_le_of_le_one_right hK (f_le_one hδ _))
      · change |v x 1 - pd 1 a₀ x| ≤ K
        rw [hg.eq₁, add_sub_cancel_left]
        exact (hg.bd₁ x).trans (mul_le_of_le_one_right hK (f_le_one hδ _))
      · change |v x 2 - pd 2 a₀ x| ≤ K
        rw [hg.eq₂, sub_self, abs_zero]
        exact hK
    have key : ∀ (c d : ℝ) x i, |pd i a x + (c * pd i (bb δ n z) x + d * pd i (cc δ n z) x) - v x i|
        ≤ K + (|c - κ1| * Mb + |d - κ2| * Mc) := by
      intro c d x i
      have e : pd i a x + (c * pd i (bb δ n z) x + d * pd i (cc δ n z) x) - v x i
          = -(v x i - pd i a₀ x) + ((c - κ1) * pd i (bb δ n z) x + (d - κ2) * pd i (cc δ n z) x) := by
        rw [pda]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hB x i) ?_)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMb x i) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMc x i) (abs_nonneg _)
    intro k
    fin_cases k
    · refine ⟨K + (|1 - κ1| * Mb + |0 - κ2| * Mc), fun x i => ?_⟩
      change |pd i (χ 0) x - v x i| ≤ _
      have := key 1 0 x i
      rwa [one_mul, zero_mul, add_zero, ← pd0] at this
    · refine ⟨K + (|0 - κ1| * Mb + |1 - κ2| * Mc), fun x i => ?_⟩
      change |pd i (χ 1) x - v x i| ≤ _
      have := key 0 1 x i
      rwa [one_mul, zero_mul, zero_add, ← pd1] at this
    · refine ⟨K + (|0 - κ1| * Mb + |0 - κ2| * Mc), fun x i => ?_⟩
      change |pd i a x - v x i| ≤ _
      have := key 0 0 x i
      rwa [zero_mul, zero_mul, add_zero, add_zero] at this
  -- normalisation
  have I1 := int_mul_BC hρ b1
  have I2 := int_mul_BC hρ b2
  have mass : ∀ k, ∫ x, ρ x * η k x = 1 := by
    have m0 : ∫ x, ρ x * η 0 x = 1 := by
      have e : (fun x => ρ x * η 0 x) = fun x => κ1 * ρ x + ρ x * be1 δ n B₀ z x := by
        funext x; rw [η0]; ring
      rw [e, integral_add (hρ.const_mul _) I1, integral_const_mul, h.mass, hκ1, ka1]; ring
    have m1 : ∫ x, ρ x * η 1 x = 1 := by
      have e : (fun x => ρ x * η 1 x) = fun x => κ2 * ρ x + ρ x * be2 δ n B₀ B₁ z x := by
        funext x; rw [η1]; ring
      rw [e, integral_add (hρ.const_mul _) I2, integral_const_mul, h.mass, hκ2, ka2]; ring
    have m2 : ∫ x, ρ x * η 2 x = 1 := by
      have e : (fun x => ρ x * η 2 x) = fun x => ρ x - ρ x * η 0 x - ρ x * η 1 x := by
        funext x; rw [η2, η0, η1]; ring
      have J0 := int_mul_BC hρ (ηBC 0)
      have J1 := int_mul_BC hρ (ηBC 1)
      rw [e, integral_sub (f := fun x => ρ x - ρ x * η 0 x) (hρ.sub J0) J1, integral_sub hρ J0,
        h.mass, m0, m1]
      norm_num
    intro k
    fin_cases k
    exacts [m0, m1, m2]
  -- the orbitals
  have ρc : ContDiff ℝ 1 ρ := h.smooth_ρ.of_le (by exact_mod_cast le_top)
  have sρc : ContDiff ℝ 1 (fun y => √(ρ y)) := ρc.sqrt (fun x => (h.pos x).ne')
  set s : Fin 3 → E → ℝ := fun k x => √(ρ x * η k x) with hs
  have sc : ∀ k, ContDiff ℝ 1 (s k) := fun k =>
    (ρc.mul (ηBC k).cd).sqrt (fun x => (mul_pos (h.pos x) (ηpos k x)).ne')
  set φ : Fin 3 → E → ℂ := fun k => orbital ρ (η k) (χ k) with hφ
  have φe : ∀ k x, φ k x = (s k x : ℂ) * Complex.exp (Complex.I * (χ k x : ℝ)) := fun k x => rfl
  set g : Fin 3 → Fin 3 → E → ℂ := fun k i x =>
    (((pd i (s k) x : ℝ) : ℂ) + (s k x : ℂ) * (Complex.I * ((pd i (χ k) x : ℝ) : ℂ))) *
      Complex.exp (Complex.I * (χ k x : ℝ)) with hgdef
  have dφ : ∀ k x, HasFDerivAt (φ k)
      ((s k x : ℂ) • (Complex.exp (Complex.I * (χ k x : ℝ)) • (Complex.I •
          (Complex.ofRealCLM.comp (fderiv ℝ (χ k) x))))
        + Complex.exp (Complex.I * (χ k x : ℝ)) • (Complex.ofRealCLM.comp (fderiv ℝ (s k) x))) x := by
    intro k x
    have h1 : HasFDerivAt (fun y => (s k y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (s k) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (dAt (sc k) x)
    have h2 : HasFDerivAt (fun y => (χ k y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (χ k) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (dAt (χc k) x)
    exact h1.mul (h2.const_mul Complex.I).cexp
  have pdφ : ∀ k i x, fderiv ℝ (φ k) x (Pi.single i 1) = g k i x := by
    intro k i x
    rw [(dφ k x).fderiv]
    simp only [hgdef, pd, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  have sφ : ∀ k, Continuous (φ k) := fun k =>
    continuous_iff_continuousAt.mpr fun x => (dφ k x).continuousAt
  have gc : ∀ k i, Continuous (g k i) := by
    intro k i
    have h1 : Continuous (pd i (s k)) := ((sc k).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (pd i (χ k)) := ((χc k).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h3 := (sc k).continuous
    have h4 := (χc k).continuous
    simp only [hgdef]
    fun_prop
  have nφ : ∀ k x, ‖φ k x‖ = s k x := fun k x => by
    rw [φe, norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ s k x from Real.sqrt_nonneg _), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have sq_s : ∀ k x, s k x ^ 2 = ρ x * η k x := fun k x =>
    Real.sq_sqrt (mul_pos (h.pos x) (ηpos k x)).le
  have φL2 : ∀ k, MemLp (φ k) 2 := by
    intro k
    rw [memLp_two_iff_integrable_sq_norm (sφ k).aestronglyMeasurable]
    refine (int_mul_BC hρ (ηBC k)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [nφ, sq_s]
  have sρL2 : MemLp (fun x => √(ρ x)) 2 := by
    rw [memLp_two_iff_integrable_sq sρc.continuous.aestronglyMeasurable]
    refine hρ.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.sq_sqrt (h.pos x).le]
  have dsρc : ∀ i, Continuous (pd i (fun y => √(ρ y))) := fun i =>
    (sρc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dsρL2 : ∀ i, MemLp (pd i (fun y => √(ρ y))) 2 := by
    intro i
    rw [memLp_two_iff_integrable_sq (dsρc i).aestronglyMeasurable]
    refine h.kinetic.mono' ((dsρc i).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j => (pd j (fun y => √(ρ y)) x) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have vc : ∀ i, Continuous (fun x => v x i) := fun i =>
    (continuous_apply i).comp h.smooth_v.continuous
  have vL2 : ∀ i, MemLp (fun x => √(ρ x) * v x i) 2 := by
    intro i
    have c : Continuous (fun x => √(ρ x) * v x i) := sρc.continuous.mul (vc i)
    rw [memLp_two_iff_integrable_sq c.aestronglyMeasurable]
    refine h.integrable_v.mono' (c.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (h.pos x).le]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => (v x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      (h.pos x).le
  have gL2 : ∀ k i, MemLp (g k i) 2 := by
    intro k i
    obtain ⟨⟨_, M', hM'⟩, M, hM⟩ := ηBC k
    obtain ⟨N, hN⟩ := χbd k
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' 0 0)
    have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 0)
    have W := (((dsρL2 i).norm.const_mul (√M)).add (sρL2.const_mul (M' + √M * N))).add
      ((vL2 i).norm.const_mul (√M))
    refine W.of_le (gc k i).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    refine le_trans ?_ (Real.le_norm_self _)
    simp only [Pi.add_apply]
    have hq : 0 < √(η k x) := Real.sqrt_pos.mpr (ηpos k x)
    have hqM : √(η k x) ≤ √M := Real.sqrt_le_sqrt ((le_abs_self _).trans (hM x))
    have hq2 : 1 / 2 ≤ √(η k x) := by
      have := Real.sqrt_le_sqrt (he k x)
      rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hr : 0 ≤ √(ρ x) := Real.sqrt_nonneg _
    have es : s k = fun y => √(ρ y) * √(η k y) := by
      funext y; exact Real.sqrt_mul (h.pos y).le _
    have sqc : ContDiff ℝ 1 (fun y => √(η k y)) := (ηBC k).cd.sqrt (fun y => (ηpos k y).ne')
    have ds : pd i (s k) x = √(ρ x) * (1 / (2 * √(η k x)) * pd i (η k) x)
        + √(η k x) * pd i (fun y => √(ρ y)) x := by
      rw [es, pd_mul sρc sqc,
        pd_comp (ηBC k).cd (Real.hasDerivAt_sqrt (ηpos k x).ne')]
    have b1' : |pd i (s k) x| ≤ √M * |pd i (fun y => √(ρ y)) x| + M' * √(ρ x) := by
      rw [ds, add_comm]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hq]
        exact mul_le_mul_of_nonneg_right hqM (abs_nonneg _)
      · have h1 : 1 / (2 * √(η k x)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_pos (by positivity : 0 < 1 / (2 * √(η k x))),
          mul_comm M']
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (hM' x i)) hr
    have b2' : s k x * |pd i (χ k) x| ≤ √M * N * √(ρ x) + √M * |√(ρ x) * v x i| := by
      have h1 : |pd i (χ k) x| ≤ N + |v x i| := by
        have := abs_add_le (pd i (χ k) x - v x i) (v x i)
        rw [sub_add_cancel] at this
        exact this.trans (add_le_add (hN x i) le_rfl)
      rw [es, abs_mul, abs_of_nonneg hr]
      have h2 : √(ρ x) * √(η k x) * |pd i (χ k) x| ≤ √(ρ x) * √M * (N + |v x i|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqM hr) h1 (abs_nonneg _)
          (mul_nonneg hr (Real.sqrt_nonneg _))
      exact h2.trans_eq (by ring)
    have hsn : 0 ≤ s k x := Real.sqrt_nonneg _
    have hg1 : ‖g k i x‖ ≤ |pd i (s k) x| + s k x * |pd i (χ k) x| := by
      simp only [hgdef]
      rw [norm_mul, mul_comm Complex.I (χ k x : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hsn, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine hg1.trans ((add_le_add b1' b2').trans_eq ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    ring
  -- weak gradient
  have weak : ∀ k, IsWeakGradient (φ k) (g k) := by
    intro k ψ hψ hsupp i
    have ψc : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have dψc : Continuous (fun x => fderiv ℝ ψ x (Pi.single i 1)) :=
      (ψc.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have dsupp : HasCompactSupport (fun x => fderiv ℝ ψ x (Pi.single i 1)) :=
      hsupp.fderiv_apply ℝ _
    have i1 : Integrable (fun x => fderiv ℝ ψ x (Pi.single i 1) • φ k x) :=
      (dψc.smul (sφ k)).integrable_of_hasCompactSupport dsupp.smul_right
    have i2 : Integrable (fun x => ψ x • fderiv ℝ (φ k) x (Pi.single i 1)) := by
      simp only [pdφ]
      exact (ψc.continuous.smul (gc k i)).integrable_of_hasCompactSupport hsupp.smul_right
    have i3 : Integrable (fun x => ψ x • φ k x) :=
      (ψc.continuous.smul (sφ k)).integrable_of_hasCompactSupport hsupp.smul_right
    have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable i1 i2 i3
      (fun x _ => ψc.differentiable one_ne_zero x) (fun x _ => (dφ k x).differentiableAt)
    simp only [pdφ, Complex.real_smul] at key
    change ∫ x, ((fderiv ℝ ψ x (Pi.single i 1) : ℝ) : ℂ) * φ k x = -∫ x, (ψ x : ℂ) * g k i x
    rw [key, neg_neg]
  -- orthonormality
  have prod : ∀ k l x, starRingEnd ℂ (φ k x) * φ l x
      = ((ρ x * √(η k x * η l x) : ℝ) : ℂ) * Complex.exp (Complex.I * ((χ l x - χ k x : ℝ))) := by
    intro k l x
    have e1 : s k x * s l x = ρ x * √(η k x * η l x) := by
      have hr := (h.pos x).le
      simp only [hs]
      rw [Real.sqrt_mul hr, Real.sqrt_mul hr, Real.sqrt_mul (ηpos k x).le, mul_mul_mul_comm,
        Real.mul_self_sqrt hr]
    have e2 : starRingEnd ℂ (Complex.exp (Complex.I * (χ k x : ℝ)))
        * Complex.exp (Complex.I * (χ l x : ℝ)) = Complex.exp (Complex.I * ((χ l x - χ k x : ℝ))) := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1
      push_cast; ring
    rw [φe, φe, map_mul, Complex.conj_ofReal, ← e1, ← e2]
    push_cast; ring
  have diag : ∀ k, ∫ x, starRingEnd ℂ (φ k x) * φ k x = 1 := by
    intro k
    have e : (fun x => starRingEnd ℂ (φ k x) * φ k x) = fun x => ((ρ x * η k x : ℝ) : ℂ) := by
      funext x
      rw [prod, sub_self, Real.sqrt_mul_self (ηpos k x).le]
      simp
    rw [e, integral_complex_ofReal, mass, Complex.ofReal_one]
  have flip : ∀ k l, ∫ x, starRingEnd ℂ (φ k x) * φ l x = 0 → ∫ x, starRingEnd ℂ (φ l x) * φ k x = 0 := by
    intro k l hkl
    have e : (fun x => starRingEnd ℂ (φ l x) * φ k x)
        = fun x => starRingEnd ℂ (starRingEnd ℂ (φ k x) * φ l x) := by
      funext x; rw [map_mul, Complex.conj_conj, mul_comm]
    rw [e, integral_conj, hkl, map_zero]
  have o20 : ∫ x, starRingEnd ℂ (φ 2 x) * φ 0 x = 0 := by
    have e : (fun x => starRingEnd ℂ (φ 2 x) * φ 0 x) = fun x =>
        ((ρ x * √(η 0 x * η 2 x) : ℝ) : ℂ) * Complex.exp (Complex.I * (bb δ n z x : ℝ)) := by
      funext x
      rw [prod, mul_comm (η 2 x), χ0, χ2]
      simp only [add_sub_cancel_left]
    rw [e]
    exact congrFun ho 0
  have o21 : ∫ x, starRingEnd ℂ (φ 2 x) * φ 1 x = 0 := by
    have e : (fun x => starRingEnd ℂ (φ 2 x) * φ 1 x) = fun x =>
        ((ρ x * √(η 1 x * η 2 x) : ℝ) : ℂ) * Complex.exp (Complex.I * (cc δ n z x : ℝ)) := by
      funext x
      rw [prod, mul_comm (η 2 x), χ1, χ2]
      simp only [add_sub_cancel_left]
    rw [e]
    exact congrFun ho 1
  have o10 : ∫ x, starRingEnd ℂ (φ 1 x) * φ 0 x = 0 := by
    have e : (fun x => starRingEnd ℂ (φ 1 x) * φ 0 x) = fun x =>
        ((ρ x * √(η 0 x * η 1 x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((bb δ n z x - cc δ n z x : ℝ))) := by
      funext x
      rw [prod, mul_comm (η 1 x), χ0, χ1]
      simp only [add_sub_add_left_eq_sub]
    rw [e]
    exact congrFun ho 2
  have ortho : ∀ k l, ∫ x, starRingEnd ℂ (φ k x) * φ l x = if k = l then 1 else 0 := by
    intro k l
    fin_cases k <;> fin_cases l
    exacts [diag 0, flip _ _ o10, flip _ _ o20, o10, diag 1, flip _ _ o21, o20, o21, diag 2]
  refine ⟨η, χ, g, fun k => (ηBC k).cd, χc, fun k x => (ηpos k x).le, ηsum, φL2, gL2, weak, ortho,
    Filter.Eventually.of_forall fun x i => ?_⟩
  have im : ∀ k, (starRingEnd ℂ (φ k x) * g k i x).im = ρ x * (η k x * pd i (χ k) x) := by
    intro k
    have e1 : starRingEnd ℂ (Complex.exp (Complex.I * (χ k x : ℝ)))
        * Complex.exp (Complex.I * (χ k x : ℝ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, neg_add_cancel, Complex.exp_zero]
    have e2 : starRingEnd ℂ (φ k x) * g k i x
        = (s k x : ℂ) * (((pd i (s k) x : ℝ) : ℂ) + (s k x : ℂ) * (Complex.I * ((pd i (χ k) x : ℝ) : ℂ))) := by
      rw [φe, map_mul, Complex.conj_ofReal]
      simp only [hgdef]
      linear_combination ((s k x : ℂ) * (((pd i (s k) x : ℝ) : ℂ)
        + (s k x : ℂ) * (Complex.I * ((pd i (χ k) x : ℝ) : ℂ)))) * e1
    have e3 : (starRingEnd ℂ (φ k x) * g k i x).im = s k x ^ 2 * pd i (χ k) x := by
      rw [e2]
      simp
      ring
    rw [e3, sq_s, mul_assoc]
  change ∑ k, (starRingEnd ℂ (φ k x) * g k i x).im = ρ x * v x i
  simp only [im]
  rw [← Finset.mul_sum, current]

end PE

theorem all_representable (ρ : E → ℝ) (v : E → E) (h : Admissible ρ v) : Representable ρ v := by
  obtain ⟨δ, hδ, a₀, B₀, B₁, K, hg⟩ := PA.gauge_exists h
  obtain ⟨n, z, hn, hz, he, ho⟩ := PD.fixed_point h hδ hg (PB.equidist (fun x => ρ x) h.integrable_ρ δ)
    PC.torus_contract PC.GG_zero
  exact PE.assemble h hδ hg hn hz he ho

end Orb

theorem OMA.solution : type_of% @OMA.S_three_orbital_density_current_representability.main :=
  fun ρ v h => Orb.all_representable ρ v h
