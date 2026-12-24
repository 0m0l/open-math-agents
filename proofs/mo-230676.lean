import OMAStatements.S_mo_230676

/-!
# MathOverflow 230676: answers

**The question (`main`): no.**  On no hyperbolic surface is there a sequence of long closed geodesics
`γ n` approximating the area with `i(γ n, ·) / l(γ n)` converging to the length function uniformly on
closed curves.  Proved in `OMA.proof`.

**Stronger negative answers**, for every surface and every sequence of closed geodesics, with no
hypothesis on growth or equidistribution:
* `OMA.Aux.no_uniform_length`: no uniform convergence to the length function;
* `OMA.Aux.no_uniform`: the same for `κ * length`, any `κ > 0`, so the normalisation is not the reason;
* `OMA.Aux.no_uniform_primitive`: the same with primitive closed geodesics as the only test curves;
* `OMA.Aux.no_uniform_of_bounded_tests`: the question with bounded continuous test functions.

**Positive answers**, for closed surfaces, when `i(γ n, ·) / l(γ n)` converges pointwise to some `F`:
* `OMA.Aux.uniform_bounded`: the convergence is uniform on curves of length at most `R`;
* `OMA.Aux.uniform_relative`: if `l(γ n) → ∞`, it is uniform on all curves after division by `l(c)`.

**About the hypothesis** `ApproximatesArea`:
* `OMA.Aux.approximatesArea_iff_of_compact`: on a closed surface it is the condition for all
  continuous functions, with no integrability clause;
* `OMA.Aux.ApproximatesArea.bounded`: it always includes all bounded continuous functions;
* `OMA.Aux.normalization`, `OMA.Aux.area_pos`, `OMA.Aux.mass_one`: the function `1` forces the
  normalisation of the area by the total area.
-/

open OMA.S_mo_230676 UpperHalfPlane MeasureTheory Filter Topology
open scoped MatrixGroups

/-- A closed geodesic is primitive if it is not an iterate of a shorter closed curve: its deck
transformation is not a proper power. -/
def OMA.S_mo_230676.ClosedGeodesic.Primitive {S : HyperbolicSurface} (c : ClosedGeodesic S) : Prop :=
  ∀ (g : S.G) (k : ℕ), g ^ k = c.deck → k = 1

namespace OMA.Aux

/-! ### Normal forms in the upper half plane -/

/-- The unit speed vertical geodesic through `i`. -/
noncomputable def iy (t : ℝ) : ℍ := UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t)

@[simp] lemma iy_re (t : ℝ) : (iy t).re = 0 := rfl
@[simp] lemma iy_im (t : ℝ) : (iy t).im = Real.exp t := rfl

lemma iy_isometry : Isometry iy := isometry_vertical_line 0

/-- Reflection in the vertical geodesic. -/
noncomputable def rfx (z : ℍ) : ℍ := UpperHalfPlane.mk ⟨-z.re, z.im⟩ z.im_pos

@[simp] lemma rfx_re (z : ℍ) : (rfx z).re = -z.re := rfl
@[simp] lemma rfx_im (z : ℍ) : (rfx z).im = z.im := rfl

lemma rfx_iy (t : ℝ) : rfx (iy t) = iy t := by
  apply UpperHalfPlane.ext_re_im <;> simp

lemma smul_eq_iff (g : SL(2, ℝ)) (z w : ℍ) :
    g • z = w ↔
      g 0 0 * z.re + g 0 1 = w.re * (g 1 0 * z.re + g 1 1) - w.im * (g 1 0 * z.im) ∧
      g 0 0 * z.im = w.im * (g 1 0 * z.re + g 1 1) + w.re * (g 1 0 * z.im) := by
  have hd : ((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom] using this
  have h1 : ((g • z : ℍ) : ℂ) =
      (((g 0 0 : ℝ) : ℂ) * z + (g 0 1 : ℝ)) / (((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [← UpperHalfPlane.coe_injective.eq_iff, h1, div_eq_iff hd, Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

lemma det_eq (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

lemma cosh_dist_eq (z w : ℍ) :
    Real.cosh (dist z w) =
      ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) := by
  have hz := z.im_pos
  have hw := w.im_pos
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring

lemma two_dist (z w : ℍ) (h0 : dist z (iy 0) = dist w (iy 0))
    (h1 : dist z (iy 1) = dist w (iy 1)) : z.im = w.im ∧ z.re ^ 2 = w.re ^ 2 := by
  have hz := z.im_pos
  have hw := w.im_pos
  have e0 := congrArg Real.cosh h0
  have e1 := congrArg Real.cosh h1
  have hE : (1 : ℝ) < Real.exp 1 := by simp
  rw [cosh_dist_eq, cosh_dist_eq] at e0 e1
  simp only [iy_re, iy_im, Real.exp_zero] at e0 e1
  generalize Real.exp 1 = E at *
  have hE0 : 0 < E := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at e0 e1
  have e1' : ((z.re - 0) ^ 2 + z.im ^ 2 + E ^ 2) * w.im =
      ((w.re - 0) ^ 2 + w.im ^ 2 + E ^ 2) * z.im := by
    have : 2 * E ≠ 0 := by positivity
    apply mul_left_cancel₀ this
    linarith
  have h2 : (E ^ 2 - 1) * (w.im - z.im) = 0 := by linarith
  have h3 : E ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : z.im = w.im := by
    have := (mul_eq_zero.mp h2).resolve_left h3
    linarith
  refine ⟨h4, ?_⟩
  rw [h4] at e0
  have : (z.re ^ 2 - w.re ^ 2) * w.im = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_right hw.ne'
  linarith

lemma smul_isometry (g : SL(2, ℝ)) : Isometry (fun z : ℍ => g • z) := isometry_smul ℍ g

/-- A rotation about `i` moving a given point to the vertical geodesic. -/
lemma exists_rotation (w : ℍ) : ∃ R : SL(2, ℝ), R • iy 0 = iy 0 ∧ (R • w).re = 0 := by
  have hc : ContinuousOn (fun θ : ℝ => Real.cos θ * Real.sin θ * (w.re ^ 2 + w.im ^ 2 - 1) +
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) * w.re) (Set.uIcc 0 (Real.pi / 2)) := by
    fun_prop
  have h0 : (0 : ℝ) ∈ Set.uIcc
      ((fun θ : ℝ => Real.cos θ * Real.sin θ * (w.re ^ 2 + w.im ^ 2 - 1) +
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) * w.re) 0)
      ((fun θ : ℝ => Real.cos θ * Real.sin θ * (w.re ^ 2 + w.im ^ 2 - 1) +
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) * w.re) (Real.pi / 2)) := by
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [Set.mem_uIcc]
    rcases le_total w.re 0 with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hc h0
  simp only at hθ
  have hs := Real.sin_sq_add_cos_sq θ
  let R : SL(2, ℝ) := ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of]; linarith⟩
  have R00 : R 0 0 = Real.cos θ := rfl
  have R01 : R 0 1 = -Real.sin θ := rfl
  have R10 : R 1 0 = Real.sin θ := rfl
  have R11 : R 1 1 = Real.cos θ := rfl
  refine ⟨R, ?_, ?_⟩
  · rw [smul_eq_iff, R00, R01, R10, R11]
    simp
  · obtain ⟨h1, h2⟩ := (smul_eq_iff R w (R • w)).mp rfl
    rw [R00, R01, R10, R11] at *
    generalize (R • w).re = u at *
    generalize (R • w).im = v at *
    generalize Real.cos θ = c at *
    generalize Real.sin θ = s at *
    have hw := w.im_pos
    have h3 : u * ((s * w.re + c) ^ 2 + (s * w.im) ^ 2) = 0 := by
      have : u * ((s * w.re + c) ^ 2 + (s * w.im) ^ 2) =
        (c * w.re + -s) * (s * w.re + c) + c * w.im * (s * w.im) := by
        rw [h1, h2]; ring
      rw [this]; linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exfalso
      have a1 : s * w.im = 0 := by nlinarith [sq_nonneg (s * w.re + c), sq_nonneg (s * w.im)]
      have a2 : s = 0 := (mul_eq_zero.mp a1).resolve_right hw.ne'
      subst a2
      have a3 : c ^ 2 = 0 := by linarith
      linarith

/-- Every unit speed geodesic line is the image of the vertical one under `SL(2, ℝ)`. -/
lemma line_normal (x : ℝ → ℍ) (hx : Isometry x) : ∃ h : SL(2, ℝ), ∀ t, x t = h • iy t := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) (iy 0) (x 0)
  obtain ⟨R, hR, hR'⟩ := exists_rotation (g⁻¹ • x 1)
  have key : ∃ k : SL(2, ℝ), k • x 0 = iy 0 ∧ k • x 1 = iy 1 := by
    have d0 : (R * g⁻¹) • x 0 = iy 0 := by
      rw [mul_smul, ← hg, inv_smul_smul, hR]
    have d1 : dist ((R * g⁻¹) • x 1) (iy 0) = 1 := by
      rw [← d0, dist_smul, hx.dist_eq]; simp
    have hre : ((R * g⁻¹) • x 1).re = 0 := by rw [mul_smul]; exact hR'
    obtain ⟨w, hw⟩ : ∃ w, w = (R * g⁻¹) • x 1 := ⟨_, rfl⟩
    rw [← hw] at d1 hre
    have hv := w.im_pos
    have hE0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have d2 := congrArg Real.cosh d1
    rw [cosh_dist_eq, Real.cosh_eq, Real.exp_neg, hre] at d2
    simp only [iy_re, iy_im, Real.exp_zero] at d2
    have d3 : (w.im - Real.exp 1) * (w.im * Real.exp 1 - 1) = 0 := by
      field_simp at d2
      linarith
    rcases mul_eq_zero.mp d3 with h | h
    · refine ⟨R * g⁻¹, d0, ?_⟩
      rw [← hw]
      apply UpperHalfPlane.ext_re_im
      · simpa using hre
      · rw [iy_im]; linarith
    · let T : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩
      have T00 : T 0 0 = 0 := rfl
      have T01 : T 0 1 = -1 := rfl
      have T10 : T 1 0 = 1 := rfl
      have T11 : T 1 1 = 0 := rfl
      refine ⟨T * (R * g⁻¹), ?_, ?_⟩
      · rw [mul_smul, d0, smul_eq_iff, T00, T01, T10, T11]
        simp
      · rw [mul_smul, ← hw, smul_eq_iff, T00, T01, T10, T11, hre]
        simp only [iy_re, iy_im]
        constructor <;> linarith
  obtain ⟨k, k0, k1⟩ := key
  refine ⟨k⁻¹, fun t => ?_⟩
  rw [eq_inv_smul_iff]
  have e0 : dist (k • x t) (iy 0) = dist (iy t) (iy 0) := by
    rw [← k0, dist_smul, hx.dist_eq, k0, iy_isometry.dist_eq]
  have e1 : dist (k • x t) (iy 1) = dist (iy t) (iy 1) := by
    rw [← k1, dist_smul, hx.dist_eq, k1, iy_isometry.dist_eq]
  obtain ⟨h1, h2⟩ := two_dist _ _ e0 e1
  apply UpperHalfPlane.ext_re_im _ h1
  simpa using h2

/-- Every isometry of the upper half plane is Moebius, up to the reflection. -/
lemma isometry_normal (φ : ℍ → ℍ) (hφ : Isometry φ) :
    ∃ h : SL(2, ℝ), (∀ z, φ z = h • z) ∨ (∀ z, φ z = h • rfx z) := by
  obtain ⟨h, hh⟩ := line_normal (φ ∘ iy) (hφ.comp iy_isometry)
  refine ⟨h, ?_⟩
  have hψ : Isometry (fun z => h⁻¹ • φ z) := (smul_isometry h⁻¹).comp hφ
  have hfix : ∀ t, h⁻¹ • φ (iy t) = iy t := fun t => by
    rw [inv_smul_eq_iff]; exact hh t
  have hor : ∀ z, h⁻¹ • φ z = z ∨ h⁻¹ • φ z = rfx z := by
    intro z
    have e0 : dist (h⁻¹ • φ z) (iy 0) = dist z (iy 0) := by
      conv_lhs => rw [← hfix 0]
      exact hψ.dist_eq _ _
    have e1 : dist (h⁻¹ • φ z) (iy 1) = dist z (iy 1) := by
      conv_lhs => rw [← hfix 1]
      exact hψ.dist_eq _ _
    obtain ⟨h1, h2⟩ := two_dist _ _ e0 e1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
    · left; exact UpperHalfPlane.ext_re_im h3 h1
    · right; exact UpperHalfPlane.ext_re_im (by simpa using h3) (by simpa using h1)
  by_cases hall : ∀ z, h⁻¹ • φ z = z
  · left; intro z; exact (inv_smul_eq_iff.mp (hall z))
  · right
    push Not at hall
    obtain ⟨z₀, hz₀⟩ := hall
    have hz₀' := (hor z₀).resolve_left hz₀
    have hre : z₀.re ≠ 0 := by
      intro h0
      apply hz₀
      rw [hz₀']
      apply UpperHalfPlane.ext_re_im <;> simp [h0]
    intro z
    rw [← inv_smul_eq_iff]
    rcases hor z with h1 | h1
    · have hd : dist (h⁻¹ • φ z) (h⁻¹ • φ z₀) = dist z z₀ := hψ.dist_eq _ _
      rw [h1, hz₀'] at hd
      have hd' := congrArg Real.cosh hd
      have hz := z.im_pos
      have hz0 := z₀.im_pos
      rw [cosh_dist_eq, cosh_dist_eq] at hd'
      simp only [rfx_re, rfx_im] at hd'
      rw [div_left_inj' (by positivity)] at hd'
      have : z.re * z₀.re = 0 := by linarith
      have h5 := (mul_eq_zero.mp this).resolve_right hre
      rw [h1]
      apply UpperHalfPlane.ext_re_im <;> simp [h5]
    · exact h1

/-- Translation by `L` along the vertical geodesic. -/
noncomputable def Dm (L : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (L / 2), 0; 0, Real.exp (-(L / 2))], by
    rw [Matrix.det_fin_two_of, ← Real.exp_add]; simp⟩

@[simp] lemma Dm00 (L : ℝ) : Dm L 0 0 = Real.exp (L / 2) := rfl
@[simp] lemma Dm01 (L : ℝ) : Dm L 0 1 = 0 := rfl
@[simp] lemma Dm10 (L : ℝ) : Dm L 1 0 = 0 := rfl
@[simp] lemma Dm11 (L : ℝ) : Dm L 1 1 = Real.exp (-(L / 2)) := rfl

lemma Dm_iy (L t : ℝ) : Dm L • iy t = iy (t + L) := by
  rw [smul_eq_iff]
  simp only [Dm00, Dm01, Dm10, Dm11, iy_re, iy_im, ← Real.exp_add]
  constructor
  · ring
  · simp only [zero_mul, mul_zero, zero_add, add_zero, ← Real.exp_add]
    congr 1; ring

lemma Dm_rfx (L : ℝ) (z : ℍ) : Dm L • rfx z = rfx (Dm L • z) := by
  obtain ⟨h1, h2⟩ := (smul_eq_iff (Dm L) z (Dm L • z)).mp rfl
  rw [smul_eq_iff]
  simp only [Dm00, Dm01, Dm10, Dm11, rfx_re, rfx_im] at *
  constructor <;> linarith

lemma rfx_rfx (z : ℍ) : rfx (rfx z) = z := by
  apply UpperHalfPlane.ext_re_im <;> simp

/-- A Moebius map translating the vertical geodesic is the standard one. -/
lemma eq_Dm_smul (m : SL(2, ℝ)) (L : ℝ) (hm : ∀ t, m • iy t = iy (t + L)) (z : ℍ) :
    m • z = Dm L • z := by
  have hz := z.im_pos
  have hE : (1 : ℝ) < Real.exp 1 := by simp
  have hX : 0 < Real.exp (L / 2) := Real.exp_pos _
  have hL : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  obtain ⟨a1, a2⟩ := (smul_eq_iff _ _ _).mp (hm 0)
  obtain ⟨b1, b2⟩ := (smul_eq_iff _ _ _).mp (hm 1)
  have hd := det_eq m
  simp only [iy_re, iy_im, Real.exp_zero, Real.exp_add, one_mul] at a1 a2 b1 b2
  have hLp := Real.exp_pos L
  generalize Real.exp L = Y at *
  generalize Real.exp 1 = E at *
  have c0 : m 1 0 = 0 := by
    have : Y * (E ^ 2 - 1) * m 1 0 = 0 := by linarith
    have h2 : Y * (E ^ 2 - 1) ≠ 0 := by
      have : 0 < E ^ 2 - 1 := by nlinarith
      positivity
    exact (mul_eq_zero.mp this).resolve_left h2
  have b0 : m 0 1 = 0 := by rw [c0] at a1; linarith
  have a0 : m 0 0 = Y * m 1 1 := by rw [c0] at a2; linarith
  obtain ⟨h1, h2⟩ := (smul_eq_iff (Dm L) z (Dm L • z)).mp rfl
  rw [smul_eq_iff, c0, b0, a0]
  simp only [Dm00, Dm01, Dm10, Dm11, Real.exp_neg] at h1 h2
  generalize (Dm L • z).re = u at *
  generalize (Dm L • z).im = v at *
  generalize Real.exp (L / 2) = X at *
  subst hL
  field_simp at h1 h2
  constructor
  · linear_combination m 1 1 * h1
  · linear_combination m 1 1 * h2

/-! ### Multiples of closed geodesics -/

variable {S : HyperbolicSurface}

lemma deck_pow_smul (c : ClosedGeodesic S) (j : ℕ) (t : ℝ) :
    c.deck ^ j • c.lift t = c.lift (t + j * c.length) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_smul, c.deck_smul, ih]
    congr 1; push_cast; ring

/-- The closed geodesic `c` traversed `m` times. -/
def mult (c : ClosedGeodesic S) (m : ℕ) (hm : 0 < m) : ClosedGeodesic S where
  lift := c.lift
  unitSpeed := c.unitSpeed
  length := m * c.length
  length_pos := mul_pos (by exact_mod_cast hm) c.length_pos
  deck := c.deck ^ m
  deck_smul := deck_pow_smul c m

lemma range_shift (c : ClosedGeodesic S) (j : ℕ) :
    (fun z : ℍ => c.deck ^ j • z) '' Set.range c.lift = Set.range c.lift := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, (deck_pow_smul c j t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨_, ⟨t - j * c.length, rfl⟩, ?_⟩
    simp only [deck_pow_smul]
    congr 1; ring

lemma meet_shift (α c : ClosedGeodesic S) (j : ℕ) (s t : ℝ) :
    (∃ g : S.G, α.lift s = g • c.lift (t + j * c.length) ∧
      Set.range α.lift ≠ (fun z : ℍ => g • z) '' Set.range c.lift) ↔
    (∃ g : S.G, α.lift s = g • c.lift t ∧
      Set.range α.lift ≠ (fun z : ℍ => g • z) '' Set.range c.lift) := by
  have him : ∀ g : S.G, (fun z : ℍ => (g * c.deck ^ j) • z) '' Set.range c.lift =
      (fun z : ℍ => g • z) '' Set.range c.lift := by
    intro g
    conv_rhs => rw [← range_shift c j, Set.image_image]
    simp only [mul_smul]
  constructor
  · rintro ⟨g, h1, h2⟩
    refine ⟨g * c.deck ^ j, ?_, ?_⟩
    · rw [mul_smul, deck_pow_smul, h1]
    · rw [him]; exact h2
  · rintro ⟨g, h1, h2⟩
    refine ⟨g * (c.deck ^ j)⁻¹, ?_, ?_⟩
    · rw [mul_smul, ← deck_pow_smul, inv_smul_smul, h1]
    · rw [← him, inv_mul_cancel_right]; exact h2

lemma crossings_mult (α c : ClosedGeodesic S) (m : ℕ) (hm : 0 < m) :
    (crossings α (mult c m hm)).ncard = m * (crossings α c).ncard := by
  have hl := c.length_pos
  let φ : (ℝ × ℝ) × ℕ → ℝ × ℝ := fun p => (p.1.1, p.1.2 + p.2 * c.length)
  have himg : crossings α (mult c m hm) =
      φ '' (crossings α c ×ˢ (↑(Finset.range m) : Set ℕ)) := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h2a : 0 ≤ t := h2.1
      have h2b : t < m * c.length := h2.2
      have hq : 0 ≤ t / c.length := by positivity
      have f1 := Nat.floor_le hq
      have f2 := Nat.lt_floor_add_one (t / c.length)
      rw [le_div_iff₀ hl] at f1
      rw [div_lt_iff₀ hl] at f2
      have f3 : ⌊t / c.length⌋₊ < m := by
        rw [Nat.floor_lt hq, div_lt_iff₀ hl]; exact h2b
      refine ⟨((s, t - ⌊t / c.length⌋₊ * c.length), ⌊t / c.length⌋₊), ⟨⟨h1, ?_, ?_⟩, ?_⟩, ?_⟩
      · constructor
        · simp only; linarith
        · simp only; linarith
      · rw [← meet_shift α c ⌊t / c.length⌋₊]
        simp only [sub_add_cancel]
        exact h3
      · simpa using f3
      · simp [φ]
    · rintro ⟨⟨⟨s', t'⟩, j⟩, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      have h4' : j < m := by simpa using h4
      simp only [φ, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      have h2a : 0 ≤ t' := h2.1
      have h2b : t' < c.length := h2.2
      have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast h4'
      refine ⟨h1, ⟨?_, ?_⟩, ?_⟩
      · simp only; positivity
      · change t' + j * c.length < m * c.length
        nlinarith
      · exact (meet_shift α c j s' t').mpr h3
  have hinj : Set.InjOn φ (crossings α c ×ˢ (↑(Finset.range m) : Set ℕ)) := by
    rintro ⟨⟨s, t⟩, j⟩ ⟨⟨-, h2, -⟩, -⟩ ⟨⟨s', t'⟩, j'⟩ ⟨⟨-, h2', -⟩, -⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have a1 : 0 ≤ t := h2.1
    have a2 : t < c.length := h2.2
    have a3 : 0 ≤ t' := h2'.1
    have a4 : t' < c.length := h2'.2
    have hj : j = j' := by
      rcases lt_trichotomy j j' with hlt | heq | hgt
      · exfalso
        have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hlt
        nlinarith
      · exact heq
      · exfalso
        have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hgt
        nlinarith
    subst hj
    simp only [add_left_inj] at h
    rw [h]
  rw [himg, hinj.ncard_image, Set.ncard_prod, Set.ncard_coe_finset,
    Finset.card_range, mul_comm]

/-- A bounded error on all multiples forces an exact identity. -/
lemma exact_of_bounded (α : ClosedGeodesic S) (κ : ℝ)
    (h : ∀ c : ClosedGeodesic S, |κ * c.length - intersectionNumber α c / α.length| < 1)
    (c : ClosedGeodesic S) : intersectionNumber α c = κ * α.length * c.length := by
  have hα := α.length_pos
  have hz : κ * c.length - intersectionNumber α c / α.length = 0 := by
    by_contra hne
    have hpos := abs_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / |κ * c.length - intersectionNumber α c / α.length|)
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := lt_trans (by positivity) hm
      exact_mod_cast this
    have h1 := h (mult c m hm0)
    have h2 : intersectionNumber α (mult c m hm0) = m * intersectionNumber α c := by
      unfold intersectionNumber
      rw [crossings_mult]; push_cast; ring
    have h3 : κ * (mult c m hm0).length - intersectionNumber α (mult c m hm0) / α.length =
        m * (κ * c.length - intersectionNumber α c / α.length) := by
      rw [h2]; change κ * (m * c.length) - _ = _; ring
    rw [h3, abs_mul, Nat.abs_cast] at h1
    rw [div_lt_iff₀ hpos] at hm
    linarith
  field_simp at hz
  linarith

/-! ### Lengths cannot all be multiples of one number -/

lemma arith (δ l p q : ℝ) (hδ : δ ≠ 0) (hl : 0 < l) (N : ℕ) (hN : δ * l = N) (hp : 0 < p)
    (hpq : 1 < p * q)
    (h : ∀ n : ℕ, ∃ L : ℝ, 0 < L ∧ (∃ M : ℕ, δ * L = M) ∧
      Real.exp (L / 2) + Real.exp (-(L / 2)) =
        p * Real.exp (n * l) + q * Real.exp (-(n * l))) : False := by
  choose L hL0 hLM hLe using h
  choose M hM using hLM
  have hw : Tendsto (fun n : ℕ => Real.exp (-(n * l))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hl)
  let E : ℕ → ℝ := fun n => Real.exp (L n / 2 - n * l)
  have hE0 : ∀ n, 0 < E n := fun n => Real.exp_pos _
  -- the defining identity, rescaled
  have hEq : ∀ n, E n + (E n)⁻¹ * Real.exp (-(n * l)) ^ 2 =
      p + q * Real.exp (-(n * l)) ^ 2 := by
    intro n
    have e1 : Real.exp (L n / 2) = E n * Real.exp (n * l) := by
      simp only [E]; rw [← Real.exp_add]; congr 1; ring
    have h1 := hLe n
    rw [Real.exp_neg (L n / 2), e1, Real.exp_neg] at h1
    rw [Real.exp_neg]
    have := hE0 n
    have hx := Real.exp_pos (n * l)
    generalize Real.exp (n * l) = X at *
    generalize E n = e at *
    field_simp at h1 ⊢
    linarith
  have hinv : ∀ n, (E n)⁻¹ * Real.exp (-(n * l)) ^ 2 ≤ Real.exp (-(n * l)) := by
    intro n
    simp only [E]
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have := hL0 n
    push_cast
    linarith
  have hElim : Tendsto E atTop (𝓝 p) := by
    have hu : Tendsto (fun n : ℕ => p + q * Real.exp (-(n * l)) ^ 2) atTop (𝓝 p) := by
      simpa using (((hw.pow 2).const_mul q).const_add p)
    have hlow : Tendsto (fun n : ℕ => p + q * Real.exp (-(n * l)) ^ 2 - Real.exp (-(n * l)))
        atTop (𝓝 p) := by
      simpa using hu.sub hw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hu ?_ ?_
    · intro n
      have a := hEq n; have b := hinv n
      simp only; linarith
    · intro n
      have a := hEq n
      have b : 0 ≤ (E n)⁻¹ * Real.exp (-(n * l)) ^ 2 := by
        have := hE0 n; positivity
      simp only; linarith
  let z : ℕ → ℤ := fun n => (M n : ℤ) - 2 * n * N
  have hz : ∀ n, (z n : ℝ) = 2 * δ * Real.log (E n) := by
    intro n
    simp only [z, E, Real.log_exp]
    push_cast
    rw [← hM n, ← hN]; ring
  have hzlim : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 (2 * δ * Real.log p)) := by
    simp only [hz]
    exact ((Real.continuousAt_log hp.ne').tendsto.comp hElim).const_mul _
  obtain ⟨n₀, hn₀⟩ := (Metric.cauchySeq_iff'.mp hzlim.cauchySeq) 1 one_pos
  have hconst : ∀ n ≥ n₀, z n = z n₀ := by
    intro n hn
    have h1 := hn₀ n hn
    rw [Int.dist_cast_real, Int.dist_eq] at h1
    have h2 : |z n - z n₀| < 1 := by exact_mod_cast h1
    have := Int.abs_lt_one_iff.mp h2
    linarith
  have hlimz : 2 * δ * Real.log p = z n₀ := by
    refine tendsto_nhds_unique hzlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [hconst n hn]
  have hlog : Real.log p = Real.log (E n₀) := by
    have h1 := hz n₀
    rw [← hlimz] at h1
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hδ) h1
  have hpE : p = E n₀ := Real.log_injOn_pos hp (hE0 n₀) hlog
  have h1 := hEq n₀
  rw [← hpE] at h1
  have hx : Real.exp (-(n₀ * l)) ^ 2 ≠ 0 := by positivity
  have h2 : p⁻¹ = q := mul_right_cancel₀ hx (by linarith)
  rw [← h2, mul_inv_cancel₀ hp.ne'] at hpq
  exact lt_irrefl _ hpq

/-! ### Axes of hyperbolic elements -/

lemma mul_entry (A B : SL(2, ℝ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma inv_entry00 (A : SL(2, ℝ)) : A⁻¹ 0 0 = A 1 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
lemma inv_entry01 (A : SL(2, ℝ)) : A⁻¹ 0 1 = -A 0 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
lemma inv_entry10 (A : SL(2, ℝ)) : A⁻¹ 1 0 = -A 1 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
lemma inv_entry11 (A : SL(2, ℝ)) : A⁻¹ 1 1 = A 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

lemma axis_exists (G : SL(2, ℝ)) (hr : G 0 1 ≠ 0) (htr : 2 < G 0 0 + G 1 1) :
    ∃ L : ℝ, 0 < L ∧ (∃ H : SL(2, ℝ), ∀ t, G • H • iy t = H • iy (t + L)) ∧
      Real.exp (L / 2) + Real.exp (-(L / 2)) = G 0 0 + G 1 1 := by
  have hdet := det_eq G
  obtain ⟨μ, hμ1, hμ⟩ : ∃ μ : ℝ, 1 < μ ∧ μ ^ 2 - (G 0 0 + G 1 1) * μ + 1 = 0 := by
    have hnn : 0 ≤ (G 0 0 + G 1 1) ^ 2 - 4 := by nlinarith
    refine ⟨(G 0 0 + G 1 1 + Real.sqrt ((G 0 0 + G 1 1) ^ 2 - 4)) / 2, ?_, ?_⟩
    · have := Real.sqrt_nonneg ((G 0 0 + G 1 1) ^ 2 - 4)
      linarith
    · have := Real.sq_sqrt hnn
      linear_combination this / 4
  have hμ0 : 0 < μ := by linarith
  have hsum : μ + μ⁻¹ = G 0 0 + G 1 1 := by
    field_simp; linarith
  have he : Real.exp (2 * Real.log μ / 2) = μ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hμ0]
  refine ⟨2 * Real.log μ, by have := Real.log_pos hμ1; positivity, ?_, ?_⟩
  · have hd : G 0 1 * (μ⁻¹ - μ) ≠ 0 := by
      apply mul_ne_zero hr
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      linarith
    obtain ⟨d, hdd⟩ : ∃ d, d = G 0 1 * (μ⁻¹ - μ) := ⟨_, rfl⟩
    rw [← hdd] at hd
    let H : SL(2, ℝ) := ⟨!![G 0 1, G 0 1 / d; μ - G 0 0, (μ⁻¹ - G 0 0) / d], by
      rw [Matrix.det_fin_two_of]; field_simp; rw [hdd]; field_simp; ring⟩
    refine ⟨H, fun t => ?_⟩
    have hGH : G * H = H * Dm (2 * Real.log μ) := by
      have H00 : H 0 0 = G 0 1 := rfl
      have H01 : H 0 1 = G 0 1 / d := rfl
      have H10 : H 1 0 = μ - G 0 0 := rfl
      have H11 : H 1 1 = (μ⁻¹ - G 0 0) / d := rfl
      have D00 : Dm (2 * Real.log μ) 0 0 = μ := he
      have D11 : Dm (2 * Real.log μ) 1 1 = μ⁻¹ := by rw [Dm11, Real.exp_neg, he]
      have hν : μ⁻¹ ^ 2 - (G 0 0 + G 1 1) * μ⁻¹ + 1 = 0 := by
        rw [← hsum]; field_simp; ring
      have e00 : G 0 0 * G 0 1 + G 0 1 * (μ - G 0 0) = G 0 1 * μ + G 0 1 / d * 0 := by ring
      have e01 : G 0 0 * (G 0 1 / d) + G 0 1 * ((μ⁻¹ - G 0 0) / d) =
          G 0 1 * 0 + G 0 1 / d * μ⁻¹ := by ring
      have e10 : G 1 0 * G 0 1 + G 1 1 * (μ - G 0 0) =
          (μ - G 0 0) * μ + (μ⁻¹ - G 0 0) / d * 0 := by
        linear_combination -hμ - hdet
      have e11 : G 1 0 * (G 0 1 / d) + G 1 1 * ((μ⁻¹ - G 0 0) / d) =
          (μ - G 0 0) * 0 + (μ⁻¹ - G 0 0) / d * μ⁻¹ := by
        linear_combination (-hν - hdet) / d
      refine Matrix.SpecialLinearGroup.ext _ _ ?_
      simp only [Fin.forall_fin_two, mul_entry, H00, H01, H10, H11, D00, D11, Dm01, Dm10]
      exact ⟨⟨e00, e01⟩, ⟨e10, e11⟩⟩
    rw [← mul_smul, hGH, mul_smul, Dm_iy]
  · rw [Real.exp_neg, he, hsum]

lemma Dm_mul (L L' : ℝ) : Dm L * Dm L' = Dm (L + L') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add] <;> ring

/-- A Moebius map sending a point of the vertical geodesic to that geodesic, but not preserving the
geodesic, has nonzero lower entries. -/
lemma offdiag (K : SL(2, ℝ)) (s t : ℝ) (hKt : K • iy t = iy s)
    (hnr : ¬ ∃ e : ℝ ≃ ℝ, ∀ τ, K • iy τ = iy (e τ)) : K 1 0 ≠ 0 ∧ K 1 1 ≠ 0 := by
  obtain ⟨e1, e2⟩ := (smul_eq_iff _ _ _).mp hKt
  simp only [iy_re, iy_im] at e1 e2
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  have hKC : K 1 0 ≠ 0 := by
    intro hC
    apply hnr
    have hB0 : K 0 1 = 0 := by rw [hC] at e1; linarith
    refine ⟨Equiv.addRight (s - t), fun τ => ?_⟩
    rw [smul_eq_iff, hC, hB0]
    simp only [iy_re, iy_im, Equiv.coe_addRight]
    refine ⟨by ring, ?_⟩
    rw [hC] at e2
    have : Real.exp (τ + (s - t)) * Real.exp t = Real.exp τ * Real.exp s := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    apply mul_right_cancel₀ ht.ne'
    linear_combination Real.exp τ * e2 - K 1 1 * this
  have hKD : K 1 1 ≠ 0 := by
    intro hD
    apply hnr
    have hA0 : K 0 0 = 0 := by
      rw [hD] at e2
      have : K 0 0 * Real.exp t = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right ht.ne'
    refine ⟨Equiv.subLeft (s + t), fun τ => ?_⟩
    rw [smul_eq_iff, hD, hA0]
    simp only [iy_re, iy_im, Equiv.subLeft_apply]
    refine ⟨?_, by ring⟩
    have : Real.exp (s + t - τ) * Real.exp τ = Real.exp s * Real.exp t := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination e1 + K 1 0 * this
  exact ⟨hKC, hKD⟩

/-! ### No closed geodesic has intersection numbers proportional to length -/

lemma not_proportional (α : ClosedGeodesic S) (κ : ℝ) (hκ : 0 < κ)
    (hprop : ∀ c : ClosedGeodesic S, intersectionNumber α c = κ * α.length * c.length) :
    False := by
  have hl := α.length_pos
  obtain ⟨l, hldef⟩ : ∃ l, l = α.length := ⟨_, rfl⟩
  have hl' : 0 < l := by rw [hldef]; exact hl
  -- the geodesic crosses itself
  have hne : (crossings α α).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    have h1 := hprop α
    unfold intersectionNumber at h1
    rw [h0, Set.ncard_empty, Nat.cast_zero] at h1
    have : 0 < κ * α.length * α.length := by positivity
    linarith
  obtain ⟨⟨s, t⟩, -, -, k, hk, hrange⟩ := hne
  simp only at hk
  obtain ⟨h, hh⟩ := line_normal α.lift α.unitSpeed
  -- the square of the deck transformation of `α`
  have hA : ∀ z : ℍ, α.deck ^ 2 • h • z = h • Dm (2 * l) • z := by
    obtain ⟨m, hm⟩ := isometry_normal (fun z : ℍ => h⁻¹ • α.deck • h • z)
      ((smul_isometry h⁻¹).comp ((isometry_smul ℍ α.deck).comp (smul_isometry h)))
    have hiy : ∀ τ, h⁻¹ • α.deck • h • iy τ = iy (τ + l) := by
      intro τ
      rw [← hh, α.deck_smul, hh, inv_smul_smul, hldef]
    have hmD : ∀ z : ℍ, m • z = Dm l • z := by
      apply eq_Dm_smul
      intro τ
      rcases hm with hm | hm
      · rw [← hm, hiy]
      · have := hm (iy τ)
        rw [rfx_iy] at this
        rw [← this, hiy]
    have hstep2 : (∀ z : ℍ, α.deck • h • z = h • Dm l • z) ∨
        (∀ z : ℍ, α.deck • h • z = h • Dm l • rfx z) := by
      rcases hm with hm | hm
      · left; intro z; rw [← hmD, ← hm, smul_inv_smul]
      · right; intro z; rw [← hmD, ← hm, smul_inv_smul]
    intro z
    rw [pow_two, mul_smul, two_mul, ← Dm_mul, mul_smul]
    rcases hstep2 with h2 | h2
    · rw [h2, h2]
    · rw [h2, h2, Dm_rfx, Dm_rfx, Dm_rfx, rfx_rfx]
  have hAn : ∀ (n : ℕ) (z : ℍ), (α.deck ^ 2) ^ n • h • z = h • Dm (n * (2 * l)) • z := by
    intro n
    induction n with
    | zero =>
      intro z
      have : Dm 0 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      simp [this]
    | succ n ih =>
      intro z
      rw [pow_succ, mul_smul, hA, ih, ← mul_smul (Dm _), Dm_mul]
      congr 3; push_cast; ring
  -- the transformation carrying the geodesic to one crossing it
  obtain ⟨K, hK⟩ := isometry_normal (fun z : ℍ => h⁻¹ • k • h • z)
    ((smul_isometry h⁻¹).comp ((isometry_smul ℍ k).comp (smul_isometry h)))
  have hKiy : ∀ τ, k • h • iy τ = h • K • iy τ := by
    intro τ
    rcases hK with hK | hK
    · rw [← hK, smul_inv_smul]
    · have := hK (iy τ)
      rw [rfx_iy] at this
      rw [← this, smul_inv_smul]
  have hKt : K • iy t = iy s := by
    have h1 := hKiy t
    rw [← hh, ← hk, hh] at h1
    exact (smul_left_cancel h h1).symm
  have hB : ∀ z : ℍ, (k * α.deck ^ 2 * k⁻¹) • h • z = h • (K * Dm (2 * l) * K⁻¹) • z := by
    intro z
    have hk' : ∀ y : ℍ, k • h • y = h • (h⁻¹ • k • h • y) := fun y => by rw [smul_inv_smul]
    obtain ⟨u, hu⟩ : ∃ u, u = h⁻¹ • k⁻¹ • h • z := ⟨_, rfl⟩
    have hu1 : k⁻¹ • h • z = h • u := by rw [hu, smul_inv_smul]
    have hu2 : h⁻¹ • k • h • u = z := by
      rw [← hu1, smul_inv_smul, inv_smul_smul]
    rw [mul_smul, mul_smul, hu1, hA, hk']
    rw [mul_smul, mul_smul]
    rcases hK with hK | hK
    · have h1 := hK u
      rw [hu2] at h1
      rw [h1, inv_smul_smul]
      exact congrArg _ (hK _)
    · have h1 := hK u
      rw [hu2] at h1
      rw [h1, inv_smul_smul, Dm_rfx]
      exact congrArg _ (hK _)
  -- both diagonal and antidiagonal matrices are excluded, as the two lines are distinct
  have hnr : ¬ ∃ e : ℝ ≃ ℝ, ∀ τ, K • iy τ = iy (e τ) := by
    rintro ⟨e, he⟩
    apply hrange
    ext z
    constructor
    · rintro ⟨τ, rfl⟩
      refine ⟨_, ⟨e.symm τ, rfl⟩, ?_⟩
      simp only
      rw [hh, hKiy, he, Equiv.apply_symm_apply, hh]
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      refine ⟨e τ, ?_⟩
      simp only
      rw [hh, hh, hKiy, he]
  have hdet := det_eq K
  obtain ⟨e1, e2⟩ := (smul_eq_iff _ _ _).mp hKt
  simp only [iy_re, iy_im] at e1 e2
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  obtain ⟨hKC, hKD⟩ := offdiag K s t hKt hnr
  have hu : 0 < K 0 0 * K 1 1 := by
    have h1 : K 0 0 * K 1 1 * Real.exp t = Real.exp s * K 1 1 ^ 2 := by
      linear_combination K 1 1 * e2
    have h2 : 0 < K 0 0 * K 1 1 * Real.exp t := by rw [h1]; positivity
    exact pos_of_mul_pos_left h2 ht.le
  have hv : 0 < -(K 0 1 * K 1 0) := by
    have h1 : -(K 0 1 * K 1 0) = Real.exp s * Real.exp t * K 1 0 ^ 2 := by
      linear_combination -(K 1 0) * e1
    rw [h1]; positivity
  have hKA : K 0 0 ≠ 0 := fun h0 => by rw [h0] at hu; simp at hu
  have hKB : K 0 1 ≠ 0 := fun h0 => by rw [h0] at hv; simp at hv
  -- entries of the products
  have hx : 1 < Real.exp l := by simpa using hl'
  have hx0 := Real.exp_pos l
  have hentry : ∀ n : ℕ,
      (Dm (n * (2 * l)) * (K * Dm (2 * l) * K⁻¹)) 0 0 =
        (K 0 0 * K 1 1 * Real.exp l - K 0 1 * K 1 0 * (Real.exp l)⁻¹) * Real.exp (n * l) ∧
      (Dm (n * (2 * l)) * (K * Dm (2 * l) * K⁻¹)) 1 1 =
        (K 0 0 * K 1 1 * (Real.exp l)⁻¹ - K 0 1 * K 1 0 * Real.exp l) * Real.exp (-(n * l)) ∧
      (Dm (n * (2 * l)) * (K * Dm (2 * l) * K⁻¹)) 0 1 =
        K 0 0 * K 0 1 * ((Real.exp l)⁻¹ - Real.exp l) * Real.exp (n * l) := by
    intro n
    have r1 : (n : ℝ) * (2 * l) / 2 = n * l := by ring
    have r2 : 2 * l / 2 = l := by ring
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
        Dm11, r1, r2, Real.exp_neg]
      ring
  obtain ⟨p, hpdef⟩ : ∃ p, p = K 0 0 * K 1 1 * Real.exp l - K 0 1 * K 1 0 * (Real.exp l)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = K 0 0 * K 1 1 * (Real.exp l)⁻¹ - K 0 1 * K 1 0 * Real.exp l :=
    ⟨_, rfl⟩
  rw [← hpdef, ← hqdef] at hentry
  have hxi : 0 < (Real.exp l)⁻¹ := by positivity
  have hp : 0 < p := by
    have a := mul_pos hu hx0
    have b := mul_pos hv hxi
    rw [hpdef]; linarith
  have hq : 0 < q := by
    have a := mul_pos hu hxi
    have b := mul_pos hv hx0
    rw [hqdef]; linarith
  have hxx : Real.exp l * (Real.exp l)⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
  have hxlt : (Real.exp l)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hpq : 1 < p * q := by
    have h1 : p * q - 1 = K 0 0 * K 1 1 * (-(K 0 1 * K 1 0)) *
        (Real.exp l - (Real.exp l)⁻¹) ^ 2 := by
      rw [hpdef, hqdef]
      linear_combination (K 0 0 * K 1 1 - K 0 1 * K 1 0) ^ 2 * hxx +
        (K 0 0 * K 1 1 - K 0 1 * K 1 0 + 1) * hdet
    have h2 : 0 < Real.exp l - (Real.exp l)⁻¹ := by linarith
    have h3 : 0 < K 0 0 * K 1 1 * (-(K 0 1 * K 1 0)) * (Real.exp l - (Real.exp l)⁻¹) ^ 2 := by
      positivity
    linarith
  refine arith (κ * l) l p q (by positivity) hl' (crossings α α).ncard ?_ hp hpq ?_
  · have := hprop α
    unfold intersectionNumber at this
    rw [this, hldef]
  intro n
  obtain ⟨g0, g1, g2⟩ := hentry n
  have hnl := Real.exp_pos (n * l)
  have hnl' := Real.exp_pos (-(n * l))
  have hnn : Real.exp (n * l) * Real.exp (-(n * l)) = 1 := by
    rw [← Real.exp_add]; simp
  obtain ⟨L, hL, ⟨H, hH⟩, hLe⟩ := axis_exists (Dm (n * (2 * l)) * (K * Dm (2 * l) * K⁻¹))
    (by
      rw [g2]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hKA hKB) ?_) hnl.ne'
      linarith)
    (by
      rw [g0, g1]
      have a : 0 < p * Real.exp (n * l) := by positivity
      have b : 0 < q * Real.exp (-(n * l)) := by positivity
      have c : p * Real.exp (n * l) * (q * Real.exp (-(n * l))) = p * q := by
        linear_combination p * q * hnn
      nlinarith [sq_nonneg (p * Real.exp (n * l) - q * Real.exp (-(n * l)))])
  let c : ClosedGeodesic S :=
    { lift := fun τ => h • H • iy τ
      unitSpeed := (smul_isometry h).comp ((smul_isometry H).comp iy_isometry)
      length := L
      length_pos := hL
      deck := (α.deck ^ 2) ^ n * (k * α.deck ^ 2 * k⁻¹)
      deck_smul := by
        intro τ
        rw [mul_smul, hB, hAn, ← mul_smul (Dm _), hH] }
  refine ⟨L, hL, ⟨(crossings α c).ncard, ?_⟩, ?_⟩
  · have := hprop c
    unfold intersectionNumber at this
    rw [this, hldef]
  · rw [hLe, g0, g1]

/-- Two closed geodesics have finitely many transversal crossings, so `intersectionNumber` is an
honest count. -/
theorem crossings_finite (α β : ClosedGeodesic S) : (crossings α β).Finite := by
  have hKα : IsCompact (α.lift '' Set.Icc 0 α.length) :=
    isCompact_Icc.image α.unitSpeed.continuous
  have hKβ : IsCompact (β.lift '' Set.Icc 0 β.length) :=
    isCompact_Icc.image β.unitSpeed.continuous
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := S.G) hKβ hKα
  refine (hfin.biUnion (t := fun g => {p : ℝ × ℝ | α.lift p.1 = g • β.lift p.2 ∧
    Set.range α.lift ≠ (fun z : ℍ => g • z) '' Set.range β.lift}) ?_).subset ?_
  · intro g _
    apply Set.Subsingleton.finite
    rintro ⟨s, t⟩ ⟨h1, hr⟩ ⟨s', t'⟩ ⟨h1', -⟩
    simp only at h1 h1'
    obtain ⟨h, hh⟩ := line_normal α.lift α.unitSpeed
    obtain ⟨K, hK⟩ := line_normal (fun τ => h⁻¹ • g • β.lift τ)
      ((smul_isometry h⁻¹).comp ((isometry_smul ℍ g).comp β.unitSpeed))
    have hK' : ∀ τ, g • β.lift τ = h • K • iy τ := fun τ => by
      rw [← hK, smul_inv_smul]
    have hKt : K • iy t = iy s := by
      rw [hK', hh] at h1; exact (smul_left_cancel h h1).symm
    have hKt' : K • iy t' = iy s' := by
      rw [hK', hh] at h1'; exact (smul_left_cancel h h1').symm
    have hnr : ¬ ∃ e : ℝ ≃ ℝ, ∀ τ, K • iy τ = iy (e τ) := by
      rintro ⟨e, he⟩
      apply hr
      ext z
      constructor
      · rintro ⟨τ, rfl⟩
        refine ⟨_, ⟨e.symm τ, rfl⟩, ?_⟩
        simp only
        rw [hK', he, Equiv.apply_symm_apply, hh]
      · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
        refine ⟨e τ, ?_⟩
        simp only
        rw [hK', hh, he]
    obtain ⟨hC, hD⟩ := offdiag K s t hKt hnr
    obtain ⟨e1, e2⟩ := (smul_eq_iff _ _ _).mp hKt
    obtain ⟨e1', e2'⟩ := (smul_eq_iff _ _ _).mp hKt'
    simp only [iy_re, iy_im] at e1 e2 e1' e2'
    have hsum : s + t = s' + t' := by
      apply Real.exp_injective
      rw [Real.exp_add, Real.exp_add]
      apply mul_left_cancel₀ hC
      linarith
    have hdiff : s + t' = s' + t := by
      apply Real.exp_injective
      rw [Real.exp_add, Real.exp_add]
      apply mul_left_cancel₀ hD
      linear_combination Real.exp t * e2' - Real.exp t' * e2
    ext <;> simp only <;> linarith
  · rintro ⟨s, t⟩ ⟨h1, h2, g, h3, h4⟩
    simp only [Set.mem_iUnion]
    refine ⟨g, ⟨α.lift s, ?_, ?_⟩, h3, h4⟩
    · exact ⟨β.lift t, ⟨t, Set.Ico_subset_Icc_self h2, rfl⟩, h3.symm⟩
    · exact ⟨s, Set.Ico_subset_Icc_self h1, rfl⟩

/-! ### Cocompactness and orbit counts -/

lemma exists_ball (hS : CompactSpace S.Points) (p : ℍ) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℍ, ∃ g : S.G, dist (g • z) p ≤ D := by
  have ho : IsOpenMap S.proj :=
    (MulAction.isOpenQuotientMap_quotientMk (Γ := S.G) (T := ℍ)).isOpenMap
  have hcov : (Set.univ : Set S.Points) ⊆ ⋃ n : ℕ, S.proj '' Metric.ball p n := by
    intro q _
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z p)
    exact Set.mem_iUnion.2 ⟨n, z, hn, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun n : ℕ => ho _ (Metric.isOpen_ball (x := p) (ε := (n : ℝ)))) hcov
  refine ⟨((t.sup id : ℕ) : ℝ) + 1, by positivity, fun z => ?_⟩
  have := ht (Set.mem_univ (S.proj z))
  simp only [Set.mem_iUnion] at this
  obtain ⟨n, hn, w, hw, hwz⟩ := this
  have h1 : (MulAction.orbitRel S.G ℍ) w z := Quotient.exact hwz
  obtain ⟨g, hg⟩ := h1
  refine ⟨g, ?_⟩
  have h2 : g • z = w := hg
  have h3 : n ≤ t.sup id := Finset.le_sup (f := id) hn
  have h4 : (n : ℝ) ≤ ((t.sup id : ℕ) : ℝ) := by exact_mod_cast h3
  have h5 : dist w p < n := hw
  rw [h2]; linarith

lemma finite_near (p : ℍ) (D : ℝ) :
    {g : S.G | ∃ z : ℍ, dist z p ≤ D ∧ dist (g • z) p ≤ D}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := S.G)
    (isCompact_closedBall p D) (isCompact_closedBall p D)
  refine h.subset ?_
  rintro g ⟨z, h1, h2⟩
  exact ⟨g • z, ⟨z, h1, rfl⟩, h2⟩

/-- On a closed surface the number of points of an orbit in a ball of given radius is uniformly
bounded. -/
lemma orbit_count (hS : CompactSpace S.Points) (D : ℝ) :
    ∃ M : ℕ, ∀ x z : ℍ, {g : S.G | dist (g • z) x ≤ D}.Finite ∧
      {g : S.G | dist (g • z) x ≤ D}.ncard ≤ M := by
  obtain ⟨D₀, hD₀, hball⟩ := exists_ball hS (iy 0)
  have hfin := finite_near (S := S) (iy 0) (D₀ + D)
  refine ⟨{g : S.G | ∃ z : ℍ, dist z (iy 0) ≤ D₀ + D ∧ dist (g • z) (iy 0) ≤ D₀ + D}.ncard,
    fun x z => ?_⟩
  obtain ⟨k, hk⟩ := hball x
  have hclose : ∀ g : S.G, dist (g • z) x ≤ D → dist (k • g • z) (iy 0) ≤ D₀ + D := by
    intro g hg
    have h1 := dist_triangle (k • g • z) (k • x) (iy 0)
    rw [dist_smul] at h1
    linarith
  rcases Set.eq_empty_or_nonempty {g : S.G | dist (g • z) x ≤ D} with h0 | ⟨g₁, hg₁⟩
  · rw [h0]; simp
  · have hsub : {g : S.G | dist (g • z) x ≤ D} ⊆ (fun h : S.G => k⁻¹ * h * k * g₁) ''
        {g : S.G | ∃ z : ℍ, dist z (iy 0) ≤ D₀ + D ∧ dist (g • z) (iy 0) ≤ D₀ + D} := by
      intro g hg
      refine ⟨k * g * g₁⁻¹ * k⁻¹, ⟨k • g₁ • z, hclose g₁ hg₁, ?_⟩, by simp [mul_assoc]⟩
      have : (k * g * g₁⁻¹ * k⁻¹) • k • g₁ • z = k • g • z := by
        simp only [mul_smul, inv_smul_smul]
      rw [this]; exact hclose g hg
    refine ⟨(hfin.image _).subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)

lemma ncard_union_range {ι : Type} (A : ℕ → Set ι) (M : ℕ)
    (hA : ∀ m, (A m).Finite ∧ (A m).ncard ≤ M) (n : ℕ) :
    {g | ∃ m < n, g ∈ A m}.Finite ∧ {g | ∃ m < n, g ∈ A m}.ncard ≤ n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : {g | ∃ m < n + 1, g ∈ A m} = {g | ∃ m < n, g ∈ A m} ∪ A n := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨m, hm, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h1 | rfl
        · exact Or.inl ⟨m, h1, h⟩
        · exact Or.inr h
      · rintro (⟨m, hm, h⟩ | h)
        · exact ⟨m, by omega, h⟩
        · exact ⟨n, by omega, h⟩
    rw [this]
    refine ⟨ih.1.union (hA n).1, (Set.ncard_union_le _ _).trans ?_⟩
    have := (hA n).2
    have := ih.2
    rw [Nat.succ_mul]; omega

/-- Two points are joined by a unit speed geodesic. -/
lemma geod_exists (x y : ℍ) : ∃ u : ℝ → ℍ, Isometry u ∧ u 0 = x ∧ u (dist x y) = y := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) (iy 0) x
  obtain ⟨R, hR, hR'⟩ := exists_rotation (g⁻¹ • y)
  obtain ⟨w, hw⟩ : ∃ w, w = R • g⁻¹ • y := ⟨_, rfl⟩
  rw [← hw] at hR'
  have hwi : w = iy (Real.log w.im) := by
    apply UpperHalfPlane.ext_re_im
    · simpa using hR'
    · rw [iy_im, Real.exp_log w.im_pos]
  have hx : R • g⁻¹ • x = iy 0 := by rw [← hg, inv_smul_smul, hR]
  have hback : ∀ z : ℍ, g • R⁻¹ • R • g⁻¹ • z = z := fun z => by
    rw [inv_smul_smul, smul_inv_smul]
  have hd : dist x y = |Real.log w.im| := by
    have h1 : dist (R • g⁻¹ • x) (R • g⁻¹ • y) = dist x y := by rw [dist_smul, dist_smul]
    rw [← h1, hx, ← hw, hwi, iy_isometry.dist_eq, Real.dist_eq]
    simp
  rcases le_total 0 (Real.log w.im) with h | h
  · refine ⟨fun t => g • R⁻¹ • iy t,
      (smul_isometry g).comp ((smul_isometry R⁻¹).comp iy_isometry), ?_, ?_⟩
    · simp only; rw [← hx, hback]
    · simp only; rw [hd, abs_of_nonneg h, ← hwi, hw, hback]
  · refine ⟨fun t => g • R⁻¹ • iy (-t),
      (smul_isometry g).comp ((smul_isometry R⁻¹).comp (iy_isometry.comp ?_)), ?_, ?_⟩
    · exact Isometry.of_dist_eq fun a b => by rw [dist_neg_neg]
    · simp only; rw [neg_zero, ← hx, hback]
    · simp only; rw [hd, abs_of_nonpos h, neg_neg, ← hwi, hw, hback]

/-! ### Lines separating two points -/

/-- A matrix carrying the vertical geodesic to the given closed geodesic. -/
noncomputable def fr (α : ClosedGeodesic S) : SL(2, ℝ) :=
  (line_normal α.lift α.unitSpeed).choose

lemma fr_spec (α : ClosedGeodesic S) (t : ℝ) : α.lift t = fr α • iy t :=
  (line_normal α.lift α.unitSpeed).choose_spec t

/-- A function whose sign tells the two sides of the geodesic `α` apart. -/
noncomputable def side (α : ClosedGeodesic S) (z : ℍ) : ℝ := ((fr α)⁻¹ • z).re

lemma side_continuous (α : ClosedGeodesic S) : Continuous (side α) :=
  UpperHalfPlane.continuous_re.comp (smul_isometry (fr α)⁻¹).continuous

lemma side_lift (α : ClosedGeodesic S) (t : ℝ) : side α (α.lift t) = 0 := by
  unfold side; rw [fr_spec, inv_smul_smul, iy_re]

lemma mem_of_side (α : ClosedGeodesic S) (z : ℍ) (h : side α z = 0) : ∃ t, z = α.lift t := by
  refine ⟨Real.log ((fr α)⁻¹ • z).im, ?_⟩
  rw [fr_spec, ← inv_smul_eq_iff]
  apply UpperHalfPlane.ext_re_im
  · exact h
  · rw [iy_im, Real.exp_log (UpperHalfPlane.im_pos _)]

/-- The translates of `α` (counted modulo its deck transformation) weakly separating `x` and `y`. -/
def W (α : ClosedGeodesic S) (x y : ℍ) : Set (S.G ⧸ Subgroup.zpowers α.deck) :=
  {q | ∃ g : S.G, (g : S.G ⧸ Subgroup.zpowers α.deck) = q ∧
    side α (g⁻¹ • x) * side α (g⁻¹ • y) ≤ 0}

lemma W_triangle (α : ClosedGeodesic S) (x y z : ℍ) : W α x z ⊆ W α x y ∪ W α y z := by
  rintro q ⟨g, hg, h⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  have h1 : 0 < side α (g⁻¹ • x) * side α (g⁻¹ • y) := by
    by_contra h1; exact hcon.1 ⟨g, hg, not_lt.mp h1⟩
  have h2 : 0 < side α (g⁻¹ • y) * side α (g⁻¹ • z) := by
    by_contra h2; exact hcon.2 ⟨g, hg, not_lt.mp h2⟩
  have h3 := mul_pos h1 h2
  have h4 : 0 ≤ side α (g⁻¹ • y) ^ 2 := sq_nonneg _
  have h5 := mul_nonneg h4 (neg_nonneg.mpr h)
  nlinarith

lemma deck_zpow_smul (c : ClosedGeodesic S) (k : ℤ) (t : ℝ) :
    c.deck ^ k • c.lift t = c.lift (t + k * c.length) := by
  have hinv : ∀ t, c.deck⁻¹ • c.lift t = c.lift (t - c.length) := fun t => by
    rw [inv_smul_eq_iff, c.deck_smul]; congr 1; ring
  induction k generalizing t with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, mul_smul, c.deck_smul, ih]; congr 1; push_cast; ring
  | pred i ih =>
    rw [zpow_sub_one, mul_smul, hinv, ih]; congr 1; push_cast; ring

/-- A translate of `α` weakly separating two points of a geodesic meets it in between. -/
lemma hit (α : ClosedGeodesic S) (u : ℝ → ℍ) (hu : Continuous u) (a b : ℝ) (hab : a ≤ b)
    (g : S.G) (h : side α (g⁻¹ • u a) * side α (g⁻¹ • u b) ≤ 0) :
    ∃ t ∈ Set.Icc a b, ∃ g' : S.G, ∃ s ∈ Set.Ico 0 α.length,
      (g' : S.G ⧸ Subgroup.zpowers α.deck) = g ∧ u t = g' • α.lift s := by
  have hc : Continuous (fun t => side α (g⁻¹ • u t)) :=
    (side_continuous α).comp ((isometry_smul ℍ g⁻¹).continuous.comp hu)
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Set.Icc a b, side α (g⁻¹ • u t) = 0 := by
    have h1 := intermediate_value_uIcc (hc.continuousOn (s := Set.uIcc a b))
    have h0 : (0 : ℝ) ∈ Set.uIcc (side α (g⁻¹ • u a)) (side α (g⁻¹ • u b)) := by
      rw [Set.mem_uIcc]
      rcases mul_nonpos_iff.mp h with h | h
      · right; exact ⟨h.2, h.1⟩
      · left; exact ⟨h.1, h.2⟩
    obtain ⟨t, ht, ht0⟩ := h1 h0
    rw [Set.uIcc_of_le hab] at ht
    exact ⟨t, ht, ht0⟩
  obtain ⟨s, hs⟩ := mem_of_side α _ ht0
  have hl := α.length_pos
  refine ⟨t, ht, g * α.deck ^ ⌊s / α.length⌋, s - ⌊s / α.length⌋ * α.length, ?_, ?_, ?_⟩
  · have f1 := Int.floor_le (s / α.length)
    have f2 := Int.lt_floor_add_one (s / α.length)
    rw [le_div_iff₀ hl] at f1
    rw [div_lt_iff₀ hl] at f2
    constructor <;> linarith
  · rw [QuotientGroup.eq]
    exact ⟨-⌊s / α.length⌋, by simp⟩
  · rw [mul_smul, deck_zpow_smul, sub_add_cancel, ← hs, smul_inv_smul]

/-- On a closed surface, at most `C * (l(α) + 1)` translates of `α` separate two points at distance
at most `D`. -/
lemma W_bound (hS : CompactSpace S.Points) (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α : ClosedGeodesic S) (x y : ℍ), dist x y ≤ D →
      (W α x y).Finite ∧ ((W α x y).ncard : ℝ) ≤ C * (α.length + 1) := by
  obtain ⟨M, hM⟩ := orbit_count hS (D + 1)
  refine ⟨M, by positivity, fun α x y hxy => ?_⟩
  obtain ⟨u, hu, hu0, hu1⟩ := geod_exists x y
  have hl := α.length_pos
  obtain ⟨hf, hn⟩ := ncard_union_range (fun m : ℕ => {g : S.G | dist (g • α.lift m) x ≤ D + 1}) M
    (fun m => hM x (α.lift m)) (⌊α.length⌋₊ + 1)
  have hsub : W α x y ⊆ (fun g : S.G => (g : S.G ⧸ Subgroup.zpowers α.deck)) ''
      {g | ∃ m < ⌊α.length⌋₊ + 1, g ∈ {g : S.G | dist (g • α.lift m) x ≤ D + 1}} := by
    rintro q ⟨g, rfl, h⟩
    rw [← hu0, ← hu1, hu0] at h
    nth_rewrite 1 [← hu0] at h
    obtain ⟨t, ht, g', s, hs, hq, he⟩ := hit α u hu.continuous 0 (dist x y) dist_nonneg g h
    refine ⟨g', ⟨⌊s⌋₊, ?_, ?_⟩, hq⟩
    · exact Nat.lt_succ_of_le (Nat.floor_le_floor hs.2.le)
    · have h1 : dist (g' • α.lift ⌊s⌋₊) (g' • α.lift s) ≤ 1 := by
        rw [dist_smul, α.unitSpeed.dist_eq, Real.dist_eq, abs_le]
        have := Nat.floor_le hs.1
        have := Nat.lt_floor_add_one s
        constructor <;> linarith
      have h2 : dist (u t) x ≤ D := by
        rw [← hu0, hu.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact ht.2.trans hxy
      have h3 := dist_triangle (g' • α.lift ⌊s⌋₊) (g' • α.lift s) x
      rw [he] at h2
      change dist _ _ ≤ _
      linarith
  refine ⟨(hf.image _).subset hsub, ?_⟩
  have h1 := (Set.ncard_le_ncard hsub (hf.image _)).trans ((Set.ncard_image_le hf).trans hn)
  have h2 : ((W α x y).ncard : ℝ) ≤ ((⌊α.length⌋₊ : ℝ) + 1) * M := by exact_mod_cast h1
  have h3 := Nat.floor_le hl.le
  have h4 : (0 : ℝ) ≤ M := by positivity
  nlinarith

/-- For a fixed closed geodesic `α`, on any surface, boundedly many translates of `α` separate two
points at bounded distance. -/
lemma W_fixed (α : ClosedGeodesic S) (D : ℝ) : ∃ C : ℕ, ∀ x y : ℍ, dist x y ≤ D →
    (W α x y).Finite ∧ (W α x y).ncard ≤ C := by
  have hl := α.length_pos
  obtain ⟨p, hp⟩ : ∃ p, p = α.lift 0 := ⟨_, rfl⟩
  have hΦ : {h : S.G | dist (h • p) p ≤ 2 * (D + α.length)}.Finite := by
    refine (finite_near (S := S) p (max 0 (2 * (D + α.length)))).subset fun h hh => ?_
    exact ⟨p, by simp, le_max_of_le_right hh⟩
  refine ⟨{h : S.G | dist (h • p) p ≤ 2 * (D + α.length)}.ncard, fun x y hxy => ?_⟩
  obtain ⟨u, hu, hu0, hu1⟩ := geod_exists x y
  have hrep : ∀ q ∈ W α x y, ∃ g : S.G, (g : S.G ⧸ Subgroup.zpowers α.deck) = q ∧
      dist (g • p) x ≤ D + α.length := by
    rintro q ⟨g, rfl, h⟩
    rw [← hu0, ← hu1, hu0] at h
    nth_rewrite 1 [← hu0] at h
    obtain ⟨t, ht, g', s, hs, hq, he⟩ := hit α u hu.continuous 0 (dist x y) dist_nonneg g h
    refine ⟨g', hq, ?_⟩
    have h1 : dist (g' • p) (g' • α.lift s) ≤ α.length := by
      rw [hp, dist_smul, α.unitSpeed.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs.1]
      exact hs.2.le
    have h2 : dist (u t) x ≤ D := by
      rw [← hu0, hu.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans hxy
    have h3 := dist_triangle (g' • p) (g' • α.lift s) x
    rw [he] at h2
    linarith
  rcases Set.eq_empty_or_nonempty (W α x y) with h0 | ⟨q₁, hq₁⟩
  · rw [h0]; simp
  · obtain ⟨g₁, -, hg₁⟩ := hrep q₁ hq₁
    have hsub : W α x y ⊆ (fun h : S.G => ((g₁ * h : S.G) : S.G ⧸ Subgroup.zpowers α.deck)) ''
        {h : S.G | dist (h • p) p ≤ 2 * (D + α.length)} := by
      intro q hq
      obtain ⟨g, hgq, hg⟩ := hrep q hq
      refine ⟨g₁⁻¹ * g, ?_, by simp only [mul_inv_cancel_left]; exact hgq⟩
      change dist ((g₁⁻¹ * g) • p) p ≤ _
      rw [mul_smul, ← dist_smul g₁, smul_inv_smul]
      have := dist_triangle (g • p) x (g₁ • p)
      rw [dist_comm x] at this
      linarith
    exact ⟨(hΦ.image _).subset hsub,
      (Set.ncard_le_ncard hsub (hΦ.image _)).trans (Set.ncard_image_le hΦ)⟩

lemma W_finite (α : ClosedGeodesic S) (x y : ℍ) : (W α x y).Finite := by
  obtain ⟨C, hC⟩ := W_fixed α (dist x y)
  exact (hC x y le_rfl).1

/-! ### Crossings with a segment -/

/-- Transversal crossings of `α` with the segment `[a, b)` of the geodesic line `x`. -/
def X (α : ClosedGeodesic S) (x : ℝ → ℍ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ico 0 α.length ∧ p.2 ∈ Set.Ico a b ∧
    ∃ g : S.G, α.lift p.1 = g • x p.2 ∧
      Set.range α.lift ≠ (fun z : ℍ => g • z) '' Set.range x}

/-- Two distinct lines meet at most once. -/
lemma cross_unique (y x : ℝ → ℍ) (hy : Isometry y) (hx : Isometry x) (g : S.G) (s t s' t' : ℝ)
    (h1 : y s = g • x t) (h1' : y s' = g • x t')
    (hr : Set.range y ≠ (fun z : ℍ => g • z) '' Set.range x) : s = s' ∧ t = t' := by
  obtain ⟨h, hh⟩ := line_normal y hy
  obtain ⟨K, hK⟩ := line_normal (fun τ => h⁻¹ • g • x τ)
    ((smul_isometry h⁻¹).comp ((isometry_smul ℍ g).comp hx))
  have hK' : ∀ τ, g • x τ = h • K • iy τ := fun τ => by
    rw [← hK, smul_inv_smul]
  have hKt : K • iy t = iy s := by
    rw [hK', hh] at h1; exact (smul_left_cancel h h1).symm
  have hKt' : K • iy t' = iy s' := by
    rw [hK', hh] at h1'; exact (smul_left_cancel h h1').symm
  have hnr : ¬ ∃ e : ℝ ≃ ℝ, ∀ τ, K • iy τ = iy (e τ) := by
    rintro ⟨e, he⟩
    apply hr
    ext z
    constructor
    · rintro ⟨τ, rfl⟩
      refine ⟨_, ⟨e.symm τ, rfl⟩, ?_⟩
      simp only
      rw [hK', he, Equiv.apply_symm_apply, hh]
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      refine ⟨e τ, ?_⟩
      simp only
      rw [hK', hh, he]
  obtain ⟨hC, hD⟩ := offdiag K s t hKt hnr
  obtain ⟨e1, e2⟩ := (smul_eq_iff _ _ _).mp hKt
  obtain ⟨e1', e2'⟩ := (smul_eq_iff _ _ _).mp hKt'
  simp only [iy_re, iy_im] at e1 e2 e1' e2'
  have hsum : s + t = s' + t' := by
    apply Real.exp_injective
    rw [Real.exp_add, Real.exp_add]
    apply mul_left_cancel₀ hC
    linarith
  have hdiff : s + t' = s' + t := by
    apply Real.exp_injective
    rw [Real.exp_add, Real.exp_add]
    apply mul_left_cancel₀ hD
    linear_combination Real.exp t * e2' - Real.exp t' * e2
  constructor <;> linarith

/-- A line meeting the vertical geodesic at time `t` is on opposite sides before and after. -/
lemma sign_change (K : SL(2, ℝ)) (s t a b : ℝ) (h : K • iy t = iy s) (ha : a ≤ t) (hb : t ≤ b) :
    (K • iy a).re * (K • iy b).re ≤ 0 := by
  have hdet := det_eq K
  have hN : ∀ τ, (K • iy τ).re * ((K 1 0 * Real.exp τ) ^ 2 + K 1 1 ^ 2) =
      K 0 0 * K 1 0 * Real.exp τ ^ 2 + K 0 1 * K 1 1 := by
    intro τ
    obtain ⟨e1, e2⟩ := (smul_eq_iff K (iy τ) _).mp rfl
    simp only [iy_re, iy_im] at e1 e2
    linear_combination -(K 1 0 * Real.exp τ) * e2 - K 1 1 * e1
  have hpos : ∀ τ, 0 < (K 1 0 * Real.exp τ) ^ 2 + K 1 1 ^ 2 := by
    intro τ
    have hτ := Real.exp_pos τ
    rcases eq_or_ne (K 1 1) 0 with h0 | h0
    · have : K 1 0 ≠ 0 := by rintro h1; rw [h0, h1] at hdet; simp at hdet
      positivity
    · positivity
  have h0 : K 0 0 * K 1 0 * Real.exp t ^ 2 + K 0 1 * K 1 1 = 0 := by
    rw [← hN t, h]; simp
  have hab : (Real.exp a ^ 2 - Real.exp t ^ 2) * (Real.exp b ^ 2 - Real.exp t ^ 2) ≤ 0 := by
    have h1 : Real.exp a ^ 2 ≤ Real.exp t ^ 2 := by gcongr
    have h2 : Real.exp t ^ 2 ≤ Real.exp b ^ 2 := by gcongr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h1 : ((K • iy a).re * (K • iy b).re) *
      (((K 1 0 * Real.exp a) ^ 2 + K 1 1 ^ 2) * ((K 1 0 * Real.exp b) ^ 2 + K 1 1 ^ 2)) =
      (K 0 0 * K 1 0) ^ 2 *
        ((Real.exp a ^ 2 - Real.exp t ^ 2) * (Real.exp b ^ 2 - Real.exp t ^ 2)) := by
    have ha' := hN a
    have hb' := hN b
    have ha2 : (K • iy a).re * ((K 1 0 * Real.exp a) ^ 2 + K 1 1 ^ 2) =
        K 0 0 * K 1 0 * (Real.exp a ^ 2 - Real.exp t ^ 2) := by linarith
    have hb2 : (K • iy b).re * ((K 1 0 * Real.exp b) ^ 2 + K 1 1 ^ 2) =
        K 0 0 * K 1 0 * (Real.exp b ^ 2 - Real.exp t ^ 2) := by linarith
    calc _ = ((K • iy a).re * ((K 1 0 * Real.exp a) ^ 2 + K 1 1 ^ 2)) *
        ((K • iy b).re * ((K 1 0 * Real.exp b) ^ 2 + K 1 1 ^ 2)) := by ring
      _ = _ := by rw [ha2, hb2]; ring
  by_contra hcon
  rw [not_le] at hcon
  have h2 := mul_pos hcon (mul_pos (hpos a) (hpos b))
  rw [h1] at h2
  have h3 := mul_nonneg (sq_nonneg (K 0 0 * K 1 0)) (neg_nonneg.mpr hab)
  linarith

/-- The translate of `α` through a crossing. -/
noncomputable def tr (α : ClosedGeodesic S) (x : ℝ → ℍ) (p : ℝ × ℝ) :
    S.G ⧸ Subgroup.zpowers α.deck :=
  open Classical in
  if h : ∃ g : S.G, α.lift p.1 = g • x p.2 then ((h.choose⁻¹ : S.G) : S.G ⧸ _) else ((1 : S.G) : _)

lemma tr_eq (α : ClosedGeodesic S) (x : ℝ → ℍ) (p : ℝ × ℝ) (g : S.G)
    (hg : α.lift p.1 = g • x p.2) : tr α x p = ((g⁻¹ : S.G) : S.G ⧸ Subgroup.zpowers α.deck) := by
  have h : ∃ g : S.G, α.lift p.1 = g • x p.2 := ⟨g, hg⟩
  unfold tr
  rw [dif_pos h]
  have h1 := h.choose_spec
  have h2 : h.choose = g := by
    have h3 : (g⁻¹ * h.choose) • x p.2 = x p.2 := by
      rw [mul_smul, ← h1, hg, inv_smul_smul]
    have h4 := S.free _ _ h3
    exact (inv_mul_eq_one.mp h4).symm
  rw [h2]

lemma X_W (α : ClosedGeodesic S) (x : ℝ → ℍ) (hx : Isometry x)
    (a b : ℝ) (hab : a ≤ b) : (X α x a b).Finite ∧
      (X α x a b).ncard ≤ (W α (x a) (x b)).ncard ∧
      (W α (x a) (x b)).ncard ≤ (X α x a b).ncard + (W α (x b) (x b)).ncard := by
  have hWf := W_finite α
  have hmaps : Set.MapsTo (tr α x) (X α x a b) (W α (x a) (x b)) := by
    rintro ⟨s, t⟩ ⟨-, h2, g, h3, -⟩
    simp only at h2 h3
    refine ⟨g⁻¹, (tr_eq α x (s, t) g h3).symm, ?_⟩
    obtain ⟨K, hK⟩ := line_normal (fun τ => (fr α)⁻¹ • g • x τ)
      ((smul_isometry (fr α)⁻¹).comp ((isometry_smul ℍ g).comp hx))
    unfold side
    rw [inv_inv, hK a, hK b]
    refine sign_change K s t a b ?_ h2.1 h2.2.le
    rw [← hK, ← h3, fr_spec, inv_smul_smul]
  have hinj : Set.InjOn (tr α x) (X α x a b) := by
    rintro ⟨s, t⟩ ⟨h1, -, g, h3, h4⟩ ⟨s', t'⟩ ⟨h1', -, g', h3', -⟩ he
    simp only at h1 h1' h3 h3'
    rw [tr_eq α x (s, t) g h3, tr_eq α x (s', t') g' h3', QuotientGroup.eq] at he
    obtain ⟨k, hk⟩ := he
    simp only [inv_inv] at hk
    have h5 : α.lift (s' + k * α.length) = g • x t' := by
      rw [← deck_zpow_smul, hk, h3', mul_smul, inv_smul_smul]
    obtain ⟨e1, e2⟩ := cross_unique α.lift x α.unitSpeed hx g s t _ t' h3 h5 h4
    have hl := α.length_pos
    have hk0 : k = 0 := by
      have a1 : (k : ℝ) < 1 := by
        by_contra hc; rw [not_lt] at hc
        have := h1.2; have := h1'.1
        nlinarith
      have a2 : (-1 : ℝ) < k := by
        by_contra hc; rw [not_lt] at hc
        have := h1.1; have := h1'.2
        nlinarith
      have a1' : k < 1 := by exact_mod_cast a1
      have a2' : -1 < k := by exact_mod_cast a2
      omega
    rw [hk0] at e1
    simp only [Int.cast_zero, zero_mul, add_zero] at e1
    rw [e1, e2]
  have hXf : (X α x a b).Finite := Set.Finite.of_injOn hmaps hinj (hWf _ _)
  refine ⟨hXf, Set.ncard_le_ncard_of_injOn _ hmaps hinj (hWf _ _), ?_⟩
  have hsub : W α (x a) (x b) ⊆ tr α x '' X α x a b ∪ W α (x b) (x b) := by
    rintro q ⟨g, rfl, h⟩
    obtain ⟨t, ht, g', s, hs, hq, he⟩ := hit α x hx.continuous a b hab g h
    have hαs : α.lift s = g'⁻¹ • x t := by rw [he, inv_smul_smul]
    by_cases hr : Set.range α.lift = (fun z : ℍ => g'⁻¹ • z) '' Set.range x
    · right
      refine ⟨g', hq, ?_⟩
      have : g'⁻¹ • x b ∈ Set.range α.lift := by rw [hr]; exact ⟨x b, ⟨b, rfl⟩, rfl⟩
      obtain ⟨τ, hτ⟩ := this
      rw [← hτ, side_lift]; simp
    · rcases ht.2.lt_or_eq with h1 | h1
      · left
        refine ⟨(s, t), ⟨hs, ⟨ht.1, h1⟩, g'⁻¹, hαs, hr⟩, ?_⟩
        rw [tr_eq α x (s, t) g'⁻¹ hαs, inv_inv, hq]
      · right
        refine ⟨g', hq, ?_⟩
        rw [← h1, ← hαs, side_lift]; simp
  refine (Set.ncard_le_ncard hsub ((hXf.image _).union (hWf _ _))).trans
    ((Set.ncard_union_le _ _).trans ?_)
  have := Set.ncard_image_le (f := tr α x) hXf
  omega

/-- Segments with nearby endpoints have nearly the same number of crossings with `α`. -/
lemma X_compare (hS : CompactSpace S.Points) (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α : ClosedGeodesic S) (x x' : ℝ → ℍ), Isometry x → Isometry x' → ∀ a b a' b' : ℝ,
      a ≤ b → a' ≤ b' → dist (x a) (x' a') ≤ D → dist (x b) (x' b') ≤ D →
      ((X α x a b).ncard : ℝ) ≤ (X α x' a' b').ncard + C * (α.length + 1) := by
  obtain ⟨C, hC0, hC⟩ := W_bound hS D
  refine ⟨3 * C, by positivity, fun α x x' hx hx' a b a' b' hab hab' ha hb => ?_⟩
  have hD : 0 ≤ D := dist_nonneg.trans ha
  have hWf := W_finite α
  have h1 := (X_W α x hx a b hab).2.1
  have h2 := (X_W α x' hx' a' b' hab').2.2
  have t1 := (Set.ncard_le_ncard (W_triangle α (x a) (x' a') (x b))
    ((hWf _ _).union (hWf _ _))).trans (Set.ncard_union_le _ _)
  have t2 := (Set.ncard_le_ncard (W_triangle α (x' a') (x' b') (x b))
    ((hWf _ _).union (hWf _ _))).trans (Set.ncard_union_le _ _)
  have b1 := (hC α _ _ ha).2
  have b2 := (hC α (x' b') (x b) (by rwa [dist_comm])).2
  have b3 := (hC α (x' b') (x' b') (by simpa using hD)).2
  have hall : (X α x a b).ncard ≤ (W α (x a) (x' a')).ncard +
      ((X α x' a' b').ncard + (W α (x' b') (x' b')).ncard + (W α (x' b') (x b)).ncard) := by omega
  have hall' : ((X α x a b).ncard : ℝ) ≤ (W α (x a) (x' a')).ncard +
      ((X α x' a' b').ncard + (W α (x' b') (x' b')).ncard + (W α (x' b') (x b)).ncard) := by
    exact_mod_cast hall
  linarith

/-- For a fixed `α`, on any surface, segments with nearby endpoints have nearly the same number of
crossings with `α`. -/
lemma X_compare_fixed (α : ClosedGeodesic S) (D : ℝ) : ∃ C : ℕ,
    ∀ (x x' : ℝ → ℍ), Isometry x → Isometry x' → ∀ a b a' b' : ℝ,
      a ≤ b → a' ≤ b' → dist (x a) (x' a') ≤ D → dist (x b) (x' b') ≤ D →
      (X α x a b).ncard ≤ (X α x' a' b').ncard + C := by
  obtain ⟨C, hC⟩ := W_fixed α D
  refine ⟨3 * C, fun x x' hx hx' a b a' b' hab hab' ha hb => ?_⟩
  have hD : 0 ≤ D := dist_nonneg.trans ha
  have hWf := W_finite α
  have h1 := (X_W α x hx a b hab).2.1
  have h2 := (X_W α x' hx' a' b' hab').2.2
  have t1 := (Set.ncard_le_ncard (W_triangle α (x a) (x' a') (x b))
    ((hWf _ _).union (hWf _ _))).trans (Set.ncard_union_le _ _)
  have t2 := (Set.ncard_le_ncard (W_triangle α (x' a') (x' b') (x b))
    ((hWf _ _).union (hWf _ _))).trans (Set.ncard_union_le _ _)
  have b1 := (hC _ _ ha).2
  have b2 := (hC (x' b') (x b) (by rwa [dist_comm])).2
  have b3 := (hC (x' b') (x' b') (by simpa using hD)).2
  omega

lemma X_add (α : ClosedGeodesic S) (x : ℝ → ℍ) (hx : Isometry x)
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (X α x a c).ncard = (X α x a b).ncard + (X α x b c).ncard := by
  have h : X α x a c = X α x a b ∪ X α x b c := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_ge t b with h | h
      · exact Or.inl ⟨h1, ⟨h2.1, h⟩, h3⟩
      · exact Or.inr ⟨h1, ⟨h, h2.2⟩, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, ⟨h2.1, h2.2.trans_le hbc⟩, h3⟩
      · exact ⟨h1, ⟨hab.trans h2.1, h2.2⟩, h3⟩
  rw [h, Set.ncard_union_eq ?_ (X_W α x hx a b hab).1 (X_W α x hx b c hbc).1]
  rw [Set.disjoint_left]
  rintro ⟨s, t⟩ ⟨-, h2, -⟩ ⟨-, h2', -⟩
  exact absurd h2.2 (not_lt.mpr h2'.1)

lemma X_shift (α c : ClosedGeodesic S) (a b : ℝ) :
    (X α c.lift (a + c.length) (b + c.length)).ncard = (X α c.lift a b).ncard := by
  have h : X α c.lift (a + c.length) (b + c.length) =
      (fun p : ℝ × ℝ => (p.1, p.2 + c.length)) '' X α c.lift a b := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(s, t - c.length), ⟨h1, ⟨?_, ?_⟩, ?_⟩, by simp⟩
      · have := h2.1; simp only at this ⊢; linarith
      · have := h2.2; simp only at this ⊢; linarith
      · rw [← meet_shift α c 1]
        simpa using h3
    · rintro ⟨⟨s', t'⟩, ⟨h1, h2, h3⟩, h4⟩
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine ⟨h1, ⟨?_, ?_⟩, ?_⟩
      · have := h2.1; simp only at this ⊢; linarith
      · have := h2.2; simp only at this ⊢; linarith
      · have := (meet_shift α c 1 s' t').mpr h3
        simpa using this
  rw [h, Set.ncard_image_of_injective]
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  simpa using h

/-- Any full period may be used to compute the intersection number. -/
lemma X_period (α c : ClosedGeodesic S) (τ : ℝ) :
    (X α c.lift τ (τ + c.length)).ncard = (X α c.lift 0 c.length).ncard := by
  have hl := c.length_pos
  have hs := X_shift α c
  have ha := X_add α c.lift c.unitSpeed
  rcases le_total 0 τ with h | h
  · have h1 := ha 0 τ (τ + c.length) h (by linarith)
    have h2 := ha 0 c.length (τ + c.length) hl.le (by linarith)
    have h3 := hs 0 τ
    rw [zero_add] at h3
    omega
  · have h1 := ha τ 0 c.length h hl.le
    have h2 := ha τ (τ + c.length) c.length (by linarith) (by linarith)
    have h3 := hs τ 0
    rw [zero_add] at h3
    omega

/-! ### Curves of bounded length -/

/-- The square of an isometry translating a geodesic line is the standard translation. -/
lemma sq_rep (P : SL(2, ℝ)) (d : S.G) (τ : ℝ) (h : ∀ t, d • P • iy t = P • iy (t + τ)) (z : ℍ) :
    d ^ 2 • P • z = P • Dm (2 * τ) • z := by
  obtain ⟨m, hm⟩ := isometry_normal (fun z : ℍ => P⁻¹ • d • P • z)
    ((smul_isometry P⁻¹).comp ((isometry_smul ℍ d).comp (smul_isometry P)))
  have hiy : ∀ t, P⁻¹ • d • P • iy t = iy (t + τ) := by
    intro t
    rw [h, inv_smul_smul]
  have hmD : ∀ z : ℍ, m • z = Dm τ • z := by
    apply eq_Dm_smul
    intro t
    rcases hm with hm | hm
    · rw [← hm, hiy]
    · have := hm (iy t)
      rw [rfx_iy] at this
      rw [← this, hiy]
  have hstep2 : (∀ z : ℍ, d • P • z = P • Dm τ • z) ∨
      (∀ z : ℍ, d • P • z = P • Dm τ • rfx z) := by
    rcases hm with hm | hm
    · left; intro z; rw [← hmD, ← hm, smul_inv_smul]
    · right; intro z; rw [← hmD, ← hm, smul_inv_smul]
  rw [pow_two, mul_smul, two_mul, ← Dm_mul, mul_smul]
  rcases hstep2 with h2 | h2
  · rw [h2, h2]
  · rw [h2, h2, Dm_rfx, Dm_rfx, Dm_rfx, rfx_rfx]

lemma deck_sq (c : ClosedGeodesic S) (z : ℍ) :
    c.deck ^ 2 • fr c • z = fr c • Dm (2 * c.length) • z :=
  sq_rep (fr c) c.deck c.length (fun t => by rw [← fr_spec, c.deck_smul, fr_spec]) z

lemma Dm_smul (L : ℝ) (z : ℍ) : (Dm L • z).re = Real.exp L * z.re ∧
    (Dm L • z).im = Real.exp L * z.im := by
  have h : Dm L • z = UpperHalfPlane.mk ⟨Real.exp L * z.re, Real.exp L * z.im⟩
      (mul_pos (Real.exp_pos L) z.im_pos) := by
    have h1 : Real.exp L * Real.exp (-(L / 2)) = Real.exp (L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [smul_eq_iff]
    simp only [Dm00, Dm01, Dm10, Dm11]
    change _ = Real.exp L * z.re * _ - Real.exp L * z.im * _ ∧
      _ = Real.exp L * z.im * _ + Real.exp L * z.re * _
    constructor
    · linear_combination -z.re * h1
    · linear_combination -z.im * h1
  rw [h]; exact ⟨rfl, rfl⟩

lemma cosh_disp (L : ℝ) (z : ℍ) : Real.cosh (dist z (Dm L • z)) =
    Real.cosh L + z.re ^ 2 / z.im ^ 2 * (Real.cosh L - 1) := by
  obtain ⟨h1, h2⟩ := Dm_smul L z
  have hz := z.im_pos
  have hE := Real.exp_pos L
  rw [cosh_dist_eq, h1, h2, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

lemma disp_deck (c : ClosedGeodesic S) (z : ℍ) :
    2 * c.length ≤ dist z (c.deck ^ 2 • z) ∧
      (dist z (c.deck ^ 2 • z) = 2 * c.length → ∃ t, z = c.lift t) := by
  have hl := c.length_pos
  obtain ⟨w, hw⟩ : ∃ w, w = (fr c)⁻¹ • z := ⟨_, rfl⟩
  have hz : z = fr c • w := by rw [hw, smul_inv_smul]
  have hd : dist z (c.deck ^ 2 • z) = dist w (Dm (2 * c.length) • w) := by
    rw [hz, deck_sq, dist_smul]
  have hc := cosh_disp (2 * c.length) w
  have h1 : 1 < Real.cosh (2 * c.length) := Real.one_lt_cosh.mpr (by positivity)
  have hwi := w.im_pos
  constructor
  · rw [hd]
    have h2 : Real.cosh (2 * c.length) ≤ Real.cosh (dist w (Dm (2 * c.length) • w)) := by
      rw [hc]
      have : 0 ≤ w.re ^ 2 / w.im ^ 2 * (Real.cosh (2 * c.length) - 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    rw [Real.cosh_le_cosh, abs_of_pos (by positivity), abs_of_nonneg dist_nonneg] at h2
    exact h2
  · intro h
    rw [hd] at h
    rw [h] at hc
    have h2 : w.re ^ 2 / w.im ^ 2 * (Real.cosh (2 * c.length) - 1) = 0 := by linarith
    have h3 := (mul_eq_zero.mp h2).resolve_right (by linarith)
    have h4 : w.re = 0 := by
      rcases div_eq_zero_iff.mp h3 with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.mp h
      · exact absurd h (by positivity)
    apply mem_of_side
    unfold side
    rw [← hw]; exact h4

/-- Closed geodesics with conjugate deck transformations agree up to translation and a shift of the
parameter. -/
lemma same_curve (c c' : ClosedGeodesic S) (g : S.G) (h : g * c.deck * g⁻¹ = c'.deck) :
    c'.length = c.length ∧ ∃ τ, ∀ t, g • c.lift t = c'.lift (t + τ) := by
  have hl := c.length_pos
  have hsq : ∀ z : ℍ, c'.deck ^ 2 • g • z = g • c.deck ^ 2 • z := by
    intro z
    rw [← h]
    simp only [pow_two, mul_smul, inv_smul_smul]
  have hd1 : ∀ t, dist (g • c.lift t) (c'.deck ^ 2 • g • c.lift t) = 2 * c.length := by
    intro t
    rw [hsq, dist_smul, pow_two, mul_smul, c.deck_smul, c.deck_smul, c.unitSpeed.dist_eq,
      Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    ring
  have hd2 : dist (g⁻¹ • c'.lift 0) (c.deck ^ 2 • g⁻¹ • c'.lift 0) = 2 * c'.length := by
    have hl' := c'.length_pos
    rw [← dist_smul g, ← hsq, smul_inv_smul, pow_two, mul_smul, c'.deck_smul, c'.deck_smul,
      c'.unitSpeed.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    ring
  have hle1 := (disp_deck c' (g • c.lift 0)).1
  have hle2 := (disp_deck c (g⁻¹ • c'.lift 0)).1
  rw [hd1] at hle1
  rw [hd2] at hle2
  have hlen : c'.length = c.length := by linarith
  refine ⟨hlen, ?_⟩
  have hon : ∀ t, ∃ s, g • c.lift t = c'.lift s := fun t =>
    (disp_deck c' (g • c.lift t)).2 (by rw [hd1, hlen])
  choose φ hφ using hon
  have hiso : ∀ s t, |φ s - φ t| = |s - t| := by
    intro s t
    rw [← Real.dist_eq, ← c'.unitSpeed.dist_eq, ← hφ, ← hφ, dist_smul, c.unitSpeed.dist_eq,
      Real.dist_eq]
  have hper : φ c.length = φ 0 + c.length := by
    apply c'.unitSpeed.injective
    rw [← hφ, ← hlen, ← c'.deck_smul, ← hφ, ← h, mul_smul, mul_smul, inv_smul_smul, c.deck_smul,
      hlen, zero_add]
  refine ⟨φ 0, fun t => ?_⟩
  rw [hφ]
  congr 1
  have h1 := hiso t 0
  have h2 := hiso t c.length
  rw [hper] at h2
  rw [sub_zero] at h1
  rcases abs_eq_abs.mp h1 with h3 | h3
  · linarith
  · rcases abs_eq_abs.mp h2 with h4 | h4
    · linarith
    · linarith

lemma i_eq (α c c' : ClosedGeodesic S) (g : S.G)
    (h : g * c.deck * g⁻¹ = c'.deck) : intersectionNumber α c' = intersectionNumber α c := by
  obtain ⟨hl, τ, hτ⟩ := same_curve c c' g h
  have hrange : Set.range c'.lift = (fun z : ℍ => g • z) '' Set.range c.lift := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨_, ⟨t - τ, rfl⟩, ?_⟩
      simp only [hτ]; congr 1; ring
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t + τ, (hτ t).symm⟩
  have hset : X α c'.lift τ (τ + c'.length) =
      (fun p : ℝ × ℝ => (p.1, p.2 + τ)) '' X α c.lift 0 c.length := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨h1, h2, g₁, h3, h4⟩
      refine ⟨(s, t - τ), ⟨h1, ⟨?_, ?_⟩, g₁ * g, ?_, ?_⟩, by simp⟩
      · have := h2.1; simp only at this ⊢; linarith
      · have := h2.2; simp only at this ⊢; linarith
      · simp only at h3 ⊢
        rw [mul_smul, hτ, sub_add_cancel, h3]
      · rw [hrange, Set.image_image] at h4
        simpa only [mul_smul] using h4
    · rintro ⟨⟨s', t'⟩, ⟨h1, h2, g₁, h3, h4⟩, h5⟩
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine ⟨h1, ⟨?_, ?_⟩, g₁ * g⁻¹, ?_, ?_⟩
      · have := h2.1; simp only at this ⊢; linarith
      · have := h2.2; simp only at this ⊢; linarith
      · simp only at h3 ⊢
        rw [← hτ, mul_smul, inv_smul_smul, h3]
      · rw [hrange, Set.image_image]
        simpa only [mul_smul, inv_smul_smul] using h4
  have h1 : (X α c'.lift 0 c'.length).ncard = (X α c.lift 0 c.length).ncard := by
    rw [← X_period α c' τ, hset, Set.ncard_image_of_injective]
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simpa using h
  unfold intersectionNumber
  exact congrArg Nat.cast h1

/-- On a closed surface pointwise convergence is uniform on curves of bounded length. -/
theorem uniform_bounded (hS : CompactSpace S.Points) (γ : ℕ → ClosedGeodesic S)
    (F : ClosedGeodesic S → ℝ) (hF : ∀ c, Tendsto (fun n => ratio γ n c) atTop (𝓝 (F c)))
    (R : ℝ) : TendstoUniformlyOn (ratio γ) F atTop {c | c.length ≤ R} := by
  obtain ⟨D, hD, hball⟩ := exists_ball hS (iy 0)
  have hfin := finite_near (S := S) (iy 0) (D + |R|)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have key : ∀ᶠ n in atTop, ∀ d ∈ {g : S.G | ∃ z : ℍ, dist z (iy 0) ≤ D + |R| ∧
      dist (g • z) (iy 0) ≤ D + |R|}, ∀ (c : ClosedGeodesic S) (k : S.G),
      k * c.deck * k⁻¹ = d → dist (F c) (ratio γ n c) < ε := by
    rw [Filter.eventually_all_finite hfin]
    intro d _
    by_cases hex : ∃ (c : ClosedGeodesic S) (k : S.G), k * c.deck * k⁻¹ = d
    · obtain ⟨c₀, k₀, h₀⟩ := hex
      have h1 := (Metric.tendsto_nhds.mp (hF c₀)) ε hε
      filter_upwards [h1] with n hn c k hk
      have hr : ∀ n, ratio γ n c = ratio γ n c₀ := by
        intro n
        unfold ratio
        rw [i_eq (γ n) c₀ c (k⁻¹ * k₀) ?_]
        have : c.deck = k⁻¹ * d * k := by rw [← hk]; group
        rw [this, ← h₀]; group
      have hFc : F c = F c₀ := by
        refine tendsto_nhds_unique (hF c) ?_
        simp only [hr]; exact hF c₀
      rw [hr, hFc, dist_comm]; exact hn
    · exact Filter.Eventually.of_forall fun n c k hk => absurd ⟨c, k, hk⟩ hex
  filter_upwards [key] with n hn c hc
  obtain ⟨k, hk⟩ := hball (c.lift 0)
  have hR : 0 ≤ |R| := abs_nonneg R
  refine hn (k * c.deck * k⁻¹) ⟨k • c.lift 0, by linarith, ?_⟩ c k rfl
  rw [mul_smul, mul_smul, inv_smul_smul, c.deck_smul]
  have h1 := dist_triangle (k • c.lift (0 + c.length)) (k • c.lift 0) (iy 0)
  rw [dist_smul, c.unitSpeed.dist_eq, Real.dist_eq, zero_add, sub_zero,
    abs_of_pos c.length_pos] at h1
  have h2 : c.length ≤ R := hc
  have h3 := le_abs_self R
  rw [zero_add]
  linarith

/-! ### Matrices of deck transformations -/

lemma cosh_norm (M : SL(2, ℝ)) : 2 * Real.cosh (dist (M • iy 0) (iy 0)) =
    M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  have hdet := det_eq M
  obtain ⟨e1, e2⟩ := (smul_eq_iff M (iy 0) _).mp rfl
  have hv := (M • iy 0).im_pos
  rw [cosh_dist_eq]
  simp only [iy_re, iy_im, Real.exp_zero] at e1 e2 ⊢
  generalize (M • iy 0).re = u at *
  generalize (M • iy 0).im = v at *
  have h1 : M 0 1 = u * M 1 1 - v * M 1 0 := by linarith
  have h2 : M 0 0 = v * M 1 1 + u * M 1 0 := by linarith
  have h3 : v * (M 1 1 ^ 2 + M 1 0 ^ 2) = 1 := by
    rw [h1, h2] at hdet; linear_combination hdet
  rw [h1, h2, mul_div_assoc', div_eq_iff (by positivity)]
  linear_combination (-2 * (u ^ 2 + v ^ 2 + 1)) * h3

lemma le_two_cosh (d : ℝ) : d ≤ 2 * Real.cosh d := by
  rw [Real.cosh_eq]
  have := Real.add_one_le_exp d
  have := Real.exp_pos (-d)
  linarith

/-- The deck transformation `g` acts as the matrix `M` in the coordinates given by `P`. -/
def Rep (P : SL(2, ℝ)) (g : S.G) (M : SL(2, ℝ)) : Prop := ∀ z : ℍ, g • P • z = P • M • z

lemma Rep.mul {P : SL(2, ℝ)} {g g' : S.G} {M M' : SL(2, ℝ)} (h : Rep P g M) (h' : Rep P g' M') :
    Rep P (g * g') (M * M') := fun z => by rw [mul_smul, h', h, mul_smul]

lemma Rep.inv {P : SL(2, ℝ)} {g : S.G} {M : SL(2, ℝ)} (h : Rep P g M) : Rep P g⁻¹ M⁻¹ :=
  fun z => by rw [inv_smul_eq_iff, h, smul_inv_smul]

lemma Rep.pow {P : SL(2, ℝ)} {g : S.G} {L : ℝ} (h : Rep P g (Dm L)) (m : ℕ) :
    Rep P (g ^ m) (Dm (m * L)) := by
  induction m with
  | zero =>
    have : Dm 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    intro z; simp [this]
  | succ m ih =>
    have h1 := ih.mul h
    rw [Dm_mul] at h1
    rw [pow_succ]
    have : ((m + 1 : ℕ) : ℝ) * L = m * L + L := by push_cast; ring
    rw [this]; exact h1

lemma Rep.cosh {P : SL(2, ℝ)} {g : S.G} {M : SL(2, ℝ)} (h : Rep P g M) :
    2 * Real.cosh (dist (g • P • iy 0) (P • iy 0)) =
      M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  rw [h, dist_smul, cosh_norm]

lemma dichotomy (P : SL(2, ℝ)) (g : S.G) :
    ∃ M : SL(2, ℝ), Rep P g M ∨ ∀ z : ℍ, g • P • z = P • M • rfx z := by
  obtain ⟨M, hM⟩ := isometry_normal (fun z : ℍ => P⁻¹ • g • P • z)
    ((smul_isometry P⁻¹).comp ((isometry_smul ℍ g).comp (smul_isometry P)))
  refine ⟨M, hM.imp (fun h z => ?_) (fun h z => ?_)⟩
  · rw [← h, smul_inv_smul]
  · rw [← h, smul_inv_smul]

/-- Discreteness: displacements of a point cannot accumulate. -/
lemma no_accum (p : ℍ) (f : ℕ → S.G) (A B t : ℝ) (hB : 0 < B) (ht : 0 < t)
    (h : ∀ m : ℕ, 2 * Real.cosh (dist (f m • p) p) = A + B * Real.exp (-(m * t))) : False := by
  have hfin := finite_near (S := S) p (max 0 (A + B))
  have hinj : Function.Injective f := by
    intro m m' hm
    have h1 := h m
    have h2 := h m'
    rw [hm] at h1
    have h3 : B * Real.exp (-(m * t)) = B * Real.exp (-(m' * t)) := by linarith
    have h4 := Real.exp_injective (mul_left_cancel₀ hB.ne' h3)
    have h5 : (m : ℝ) * t = m' * t := by linarith
    exact_mod_cast mul_right_cancel₀ ht.ne' h5
  refine Set.infinite_of_injective_forall_mem hinj (fun m => ?_) hfin
  refine ⟨p, by simp, le_max_of_le_right ?_⟩
  refine (le_two_cosh _).trans ?_
  rw [h m]
  have : Real.exp (-(m * t)) ≤ 1 := by rw [Real.exp_le_one_iff]; simp; positivity
  nlinarith

/-- A deck transformation sharing one fixed point at infinity with a hyperbolic one shares both. -/
lemma no_share (P : SL(2, ℝ)) (a b : S.G) (L : ℝ) (hL : 0 < L) (M : SL(2, ℝ))
    (ha : Rep P a (Dm L)) (hb : Rep P b M) (h : M 0 1 = 0 ∨ M 1 0 = 0) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  have hEE : ∀ m : ℕ, Real.exp (m * L / 2) * Real.exp (-(m * L / 2)) = 1 := fun m => by
    rw [← Real.exp_add]; simp
  have h4 : ∀ m : ℕ, Real.exp (-(m * (2 * L))) = Real.exp (-(m * L / 2)) ^ 4 := fun m => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rcases h with h | h
  · refine ⟨h, ?_⟩
    by_contra hne
    refine no_accum (P • iy 0) (fun m => a ^ m * b * (a ^ m)⁻¹) (M 0 0 ^ 2 + M 1 1 ^ 2)
      (M 1 0 ^ 2) (2 * L) (by positivity) (by positivity) fun m => ?_
    rw [(((ha.pow m).mul hb).mul (ha.pow m).inv).cosh, h4]
    simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
      Dm11, h]
    have := hEE m
    generalize Real.exp (m * L / 2) = E at *
    generalize Real.exp (-(m * L / 2)) = E' at *
    linear_combination (M 0 0 ^ 2 + M 1 1 ^ 2) * (E * E' + 1) * this
  · refine ⟨?_, h⟩
    by_contra hne
    refine no_accum (P • iy 0) (fun m => (a ^ m)⁻¹ * b * a ^ m) (M 0 0 ^ 2 + M 1 1 ^ 2)
      (M 0 1 ^ 2) (2 * L) (by positivity) (by positivity) fun m => ?_
    rw [(((ha.pow m).inv.mul hb).mul (ha.pow m)).cosh, h4]
    simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
      Dm11, h]
    have := hEE m
    generalize Real.exp (m * L / 2) = E at *
    generalize Real.exp (-(m * L / 2)) = E' at *
    linear_combination (M 0 0 ^ 2 + M 1 1 ^ 2) * (E * E' + 1) * this

lemma Rep_conj (P : SL(2, ℝ)) (a k : S.G) (K : SL(2, ℝ)) (L : ℝ) (ha : Rep P a (Dm L))
    (hK : Rep P k K ∨ ∀ z : ℍ, k • P • z = P • K • rfx z) :
    Rep P (k * a * k⁻¹) (K * Dm L * K⁻¹) := by
  rcases hK with hK | hK
  · exact (hK.mul ha).mul hK.inv
  · intro z
    have h1 : k⁻¹ • P • z = P • rfx (K⁻¹ • z) := by
      rw [inv_smul_eq_iff, hK, rfx_rfx, smul_inv_smul]
    rw [mul_smul, mul_smul, h1, ha, hK, Dm_rfx, rfx_rfx, mul_smul, mul_smul]

lemma exists_transverse (hS : CompactSpace S.Points) (P : SL(2, ℝ)) (a : S.G) (L : ℝ) (hL : 0 < L)
    (ha : Rep P a (Dm L)) : ∃ (b : S.G) (M : SL(2, ℝ)), Rep P b M ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : Real.exp (-(L / 2)) < Real.exp (L / 2) := Real.exp_lt_exp.mpr (by linarith)
  -- every translate of the base point lies on the axis
  have horb : ∀ k : S.G, ∃ s, k • P • iy 0 = P • iy s := by
    intro k
    obtain ⟨K, hK⟩ := dichotomy P k
    have hb := Rep_conj P a k K L ha hK
    have hz : (K * Dm L * K⁻¹) 0 1 = 0 ∧ (K * Dm L * K⁻¹) 1 0 = 0 := by
      apply no_share P a _ L hL _ ha hb
      by_cases h : (K * Dm L * K⁻¹) 0 1 = 0
      · exact Or.inl h
      · exact Or.inr (hcon _ _ hb h)
    simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
      Dm11] at hz
    have hne : Real.exp (L / 2) - Real.exp (-(L / 2)) ≠ 0 := by linarith
    have h1 : K 0 0 * K 0 1 = 0 := by
      apply (mul_eq_zero.mp (?_ : _ * (Real.exp (L / 2) - Real.exp (-(L / 2))) = 0)).resolve_right
        hne
      linear_combination -hz.1
    have h2 : K 1 0 * K 1 1 = 0 := by
      apply (mul_eq_zero.mp (?_ : _ * (Real.exp (L / 2) - Real.exp (-(L / 2))) = 0)).resolve_right
        hne
      linear_combination hz.2
    have hki : k • P • iy 0 = P • K • iy 0 := by
      rcases hK with hK | hK
      · exact hK _
      · rw [hK, rfx_iy]
    have hdet := det_eq K
    obtain ⟨e1, e2⟩ := (smul_eq_iff K (iy 0) _).mp rfl
    simp only [iy_re, iy_im, Real.exp_zero] at e1 e2
    have h3 : (K • iy 0).re * (K 1 0 ^ 2 + K 1 1 ^ 2) = 0 := by
      have h4 : K 0 0 * K 1 0 + K 0 1 * K 1 1 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · have : K 1 0 ≠ 0 := by rintro h'; rw [h, h'] at hdet; simp at hdet
          have := (mul_eq_zero.mp h2).resolve_left this
          rw [h, this]; ring
        · have : K 1 1 ≠ 0 := by rintro h'; rw [h, h'] at hdet; simp at hdet
          have := (mul_eq_zero.mp h2).resolve_right this
          rw [h, this]; ring
      linear_combination h4 - K 1 1 * e1 - K 1 0 * e2
    have h5 : K 1 0 ^ 2 + K 1 1 ^ 2 ≠ 0 := by
      intro h
      have a1 : K 1 0 = 0 := by nlinarith [sq_nonneg (K 1 0), sq_nonneg (K 1 1)]
      have a2 : K 1 1 = 0 := by nlinarith [sq_nonneg (K 1 0), sq_nonneg (K 1 1)]
      rw [a1, a2] at hdet; simp at hdet
    have h6 := (mul_eq_zero.mp h3).resolve_right h5
    refine ⟨Real.log (K • iy 0).im, ?_⟩
    rw [hki]
    congr 1
    apply UpperHalfPlane.ext_re_im
    · simpa using h6
    · rw [iy_im, Real.exp_log (UpperHalfPlane.im_pos _)]
  -- but translates of the base point come close to every point
  obtain ⟨D, hD, hball⟩ := exists_ball hS (P • iy 0)
  let w : ℍ := UpperHalfPlane.mk ⟨Real.cosh D + 1, 1⟩ one_pos
  have w1 : w.re = Real.cosh D + 1 := rfl
  have w2 : w.im = 1 := rfl
  obtain ⟨g, hg⟩ := hball (P • w)
  obtain ⟨s, hs⟩ := horb g⁻¹
  have h1 : dist w (iy s) ≤ D := by
    rw [← dist_smul P, ← hs, ← dist_smul g, smul_inv_smul]; exact hg
  have h2 : Real.cosh (dist w (iy s)) ≤ Real.cosh D := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hD]; exact h1
  rw [cosh_dist_eq, w1, w2, iy_re, iy_im, div_le_iff₀ (by positivity)] at h2
  have hc := Real.one_le_cosh D
  nlinarith [sq_nonneg (Real.exp s - Real.cosh D - 1), Real.exp_pos s]

lemma entry_bound (b00 b01 b10 b11 x x' : ℝ) (h01 : b01 ≠ 0) (h10 : b10 ≠ 0) (hx : 1 < x)
    (hx' : 0 < x') (hx1 : x' < 1) : ∃ C : ℝ, 0 < C ∧ ∀ p q r s m : ℝ, p * s - q * r = 1 → 0 ≤ m →
      |p + s| ≤ m → |p * x + s * x'| ≤ m → |p * b00 + q * b10 + (r * b01 + s * b11)| ≤ m →
      p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 ≤ C * (m ^ 2 + 1) := by
  have hδ : 0 < x - x' := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = ((x + 1) / (x - x')) ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨k, hk⟩ : ∃ k, k = 3 * (1 + c * b00 ^ 2 + c * b11 ^ 2) + 2 * |b01 * b10| * (c + 1) :=
    ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  refine ⟨2 * c + k / b10 ^ 2 + k / b01 ^ 2 + 1, by positivity, ?_⟩
  intro p q r s m hdet hm h1 h2 h3
  have hp : p ^ 2 ≤ c * m ^ 2 := by
    have h : |p| ≤ (x + 1) / (x - x') * m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ, ← abs_of_pos hδ, ← abs_mul]
      have : p * (x - x') = (p * x + s * x') - x' * (p + s) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hx']
      have := mul_le_mul_of_nonneg_left h1 hx'.le
      nlinarith
    rw [hc, ← mul_pow, ← sq_abs]
    gcongr
  have hs : s ^ 2 ≤ c * m ^ 2 := by
    have h : |s| ≤ (x + 1) / (x - x') * m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ, ← abs_of_pos hδ, ← abs_mul]
      have : s * (x - x') = x * (p + s) - (p * x + s * x') := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by linarith : 0 < x)]
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ x)
      nlinarith
    rw [hc, ← mul_pow, ← sq_abs]
    gcongr
  have hsum : (q * b10 + r * b01) ^ 2 ≤ 3 * (1 + c * b00 ^ 2 + c * b11 ^ 2) * m ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t, t = p * b00 + q * b10 + (r * b01 + s * b11) := ⟨_, rfl⟩
    rw [← ht] at h3
    have ht2 : t ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; gcongr
    have e : q * b10 + r * b01 = t - p * b00 - s * b11 := by rw [ht]; ring
    have a1 : p ^ 2 * b00 ^ 2 ≤ c * m ^ 2 * b00 ^ 2 := by gcongr
    have a2 : s ^ 2 * b11 ^ 2 ≤ c * m ^ 2 * b11 ^ 2 := by gcongr
    rw [e]
    nlinarith [sq_nonneg (t + p * b00), sq_nonneg (t + s * b11), sq_nonneg (p * b00 - s * b11)]
  have hprod : -(2 * ((q * b10) * (r * b01))) ≤ 2 * |b01 * b10| * (c * m ^ 2 + 1) := by
    have e : -((q * b10) * (r * b01)) = (b01 * b10) * (1 - p * s) := by
      linear_combination (b01 * b10) * hdet
    have a1 : |1 - p * s| ≤ c * m ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p + s), sq_nonneg (p - s)]
    have a2 : (b01 * b10) * (1 - p * s) ≤ |b01 * b10| * (c * m ^ 2 + 1) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr
    linarith
  have huv : (q * b10) ^ 2 + (r * b01) ^ 2 ≤ k * (m ^ 2 + 1) := by
    have a0 : 0 ≤ |b01 * b10| := abs_nonneg _
    have a1 : 0 ≤ |b01 * b10| * m ^ 2 := by positivity
    have a2 : 0 ≤ |b01 * b10| * c := by positivity
    have a3 : 0 ≤ 3 * (1 + c * b00 ^ 2 + c * b11 ^ 2) := by positivity
    rw [hk]
    nlinarith
  have hq : q ^ 2 ≤ k / b10 ^ 2 * (m ^ 2 + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r * b01)]
  have hr : r ^ 2 ≤ k / b01 ^ 2 * (m ^ 2 + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (q * b10)]
  nlinarith

/-- Sum of the squares of the entries. -/
def nrm (M : SL(2, ℝ)) : ℝ := M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2

lemma nrm_nonneg (M : SL(2, ℝ)) : 0 ≤ nrm M := by unfold nrm; positivity

lemma nrm_mul (A B : SL(2, ℝ)) : nrm (A * B) ≤ nrm A * nrm B := by
  unfold nrm
  simp only [mul_entry]
  nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0), sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0), sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]

/-- Every orientation preserving deck transformation becomes, after composition with one of
finitely many, a matrix whose trace is comparable to its norm. -/
lemma choose_f₁ (hS : CompactSpace S.Points) (P : SL(2, ℝ)) (a : S.G) (L : ℝ) (hL : 0 < L)
    (ha : Rep P a (Dm L)) : ∃ C Cf : ℝ, 0 < C ∧ 0 ≤ Cf ∧ ∀ (g : S.G) (A : SL(2, ℝ)), Rep P g A →
      ∃ f : S.G, dist (f • P • iy 0) (P • iy 0) ≤ Cf ∧ ∃ E : SL(2, ℝ), Rep P (g * f) E ∧
        nrm E ≤ C * ((E 0 0 + E 1 1) ^ 2 + 1) := by
  obtain ⟨b, B, hb, h01, h10⟩ := exists_transverse hS P a L hL ha
  obtain ⟨C₁, hC₁, hbd⟩ := entry_bound (B 0 0) (B 0 1) (B 1 0) (B 1 1) (Real.exp (L / 2))
    (Real.exp (-(L / 2))) h01 h10 (by rw [Real.one_lt_exp_iff]; positivity) (Real.exp_pos _)
    (by rw [Real.exp_lt_one_iff]; linarith)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = nrm 1 + nrm (Dm L) + nrm B := ⟨_, rfl⟩
  have n1 := nrm_nonneg 1
  have n2 := nrm_nonneg (Dm L)
  have n3 := nrm_nonneg B
  have h1 : Rep P (1 : S.G) 1 := fun z => by rw [one_smul, one_smul]
  refine ⟨C₁ * (σ + 1), dist (a • P • iy 0) (P • iy 0) + dist (b • P • iy 0) (P • iy 0),
    by have : 0 ≤ σ := by linarith
       positivity, by positivity, fun g A hg => ?_⟩
  have key : ∀ (f : S.G) (M : SL(2, ℝ)), Rep P f M → nrm M ≤ σ →
      dist (f • P • iy 0) (P • iy 0) ≤
        dist (a • P • iy 0) (P • iy 0) + dist (b • P • iy 0) (P • iy 0) →
      nrm A ≤ C₁ * (|(A * M) 0 0 + (A * M) 1 1| ^ 2 + 1) →
      ∃ f : S.G, dist (f • P • iy 0) (P • iy 0) ≤
        dist (a • P • iy 0) (P • iy 0) + dist (b • P • iy 0) (P • iy 0) ∧
        ∃ E : SL(2, ℝ), Rep P (g * f) E ∧ nrm E ≤ C₁ * (σ + 1) * ((E 0 0 + E 1 1) ^ 2 + 1) := by
    intro f M hf hM hd hA
    refine ⟨f, hd, A * M, hg.mul hf, (nrm_mul A M).trans ?_⟩
    rw [sq_abs] at hA
    have h2 : 0 ≤ C₁ * (((A * M) 0 0 + (A * M) 1 1) ^ 2 + 1) := by positivity
    calc nrm A * nrm M ≤ C₁ * (((A * M) 0 0 + (A * M) 1 1) ^ 2 + 1) * (σ + 1) := by
          apply mul_le_mul hA (by linarith) (nrm_nonneg M) h2
      _ = _ := by ring
  have t0 : (A * 1) 0 0 + (A * 1) 1 1 = A 0 0 + A 1 1 := by rw [mul_one]
  have t1 : (A * Dm L) 0 0 + (A * Dm L) 1 1 =
      A 0 0 * Real.exp (L / 2) + A 1 1 * Real.exp (-(L / 2)) := by
    simp only [mul_entry, Dm00, Dm01, Dm10, Dm11]; ring
  have t2 : (A * B) 0 0 + (A * B) 1 1 =
      A 0 0 * B 0 0 + A 0 1 * B 1 0 + (A 1 0 * B 0 1 + A 1 1 * B 1 1) := by
    simp only [mul_entry]
  have hmain : ∀ m : ℝ, 0 ≤ m → |(A * 1) 0 0 + (A * 1) 1 1| ≤ m →
      |(A * Dm L) 0 0 + (A * Dm L) 1 1| ≤ m → |(A * B) 0 0 + (A * B) 1 1| ≤ m →
      nrm A ≤ C₁ * (m ^ 2 + 1) := by
    intro m hm h2 h3 h4
    rw [t0] at h2
    rw [t1] at h3
    rw [t2] at h4
    exact hbd _ _ _ _ m (det_eq A) hm h2 h3 h4
  obtain ⟨u, hu⟩ : ∃ u, u = |(A * 1) 0 0 + (A * 1) 1 1| := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = |(A * Dm L) 0 0 + (A * Dm L) 1 1| := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = |(A * B) 0 0 + (A * B) 1 1| := ⟨_, rfl⟩
  have da : 0 ≤ dist (a • P • iy 0) (P • iy 0) := dist_nonneg
  have db : 0 ≤ dist (b • P • iy 0) (P • iy 0) := dist_nonneg
  by_cases c1 : v ≤ u ∧ w ≤ u
  · refine key 1 1 h1 (by linarith) (by rw [one_smul, dist_self]; linarith)
      (hmain _ (abs_nonneg _) le_rfl ?_ ?_)
    · rw [← hu, ← hv]; exact c1.1
    · rw [← hu, ← hw]; exact c1.2
  · by_cases c2 : u ≤ v ∧ w ≤ v
    · refine key a (Dm L) ha (by linarith) (by linarith) (hmain _ (abs_nonneg _) ?_ le_rfl ?_)
      · rw [← hu, ← hv]; exact c2.1
      · rw [← hv, ← hw]; exact c2.2
    · have c3 : u ≤ w ∧ v ≤ w := by
        rw [not_and_or, not_le, not_le] at c1 c2
        constructor <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> linarith
      refine key b B hb (by linarith) (by linarith) (hmain _ (abs_nonneg _) ?_ ?_ le_rfl)
      · rw [← hu, ← hw]; exact c3.1
      · rw [← hv, ← hw]; exact c3.2

lemma rfx_conj (K : SL(2, ℝ)) : ∃ K' : SL(2, ℝ), ∀ z : ℍ, rfx (K • rfx z) = K' • z := by
  have hd := det_eq K
  let K' : SL(2, ℝ) := ⟨!![K 0 0, -K 0 1; -K 1 0, K 1 1], by
    rw [Matrix.det_fin_two_of]; linarith⟩
  have k00 : K' 0 0 = K 0 0 := rfl
  have k01 : K' 0 1 = -K 0 1 := rfl
  have k10 : K' 1 0 = -K 1 0 := rfl
  have k11 : K' 1 1 = K 1 1 := rfl
  refine ⟨K', fun z => Eq.symm ?_⟩
  obtain ⟨h1, h2⟩ := (smul_eq_iff K (rfx z) _).mp rfl
  rw [smul_eq_iff, k00, k01, k10, k11]
  simp only [rfx_re, rfx_im] at *
  constructor <;> linarith

lemma choose_f (hS : CompactSpace S.Points) (P : SL(2, ℝ)) (a : S.G) (L : ℝ) (hL : 0 < L)
    (ha : Rep P a (Dm L)) : ∃ C Cf : ℝ, 0 < C ∧ 0 ≤ Cf ∧ ∀ g : S.G,
      ∃ f : S.G, dist (f • P • iy 0) (P • iy 0) ≤ Cf ∧ ∃ E : SL(2, ℝ), Rep P (g * f) E ∧
        nrm E ≤ C * ((E 0 0 + E 1 1) ^ 2 + 1) := by
  obtain ⟨C, Cf, hC, hCf, h⟩ := choose_f₁ hS P a L hL ha
  by_cases hr : ∃ (r : S.G) (K : SL(2, ℝ)), ∀ z : ℍ, r • P • z = P • K • rfx z
  · obtain ⟨r, K, hK⟩ := hr
    obtain ⟨K', hK'⟩ := rfx_conj K
    refine ⟨C, Cf + dist (r • P • iy 0) (P • iy 0), hC, by positivity, fun g => ?_⟩
    obtain ⟨A, hA | hA⟩ := dichotomy P g
    · obtain ⟨f, h1, h2⟩ := h g A hA
      exact ⟨f, h1.trans (le_add_of_nonneg_right dist_nonneg), h2⟩
    · have hrep : Rep P (g * r) (A * K') := fun z => by
        rw [mul_smul, hK, hA, hK', mul_smul]
      obtain ⟨f, h1, E, h2, h3⟩ := h _ _ hrep
      refine ⟨r * f, ?_, E, by rwa [← mul_assoc], h3⟩
      have h4 := dist_triangle (r • f • P • iy 0) (r • P • iy 0) (P • iy 0)
      rw [dist_smul] at h4
      rw [mul_smul]; linarith
  · refine ⟨C, Cf, hC, hCf, fun g => ?_⟩
    obtain ⟨A, hA | hA⟩ := dichotomy P g
    · exact h g A hA
    · exact absurd ⟨g, A, hA⟩ hr

/-! ### Axes near the base point -/

/-- The matrix `G` translates along the image of the vertical geodesic under some `H`. -/
def HasAxis (G : SL(2, ℝ)) : Prop := ∃ L : ℝ, 0 < L ∧
  (∃ H : SL(2, ℝ), ∀ z : ℍ, G • H • z = H • Dm L • z) ∧
    (2 * Real.cosh (L / 2)) ^ 2 = (G 0 0 + G 1 1) ^ 2

lemma HasAxis.of_conj (V G : SL(2, ℝ)) (h : HasAxis (V * G * V⁻¹)) : HasAxis G := by
  obtain ⟨L, hL, ⟨H, hH⟩, ht⟩ := h
  refine ⟨L, hL, ⟨V⁻¹ * H, fun z => ?_⟩, ?_⟩
  · have := hH z
    rw [mul_smul, mul_smul] at this
    rw [mul_smul, mul_smul, ← this, inv_smul_smul]
  · have hd := det_eq V
    have : (V * G * V⁻¹) 0 0 + (V * G * V⁻¹) 1 1 = G 0 0 + G 1 1 := by
      simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11]
      linear_combination (G 0 0 + G 1 1) * hd
    rw [ht, this]

lemma HasAxis.of_pos (G : SL(2, ℝ)) (htr : 2 < G 0 0 + G 1 1) : HasAxis G := by
  have main : ∀ G : SL(2, ℝ), G 0 1 ≠ 0 → 2 < G 0 0 + G 1 1 → HasAxis G := by
    intro G h01 htr
    obtain ⟨L, hL, ⟨H, hH⟩, hc⟩ := axis_exists G h01 htr
    refine ⟨L, hL, ⟨H, fun z => ?_⟩, ?_⟩
    · have h1 := eq_Dm_smul (H⁻¹ * G * H) L (fun t => by
        rw [mul_smul, mul_smul, hH, inv_smul_smul]) z
      rw [← h1, mul_smul, mul_smul, smul_inv_smul]
    · rw [← hc, Real.cosh_eq]; ring
  have hdet := det_eq G
  by_cases h01 : G 0 1 = 0
  · let V : ℝ → SL(2, ℝ) := fun v => ⟨!![1, v; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    let T : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩
    have T00 : T 0 0 = 0 := rfl
    have T01 : T 0 1 = -1 := rfl
    have T10 : T 1 0 = 1 := rfl
    have T11 : T 1 1 = 0 := rfl
    have V00 : V 1 0 0 = 1 := rfl
    have V01 : V 1 0 1 = 1 := rfl
    have V10 : V 1 1 0 = 0 := rfl
    have V11 : V 1 1 1 = 1 := rfl
    by_cases h10 : G 1 0 = 0
    · apply HasAxis.of_conj (V 1)
      apply main
      · simp only [mul_entry, inv_entry01, inv_entry11, V00, V01, h01, h10]
        intro h
        have h1 : G 1 1 = G 0 0 := by linarith
        rw [h01, h1] at hdet
        rw [h1] at htr
        nlinarith
      · simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, V00, V01, V10,
          V11, h01, h10]
        linarith
    · apply HasAxis.of_conj T
      apply main
      · simp only [mul_entry, inv_entry01, inv_entry11, T00, T01, h01]
        intro h
        apply h10; linarith
      · simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, T00, T01, T10,
          T11, h01]
        linarith
  · exact main G h01 htr

lemma HasAxis.of_trace (G : SL(2, ℝ)) (htr : 9 < (G 0 0 + G 1 1) ^ 2) : HasAxis G := by
  rcases le_total 0 (G 0 0 + G 1 1) with h | h
  · exact HasAxis.of_pos G (by nlinarith)
  · have e : ∀ i j, (-G) i j = -G i j := fun i j => by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    obtain ⟨L, hL, ⟨H, hH⟩, hc⟩ := HasAxis.of_pos (-G) (by rw [e, e]; nlinarith)
    refine ⟨L, hL, ⟨H, fun z => ?_⟩, ?_⟩
    · rw [← hH, smul_eq_iff]
      obtain ⟨h1, h2⟩ := (smul_eq_iff (-G) (H • z) _).mp rfl
      rw [e, e, e, e] at h1
      rw [e, e, e] at h2
      constructor <;> linarith
    · rw [hc, e, e]; ring

/-- If the trace is comparable to the norm, the axis passes near the base point. -/
lemma axis_near (E H : SL(2, ℝ)) (L C : ℝ) (hC : 0 < C)
    (hH : ∀ z : ℍ, E • H • z = H • Dm L • z)
    (ht : (2 * Real.cosh (L / 2)) ^ 2 = (E 0 0 + E 1 1) ^ 2) (htr : 9 < (E 0 0 + E 1 1) ^ 2)
    (hE : nrm E ≤ C * ((E 0 0 + E 1 1) ^ 2 + 1)) :
    ∃ τ, dist (H • iy τ) (iy 0) ≤ 2 * (1 + 2 * C) := by
  obtain ⟨w, hw⟩ : ∃ w, w = H⁻¹ • iy 0 := ⟨_, rfl⟩
  have hi : iy 0 = H • w := by rw [hw, smul_inv_smul]
  have h1 := cosh_norm E
  have h2 : dist (E • iy 0) (iy 0) = dist w (Dm L • w) := by
    rw [hi, hH, dist_smul, dist_comm]
  rw [h2, cosh_disp] at h1
  have h3 : (2 * Real.cosh (L / 2)) ^ 2 = 2 * Real.cosh L + 2 := by
    have : Real.cosh L = 2 * Real.cosh (L / 2) ^ 2 - 1 := by
      have a1 := Real.cosh_two_mul (L / 2)
      have a2 := Real.cosh_sq (L / 2)
      rw [show 2 * (L / 2) = L by ring] at a1
      linarith
    rw [this]; ring
  rw [h3] at ht
  unfold nrm at hE
  rw [← h1, ← ht] at hE
  rw [← ht] at htr
  have hv := w.im_pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = w.re ^ 2 / w.im ^ 2 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  rw [← hρ] at hE
  have h4 : ρ ≤ 2 * C := by
    by_contra hcon
    rw [not_le] at hcon
    have h5 : 0 < Real.cosh L - 1 := by linarith
    have h6 := mul_lt_mul_of_pos_right hcon h5
    nlinarith
  have hs : 0 < Real.sqrt (w.re ^ 2 + w.im ^ 2) := by positivity
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ w.re ^ 2 + w.im ^ 2)
  refine ⟨Real.log (Real.sqrt (w.re ^ 2 + w.im ^ 2)), ?_⟩
  rw [hi, dist_smul, dist_comm]
  refine (le_two_cosh _).trans ?_
  rw [cosh_dist_eq, iy_re, iy_im, Real.exp_log hs]
  generalize Real.sqrt (w.re ^ 2 + w.im ^ 2) = R at *
  have h7 : ((w.re - 0) ^ 2 + w.im ^ 2 + R ^ 2) / (2 * w.im * R) = R / w.im := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-w.im) * hsq
  rw [h7]
  have h8 : (R / w.im) ^ 2 = 1 + ρ := by
    rw [hρ, div_pow, hsq]; field_simp; ring
  have h9 : 0 < R / w.im := by positivity
  nlinarith

/-- Translate a closed geodesic by a deck transformation. -/
def transl (k : S.G) (c : ClosedGeodesic S) : ClosedGeodesic S where
  lift := fun t => k • c.lift t
  unitSpeed := (isometry_smul ℍ k).comp c.unitSpeed
  length := c.length
  length_pos := c.length_pos
  deck := k * c.deck * k⁻¹
  deck_smul := fun t => by rw [mul_smul, mul_smul, inv_smul_smul, c.deck_smul]

/-- **Closing lemma.**  On a closed surface each geodesic segment is followed, up to a uniform
error at the endpoints, by one period of a closed geodesic. -/
theorem closing (hS : CompactSpace S.Points) (α : ClosedGeodesic S) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ x y : ℍ, ∃ c : ClosedGeodesic S, dist (c.lift 0) x ≤ C₀ ∧ dist (c.lift c.length) y ≤ C₀ := by
  have hl := α.length_pos
  have ha : Rep (fr α) (α.deck ^ 2) (Dm (2 * α.length)) := deck_sq α
  obtain ⟨C, Cf, hC, hCf, hf⟩ := choose_f hS (fr α) _ _ (by positivity) ha
  have hα0 : α.lift 0 = fr α • iy 0 := fr_spec α 0
  rw [← hα0] at hf
  obtain ⟨D, hD, hball⟩ := exists_ball hS (α.lift 0)
  refine ⟨2 * (1 + 2 * C) + Cf + D + α.length + 10 * C, by positivity, fun x y => ?_⟩
  obtain ⟨g₁, h₁⟩ := hball x
  obtain ⟨g₂, h₂⟩ := hball y
  obtain ⟨f, hf1, E, hE, hE2⟩ := hf (g₁ * g₂⁻¹)
  have hey : dist ((g₁ * g₂⁻¹ * f) • α.lift 0) (g₁ • y) ≤ Cf + D := by
    have h3 : dist ((g₁ * g₂⁻¹ * f) • α.lift 0) (g₁ • y) = dist (f • α.lift 0) (g₂ • y) := by
      rw [mul_smul, mul_smul, dist_smul, ← dist_smul g₂, smul_inv_smul]
    have h4 := dist_triangle (f • α.lift 0) (α.lift 0) (g₂ • y)
    rw [dist_comm (α.lift 0)] at h4
    rw [h3]; linarith
  -- it is enough to work near the base point
  suffices h : ∃ c : ClosedGeodesic S, dist (c.lift 0) (α.lift 0) ≤ 2 * (1 + 2 * C) ∧
      dist (c.lift c.length) (g₁ • y) ≤ 2 * (1 + 2 * C) + Cf + D + α.length + 10 * C by
    obtain ⟨c, h3, h4⟩ := h
    refine ⟨transl g₁⁻¹ c, ?_, ?_⟩
    · change dist (g₁⁻¹ • c.lift 0) x ≤ _
      rw [← dist_smul g₁, smul_inv_smul]
      have := dist_triangle (c.lift 0) (α.lift 0) (g₁ • x)
      rw [dist_comm (α.lift 0)] at this
      linarith
    · change dist (g₁⁻¹ • c.lift c.length) y ≤ _
      rw [← dist_smul g₁, smul_inv_smul]
      exact h4
  rcases lt_or_ge 9 ((E 0 0 + E 1 1) ^ 2) with htr | htr
  · obtain ⟨L, hL, ⟨H, hH⟩, ht⟩ := HasAxis.of_trace E htr
    obtain ⟨τ, hτ⟩ := axis_near E H L C hC hH ht htr hE2
    let c : ClosedGeodesic S :=
      { lift := fun t => fr α • H • iy (t + τ)
        unitSpeed := (smul_isometry (fr α)).comp ((smul_isometry H).comp
          (iy_isometry.comp (Isometry.of_dist_eq fun a b => by simp)))
        length := L
        length_pos := hL
        deck := g₁ * g₂⁻¹ * f
        deck_smul := fun t => by
          rw [hE, hH, Dm_iy]; congr 3; ring }
    have hc0 : dist (c.lift 0) (α.lift 0) ≤ 2 * (1 + 2 * C) := by
      change dist (fr α • H • iy (0 + τ)) _ ≤ _
      rw [hα0, dist_smul, zero_add]; exact hτ
    refine ⟨c, hc0, ?_⟩
    have h3 : c.lift c.length = (g₁ * g₂⁻¹ * f) • c.lift 0 := by
      have := c.deck_smul 0
      rw [zero_add] at this
      exact this.symm
    have h4 := dist_triangle (c.lift c.length) ((g₁ * g₂⁻¹ * f) • α.lift 0) (g₁ • y)
    rw [h3, dist_smul] at h4
    rw [h3]
    linarith
  · refine ⟨α, by rw [dist_self]; positivity, ?_⟩
    have h3 : dist ((g₁ * g₂⁻¹ * f) • α.lift 0) (α.lift 0) ≤ 10 * C := by
      refine (le_two_cosh _).trans ?_
      have := hE.cosh
      rw [← hα0] at this
      rw [this]
      change nrm E ≤ _
      nlinarith
    have h4 := dist_triangle (α.lift α.length) (α.lift 0) (g₁ • y)
    have h5 := dist_triangle (α.lift 0) ((g₁ * g₂⁻¹ * f) • α.lift 0) (g₁ • y)
    rw [dist_comm (α.lift 0) ((g₁ * g₂⁻¹ * f) • α.lift 0)] at h5
    have h6 : dist (α.lift α.length) (α.lift 0) = α.length := by
      rw [α.unitSpeed.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hl]
    linarith

/-! ### Uniform convergence relative to length -/

lemma X_sum (α : ClosedGeodesic S) (x : ℝ → ℍ) (hx : Isometry x)
    (T : ℝ) (hT : 0 ≤ T) (k : ℕ) : (X α x 0 (k * T)).ncard =
      ∑ j ∈ Finset.range k, (X α x (j * T) ((j + 1 : ℕ) * T)).ncard := by
  induction k with
  | zero =>
    have : X α x 0 ((0 : ℕ) * T) = ∅ := by
      ext ⟨s, t⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h, -⟩
      have h1 := h.1
      have h2 := h.2
      simp only [Nat.cast_zero, zero_mul] at h1 h2
      linarith
    rw [this]; simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    refine X_add α x hx _ _ _ (by positivity) ?_
    push_cast
    nlinarith

lemma ratio_mult (γ : ℕ → ClosedGeodesic S) (n : ℕ) (c : ClosedGeodesic S) (m : ℕ) (hm : 0 < m) :
    ratio γ n (mult c m hm) = m * ratio γ n c := by
  unfold ratio intersectionNumber
  rw [crossings_mult]; push_cast; ring

/-- On a closed surface, for long geodesics `γ n`, pointwise convergence of the functions
`i(γ n, ·) / l(γ n)` is uniform over all closed geodesics relative to their length. -/
theorem uniform_relative (hS : CompactSpace S.Points) (γ : ℕ → ClosedGeodesic S)
    (F : ClosedGeodesic S → ℝ) (hF : ∀ c, Tendsto (fun n => ratio γ n c) atTop (𝓝 (F c)))
    (hlong : Tendsto (fun n => (γ n).length) atTop atTop) :
    TendstoUniformly (fun n c => ratio γ n c / c.length) (fun c => F c / c.length) atTop := by
  obtain ⟨C₀, hC₀, hclose⟩ := closing hS (γ 0)
  obtain ⟨C, hC, hcmp⟩ := X_compare hS C₀
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * C + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨T, hT, hTε⟩ : ∃ T : ℝ, 0 < T ∧ 2 * B / T < ε := by
    refine ⟨2 * B / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε * (2 * B / ε + 1) = 2 * B + ε := by field_simp
    linarith
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (uniform_bounded hS γ F hF (2 * T + 2 * C₀)) 1 one_pos
  have hgood := hunif.and (hlong.eventually_ge_atTop 1)
  filter_upwards [hgood] with n hn c
  have hl := c.length_pos
  -- pass to a long multiple of `c`
  obtain ⟨m, hm⟩ := exists_nat_gt (T / c.length)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [div_lt_iff₀ hl] at hm
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = m * c.length := ⟨_, rfl⟩
  rw [← hΛ] at hm
  have hΛ0 : 0 < Λ := hT.trans hm
  -- cut it into `k` pieces of length `T'` between `T` and `2 * T`
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊Λ / T⌋₊ := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [hk]; apply Nat.le_floor; rw [Nat.cast_one, le_div_iff₀ hT]; linarith
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkle : (k : ℝ) * T ≤ Λ := by
    have := Nat.floor_le (by positivity : 0 ≤ Λ / T)
    rwa [← hk, le_div_iff₀ hT] at this
  have hklt : Λ < (k + 1) * T := by
    have := Nat.lt_floor_add_one (Λ / T)
    rwa [← hk, div_lt_iff₀ hT] at this
  obtain ⟨T', hT'⟩ : ∃ T', T' = Λ / k := ⟨_, rfl⟩
  have hkT : (k : ℝ) * T' = Λ := by rw [hT']; field_simp
  have hT'0 : 0 < T' := by rw [hT']; positivity
  have hT'2 : T' ≤ 2 * T := by
    rw [hT', div_le_iff₀ (by positivity)]
    nlinarith
  choose d hd0 hd1 using fun j : ℕ => hclose (c.lift (j * T')) (c.lift ((j + 1 : ℕ) * T'))
  have hdlen : ∀ j, (d j).length ≤ 2 * T + 2 * C₀ := by
    intro j
    have h1 : dist ((d j).lift (d j).length) ((d j).lift 0) = (d j).length := by
      rw [(d j).unitSpeed.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (d j).length_pos]
    have h2 : dist (c.lift ((j + 1 : ℕ) * T')) (c.lift (j * T')) = T' := by
      rw [c.unitSpeed.dist_eq, Real.dist_eq]
      have : ((j + 1 : ℕ) : ℝ) * T' - j * T' = T' := by push_cast; ring
      rw [this, abs_of_pos hT'0]
    have h3 := dist_triangle4 ((d j).lift (d j).length) (c.lift ((j + 1 : ℕ) * T'))
      (c.lift (j * T')) ((d j).lift 0)
    have h4 := hd0 j
    rw [dist_comm] at h4
    have h5 := hd1 j
    linarith
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ∑ j ∈ Finset.range k, F (d j) := ⟨_, rfl⟩
  -- each good `n` has nearly the same value on the multiple
  have hest : ∀ n, ((∀ c ∈ {c : ClosedGeodesic S | c.length ≤ 2 * T + 2 * C₀},
      dist (F c) (ratio γ n c) < 1) ∧ 1 ≤ (γ n).length) →
      |ratio γ n (mult c m hm0) - Φ| ≤ k * B := by
    rintro n ⟨h1, h2⟩
    have hγ := (γ n).length_pos
    have hsum : ratio γ n (mult c m hm0) = ∑ j ∈ Finset.range k,
        ((X (γ n) c.lift (j * T') ((j + 1 : ℕ) * T')).ncard : ℝ) / (γ n).length := by
      rw [← Finset.sum_div]
      unfold ratio
      congr 1
      have := X_sum (γ n) c.lift c.unitSpeed T' hT'0.le k
      rw [hkT, hΛ] at this
      change ((X (γ n) c.lift 0 (m * c.length)).ncard : ℝ) = _
      rw [this]; push_cast; rfl
    rw [hsum, hΦ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range k,
        |((X (γ n) c.lift (j * T') ((j + 1 : ℕ) * T')).ncard : ℝ) / (γ n).length - F (d j)| ≤
          B := by
      intro j _
      have hj : (j : ℝ) * T' ≤ ((j + 1 : ℕ) : ℝ) * T' := by push_cast; nlinarith
      have a1 := hcmp (γ n) c.lift (d j).lift c.unitSpeed (d j).unitSpeed _ _ 0 (d j).length
        hj (d j).length_pos.le (by rw [dist_comm]; exact hd0 j) (by rw [dist_comm]; exact hd1 j)
      have a2 := hcmp (γ n) (d j).lift c.lift (d j).unitSpeed c.unitSpeed 0 (d j).length _ _
        (d j).length_pos.le hj (hd0 j) (hd1 j)
      have a3 := h1 (d j) (hdlen j)
      have a4 : ratio γ n (d j) = ((X (γ n) (d j).lift 0 (d j).length).ncard : ℝ) /
          (γ n).length := rfl
      rw [Real.dist_eq, a4] at a3
      generalize ((X (γ n) c.lift (j * T') ((j + 1 : ℕ) * T')).ncard : ℝ) = u at *
      generalize ((X (γ n) (d j).lift 0 (d j).length).ncard : ℝ) = v at *
      have a5 : |u / (γ n).length - v / (γ n).length| ≤ 2 * C := by
        rw [← sub_div, abs_div, abs_of_pos hγ, div_le_iff₀ hγ, abs_le]
        constructor <;> nlinarith
      rw [abs_sub_comm] at a3
      have a6 := abs_sub_le (u / (γ n).length) (v / (γ n).length) (F (d j))
      rw [hB]; linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  have hlim : |F (mult c m hm0) - Φ| ≤ k * B := by
    refine le_of_tendsto (((hF (mult c m hm0)).sub_const Φ).abs) ?_
    filter_upwards [hgood] with n' hn'
    exact hest n' hn'
  have hFm : F (mult c m hm0) = m * F c := by
    refine tendsto_nhds_unique (hF (mult c m hm0)) ?_
    simp only [ratio_mult]
    exact (hF c).const_mul _
  have h1 := hest n hn
  have h2 : |F (mult c m hm0) - ratio γ n (mult c m hm0)| ≤ 2 * (k * B) := by
    have := abs_sub_le (F (mult c m hm0)) Φ (ratio γ n (mult c m hm0))
    rw [abs_sub_comm Φ] at this
    linarith
  rw [hFm, ratio_mult, ← mul_sub, abs_mul, abs_of_pos hmR] at h2
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hl]
  refine lt_of_le_of_lt ?_ hTε
  rw [div_le_div_iff₀ hl hT]
  have h3 : (k : ℝ) * T * B ≤ m * c.length * B := by rw [← hΛ]; gcongr
  have h4 : (m : ℝ) * (|F c - ratio γ n c| * T) ≤ m * (2 * B * c.length) := by
    have := mul_le_mul_of_nonneg_right h2 hT.le
    linarith
  exact le_of_mul_le_mul_left h4 hmR

/-! ### Failure of uniform convergence -/

/-- For every sequence of closed geodesics on every surface, and every positive normalising
constant, uniform convergence on the set of closed geodesics fails.  Neither equidistribution nor
growth of the lengths is used. -/
theorem no_uniform (γ : ℕ → ClosedGeodesic S) (κ : ℝ) (hκ : 0 < κ) :
    ¬ TendstoUniformly (ratio γ) (fun c => κ * c.length) atTop := by
  intro hu
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformly_iff.mp hu) 1 one_pos).exists
  refine not_proportional (γ n) κ hκ (exact_of_bounded (γ n) κ fun c => ?_)
  have := hn c
  rwa [Real.dist_eq] at this

/-- The unconditional negative answer: no sequence of closed geodesics on any surface, whether or not
it is long or approximates the area, has `i(γ n, ·) / l(γ n)` converging uniformly to the length. -/
theorem no_uniform_length (γ : ℕ → ClosedGeodesic S) :
    ¬ TendstoUniformly (ratio γ) (fun c => c.length) atTop := fun hu =>
  no_uniform γ 1 one_pos (by simpa only [one_mul] using hu)

/-! ### Roots of deck transformations -/

/-- Deck transformations other than the identity move a given point by a definite amount. -/
lemma gap (p : ℍ) : ∃ ε : ℝ, 0 < ε ∧ ∀ g : S.G, dist (g • p) p < ε → g = 1 := by
  have hfin := finite_near (S := S) p 1
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ {g : S.G | ∃ z : ℍ, dist z p ≤ 1 ∧ dist (g • z) p ≤ 1},
      g ≠ 1 → ε < dist (g • p) p := by
    rw [Filter.eventually_all_finite hfin]
    intro g _
    by_cases hg : g = 1
    · exact Filter.Eventually.of_forall fun _ h => absurd hg h
    · have h0 : 0 < dist (g • p) p := dist_pos.mpr fun h => hg (S.free g p h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0)] with ε hε _
      exact hε
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  refine ⟨ε, h5, fun g hg => ?_⟩
  by_contra hne
  exact lt_irrefl _ ((h3 g ⟨p, by simp, by linarith⟩ hne).trans hg)

lemma deck_ne_one (c : ClosedGeodesic S) : c.deck ≠ 1 := by
  intro h
  have h1 := c.deck_smul 0
  rw [h, one_smul] at h1
  have h2 := c.unitSpeed.injective h1
  have := c.length_pos
  linarith

/-- A root of the deck transformation of `c` translates along `c` by the corresponding fraction of
the length. -/
lemma root_shift (c : ClosedGeodesic S) (w : S.G) (k : ℕ) (h : w ^ k = c.deck) :
    0 < k ∧ ∀ t, w • c.lift t = c.lift (t + c.length / k) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero] at h; exact absurd h.symm (deck_ne_one c)
    · exact h0
  refine ⟨hk, ?_⟩
  obtain ⟨-, τ, hτ⟩ := same_curve c c w (by rw [← h]; group)
  have hj : ∀ (j : ℕ) (t : ℝ), w ^ j • c.lift t = c.lift (t + j * τ) := by
    intro j
    induction j with
    | zero => intro t; simp
    | succ j ih => intro t; rw [pow_succ, mul_smul, hτ, ih]; congr 1; push_cast; ring
  have h1 := hj k 0
  rw [h, c.deck_smul] at h1
  have h2 := c.unitSpeed.injective h1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : τ = c.length / k := by rw [eq_div_iff hkR.ne']; linarith
  intro t; rw [hτ, h3]

/-- Every closed geodesic is an iterate of a primitive one. -/
lemma exists_root (c : ClosedGeodesic S) : ∃ (c' : ClosedGeodesic S) (k : ℕ), 0 < k ∧
    c'.Primitive ∧ c'.deck ^ k = c.deck ∧ c.length = k * c'.length ∧ c'.lift = c.lift := by
  have hl := c.length_pos
  obtain ⟨ε, hε, hgap⟩ := gap (S := S) (c.lift 0)
  let K : Set ℕ := {k | ∃ w : S.G, w ^ k = c.deck}
  have hne : K.Nonempty := ⟨1, c.deck, pow_one _⟩
  have hbd : BddAbove K := by
    refine ⟨⌊c.length / ε⌋₊, ?_⟩
    rintro k ⟨w, hw⟩
    obtain ⟨hk, hs⟩ := root_shift c w k hw
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    apply Nat.le_floor
    rw [le_div_iff₀ hε]
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w = 1 := by
      apply hgap
      rw [hs, c.unitSpeed.dist_eq, Real.dist_eq, zero_add, sub_zero, abs_of_pos (by positivity),
        div_lt_iff₀ hkR]
      linarith
    rw [h1, one_pow] at hw
    exact deck_ne_one c hw.symm
  obtain ⟨w, hw⟩ : sSup K ∈ K := Nat.sSup_mem hne hbd
  obtain ⟨hk, hs⟩ := root_shift c w _ hw
  have hkR : (0 : ℝ) < (sSup K : ℕ) := by exact_mod_cast hk
  refine ⟨⟨c.lift, c.unitSpeed, c.length / (sSup K : ℕ), by positivity, w, hs⟩, sSup K, hk, ?_, hw,
    ?_, rfl⟩
  · intro g j hj
    change g ^ j = w at hj
    have h1 : j * sSup K ∈ K := ⟨g, by rw [pow_mul, hj, hw]⟩
    have h2 := le_csSup hbd h1
    have h3 : j ≤ 1 := by
      by_contra hcon
      have : 2 * sSup K ≤ j * sSup K := Nat.mul_le_mul_right _ (by omega)
      omega
    have h4 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hj
      rw [← hj, one_pow] at hw
      exact deck_ne_one c hw.symm
    omega
  · change c.length = (sSup K : ℕ) * (c.length / (sSup K : ℕ))
    field_simp

/-- Two matrices with the same action agree up to sign. -/
lemma same_action (G G' : SL(2, ℝ)) (h : ∀ z : ℍ, G • z = G' • z) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ i j, G i j = ε * G' i j := by
  obtain ⟨N, hN⟩ : ∃ N, N = G'⁻¹ * G := ⟨_, rfl⟩
  have h1 : ∀ z : ℍ, N • z = z := fun z => by rw [hN, mul_smul, h, inv_smul_smul]
  obtain ⟨a1, a2⟩ := (smul_eq_iff N (iy 0) (iy 0)).mp (h1 _)
  obtain ⟨b1, b2⟩ := (smul_eq_iff N (iy 1) (iy 1)).mp (h1 _)
  simp only [iy_re, iy_im, Real.exp_zero] at a1 a2 b1 b2
  have hE : (1 : ℝ) < Real.exp 1 := by simp
  have hd := det_eq N
  generalize Real.exp 1 = E at *
  have h10 : N 1 0 = 0 := by
    have h2 : (E ^ 2 - 1) * N 1 0 = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (by nlinarith)
  have h01 : N 0 1 = 0 := by rw [h10] at a1; linarith
  have h11 : N 1 1 = N 0 0 := by linarith
  refine ⟨N 0 0, by rw [h10, h11] at hd; linarith, fun i j => ?_⟩
  have hG : G = G' * N := by rw [hN]; group
  rw [hG, mul_entry]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [h10]; ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [h01, h11]; ring

lemma Rep.change {P K M : SL(2, ℝ)} {g : S.G} (h : Rep (P * K) g M) :
    Rep P g (K * M * K⁻¹) := fun z => by
  have h1 := h (K⁻¹ • z)
  rw [mul_smul, smul_inv_smul] at h1
  rw [h1, mul_smul, mul_smul, mul_smul]

/-! ### Large elements are not proper powers -/

lemma est_a {k B Y r μ m01 m10 c : ℝ} (hk0 : 0 < k) (hY0 : 0 < Y) (hμ0 : 0 < μ)
    (hYr : k * Y ≤ r) (hμr : μ * r ≤ 2) (hμ2 : μ ≤ 2) (q01 : |m01| ≤ B) (q10 : |m10| ≤ B)
    (hc : 0 ≤ c) : |(μ * (Y ^ 3 * m01)) * (μ * ((Y ^ 3)⁻¹ * m10))| ≤
      (4 * B ^ 2 / k + c) / Y := by
  have e : (μ * (Y ^ 3 * m01)) * (μ * ((Y ^ 3)⁻¹ * m10)) = μ ^ 2 * (m01 * m10) := by
    field_simp
  rw [e, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg μ), le_div_iff₀ hY0]
  have h1 : μ * Y ≤ 2 / k := by
    rw [le_div_iff₀ hk0]
    have := mul_le_mul_of_nonneg_left hYr hμ0.le
    linarith
  have h3 : |m01| * |m10| ≤ B * B :=
    mul_le_mul q01 q10 (abs_nonneg _) ((abs_nonneg _).trans q01)
  have h4 : μ * (μ * Y) ≤ 2 * (2 / k) := mul_le_mul hμ2 h1 (by positivity) zero_le_two
  have h5 : μ * (μ * Y) * (|m01| * |m10|) ≤ 2 * (2 / k) * (B * B) :=
    mul_le_mul h4 h3 (by positivity) (by positivity)
  have h6 : 2 * (2 / k) * (B * B) = 4 * B ^ 2 / k := by ring
  linarith

lemma est_b {B Y r μ ν v m01 c₁ c₂ c₃ : ℝ} (hY0 : 0 < Y) (hμ0 : 0 < μ)
    (hB0 : 0 ≤ B) (hrY : r ≤ B * Y) (hμr : μ * r ≤ 2) (hνr : ν ≤ r ^ 2) (hv : |v| ≤ 2 * ν)
    (q01 : |m01| ≤ B) (hc : 0 ≤ c₁ + c₂ + c₃) (hr0 : 0 < r) :
    |v * (μ * (Y ^ 3 * m01)) * (Y ^ 5)⁻¹| ≤ (c₁ + 4 * B ^ 2 + c₂ + c₃) / Y := by
  have e : v * (μ * (Y ^ 3 * m01)) * (Y ^ 5)⁻¹ = v * μ * m01 / Y ^ 2 := by field_simp
  have hY2 : 0 < Y ^ 2 := by positivity
  rw [e, abs_div, abs_mul, abs_mul, abs_of_pos hμ0, abs_of_pos hY2, div_le_div_iff₀ hY2 hY0]
  have h2 : ν * μ ≤ 2 * (B * Y) := by
    have h3 := mul_le_mul_of_nonneg_right hνr hμ0.le
    have h4 := mul_le_mul_of_nonneg_right hμr hr0.le
    have h5 : r ^ 2 * μ = μ * r * r := by ring
    linarith
  have h3 : |v| * μ ≤ 2 * (2 * (B * Y)) := by
    have := mul_le_mul_of_nonneg_right hv hμ0.le
    linarith
  have h4 : |v| * μ * |m01| ≤ 2 * (2 * (B * Y)) * B :=
    mul_le_mul h3 q01 (abs_nonneg _) (by positivity)
  have h5 := mul_le_mul_of_nonneg_right h4 hY0.le
  have h6 := mul_nonneg hc hY2.le
  have h7 : (c₁ + 4 * B ^ 2 + c₂ + c₃) * Y ^ 2 =
      2 * (2 * (B * Y)) * B * Y + (c₁ + c₂ + c₃) * Y ^ 2 := by ring
  linarith

lemma est_c {k A B Y r μ ν s m10 c₁ c₂ : ℝ} (hk0 : 0 < k) (hY0 : 0 < Y) (hr : 1 < r)
    (hμ0 : 0 < μ) (hν0 : 0 < ν) (hYr : k * Y ≤ r) (hμb : μ * r ^ 3 ≤ 2 * ν)
    (hμr : μ * r ≤ 2) (hνr : ν ≤ r ^ 2) (hsb : |s| * r ^ 3 * Y ^ 3 ≤ 2 * A) (hs2 : |s| ≤ 1 / 2)
    (q10 : |m10| ≤ B) (hkA : (k ^ 3)⁻¹ ≤ A) (hc : 0 ≤ c₁ + c₂) :
    |(μ * ((Y ^ 3)⁻¹ * m10)) * (ν⁻¹ * (1 + s) - ν * s) * Y ^ 5| ≤
      (c₁ + 8 * B * A + c₂) / Y := by
  have hr0 : 0 < r := by linarith
  have hνi0 : 0 < ν⁻¹ := by positivity
  have hνν : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν0.ne'
  obtain ⟨hs3, hs4⟩ := abs_le.mp hs2
  have e : (μ * ((Y ^ 3)⁻¹ * m10)) * (ν⁻¹ * (1 + s) - ν * s) * Y ^ 5 =
      μ * Y ^ 2 * (ν⁻¹ * (1 + s) - ν * s) * m10 := by field_simp
  have hp : 0 < μ * Y ^ 2 := by positivity
  rw [e, le_div_iff₀ hY0, abs_mul, abs_mul, abs_of_pos hp]
  have h1 : |ν⁻¹ * (1 + s) - ν * s| ≤ 2 * ν⁻¹ + ν * |s| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hνi0, abs_of_pos hν0]
    have h0 : |1 + s| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left h0 hνi0.le
    linarith
  have h2 : μ * ν⁻¹ * Y ^ 3 ≤ 2 * A := by
    have h3 : μ * ν⁻¹ * r ^ 3 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hμb hνi0.le
      have e1 : μ * ν⁻¹ * r ^ 3 = μ * r ^ 3 * ν⁻¹ := by ring
      have e2 : 2 * ν * ν⁻¹ = 2 := by rw [mul_assoc, hνν, mul_one]
      linarith
    have h4 : Y ^ 3 ≤ (k ^ 3)⁻¹ * r ^ 3 := by
      rw [le_inv_mul_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hYr 3
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ μ * ν⁻¹)
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (k ^ 3)⁻¹)
    have e3 : μ * ν⁻¹ * ((k ^ 3)⁻¹ * r ^ 3) = (k ^ 3)⁻¹ * (μ * ν⁻¹ * r ^ 3) := by ring
    linarith
  have h5 : μ * ν * |s| * Y ^ 3 ≤ 4 * A := by
    have h6 : μ * ν ≤ 2 * r ^ 3 := by
      have h7 := mul_le_mul_of_nonneg_left hνr hμ0.le
      have h8 := mul_le_mul_of_nonneg_right hμr hr0.le
      have h9 : r ≤ r ^ 3 := le_self_pow₀ hr.le (by norm_num)
      have e1 : μ * r ^ 2 = μ * r * r := by ring
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ |s| * Y ^ 3)
    have e1 : μ * ν * (|s| * Y ^ 3) = μ * ν * |s| * Y ^ 3 := by ring
    have e2 : 2 * r ^ 3 * (|s| * Y ^ 3) = 2 * (|s| * r ^ 3 * Y ^ 3) := by ring
    linarith
  have h6 : μ * Y ^ 2 * |ν⁻¹ * (1 + s) - ν * s| ≤ μ * Y ^ 2 * (2 * ν⁻¹ + ν * |s|) :=
    mul_le_mul_of_nonneg_left h1 hp.le
  have h7 : μ * Y ^ 2 * (2 * ν⁻¹ + ν * |s|) * Y ≤ 8 * A := by
    have e1 : μ * Y ^ 2 * (2 * ν⁻¹ + ν * |s|) * Y =
        2 * (μ * ν⁻¹ * Y ^ 3) + μ * ν * |s| * Y ^ 3 := by ring
    linarith
  have h8 := mul_le_mul_of_nonneg_right h6 hY0.le
  have h9 : μ * Y ^ 2 * |ν⁻¹ * (1 + s) - ν * s| * Y * |m10| ≤ 8 * A * B :=
    mul_le_mul (h8.trans h7) q10 (abs_nonneg _) (by
      have := (by positivity : 0 ≤ μ * Y ^ 2 * |ν⁻¹ * (1 + s) - ν * s| * Y)
      linarith)
  have e4 : μ * Y ^ 2 * |ν⁻¹ * (1 + s) - ν * s| * |m10| * Y =
      μ * Y ^ 2 * |ν⁻¹ * (1 + s) - ν * s| * Y * |m10| := by ring
  linarith

set_option maxHeartbeats 800000 in
lemma est (m00 m01 m10 m11 : ℝ) (h00 : m00 ≠ 0) : ∃ c Y₀ : ℝ, 0 < c ∧ 1 ≤ Y₀ ∧
    ∀ Y r ν s ε : ℝ, Y₀ ≤ Y → 1 < r → 1 < ν → ν ≤ r ^ 2 → |ε| = 1 →
      r ^ 3 + (r ^ 3)⁻¹ = |Y ^ 3 * m00 + (Y ^ 3)⁻¹ * m11| →
      s * (r ^ 3 - (r ^ 3)⁻¹) = (r ^ 3)⁻¹ - ε * ((Y ^ 3)⁻¹ * m11) →
      ∃ μ, μ = (ν - ν⁻¹) / (r ^ 3 - (r ^ 3)⁻¹) ∧ 0 < μ ∧ 0 < ν * (1 + s) - ν⁻¹ * s ∧
        |(μ * (Y ^ 3 * m01)) * (μ * ((Y ^ 3)⁻¹ * m10))| ≤ c / Y ∧
        |(ν * (1 + s) - ν⁻¹ * s) * (μ * (Y ^ 3 * m01)) * (Y ^ 5)⁻¹| ≤ c / Y ∧
        |(μ * ((Y ^ 3)⁻¹ * m10)) * (ν⁻¹ * (1 + s) - ν * s) * Y ^ 5| ≤ c / Y := by
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + |m00| + |m01| + |m10| + |m11| := ⟨_, rfl⟩
  have p00 := abs_nonneg m00
  have p01 := abs_nonneg m01
  have p10 := abs_nonneg m10
  have p11 := abs_nonneg m11
  have hB1 : 1 ≤ B := by linarith
  have a00 : 0 < |m00| := abs_pos.mpr h00
  obtain ⟨k, hk⟩ : ∃ k, k = min 1 (|m00| / 2) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ 1 := by rw [hk]; exact min_le_left _ _
  have hk2 : k ≤ |m00| / 2 := by rw [hk]; exact min_le_right _ _
  obtain ⟨A, hA⟩ : ∃ A, A = (k ^ 3)⁻¹ + B := ⟨_, rfl⟩
  have hk3 : 0 < (k ^ 3)⁻¹ := by positivity
  have hA1 : 1 ≤ A := by linarith
  have hBA : B ≤ A := by linarith
  refine ⟨4 * B ^ 2 / k + 4 * B ^ 2 + 8 * B * A + 0, 4 * A / k + 1, by positivity,
    by have : 0 ≤ 4 * A / k := by positivity
       linarith, ?_⟩
  intro Y r ν s ε hY hr hν hνr hε htr hs
  have hY1 : 1 ≤ Y := by
    have : 0 ≤ 4 * A / k := by positivity
    linarith
  have hY0 : 0 < Y := by linarith
  have hr0 : 0 < r := by linarith
  have hν0 : 0 < ν := by linarith
  have hkY : 4 * A ≤ k * Y := by
    have : 4 * A / k ≤ Y := by linarith
    rw [div_le_iff₀ hk0] at this; linarith
  have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
  have hY3i : (Y ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hY3
  have hY3i0 : 0 < (Y ^ 3)⁻¹ := by positivity
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr.le
  have hr3i : (r ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr3
  have hr3i0 : 0 < (r ^ 3)⁻¹ := by positivity
  have hsm : |(Y ^ 3)⁻¹ * m11| ≤ |m11| := by
    rw [abs_mul, abs_of_pos hY3i0]; nlinarith
  have hbig : |Y ^ 3 * m00| = Y ^ 3 * |m00| := by rw [abs_mul, abs_of_pos (by positivity)]
  -- `r` is comparable to `Y`
  have hrY : r ≤ B * Y := by
    have h1 := abs_add_le (Y ^ 3 * m00) ((Y ^ 3)⁻¹ * m11)
    have h2 : r ^ 3 ≤ (B * Y) ^ 3 := by
      have h3 : r ^ 3 ≤ B * Y ^ 3 := by rw [hB]; nlinarith
      have h4 : B ≤ B ^ 3 := le_self_pow₀ hB1 (by norm_num)
      calc r ^ 3 ≤ B * Y ^ 3 := h3
        _ ≤ B ^ 3 * Y ^ 3 := by gcongr
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2
  have hYr : k * Y ≤ r := by
    have h1 := abs_sub_abs_le_abs_sub (Y ^ 3 * m00) (-((Y ^ 3)⁻¹ * m11))
    rw [abs_neg, sub_neg_eq_add, ← htr, hbig] at h1
    have h2 : |m11| + 1 ≤ k * Y ^ 3 := by
      have : Y ≤ Y ^ 3 := le_self_pow₀ hY1 (by norm_num)
      nlinarith
    have h3 : (k * Y) ^ 3 ≤ r ^ 3 := by
      have h4 : k ^ 3 ≤ k := by
        have := pow_le_of_le_one hk0.le hk1 (n := 3) (by norm_num)
        exact this
      have h5 : 2 * k * Y ^ 3 ≤ |m00| * Y ^ 3 := by gcongr; linarith
      calc (k * Y) ^ 3 = k ^ 3 * Y ^ 3 := by ring
        _ ≤ k * Y ^ 3 := by gcongr
        _ ≤ r ^ 3 := by linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hr0.le h3
  have hr4 : 4 * A ≤ r := hkY.trans hYr
  have hr34 : 4 * A ≤ r ^ 3 := hr4.trans (le_self_pow₀ hr.le (by norm_num))
  have hden : r ^ 3 / 2 ≤ r ^ 3 - (r ^ 3)⁻¹ := by linarith
  have hden0 : 0 < r ^ 3 - (r ^ 3)⁻¹ := by linarith
  have hνi : ν⁻¹ < 1 := inv_lt_one_of_one_lt₀ hν
  have hνi0 : 0 < ν⁻¹ := by positivity
  have hνν : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν0.ne'
  -- bounds for `μ`
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (ν - ν⁻¹) / (r ^ 3 - (r ^ 3)⁻¹) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; apply div_pos <;> linarith
  have hμb : μ * r ^ 3 ≤ 2 * ν := by
    have h1 : μ * (r ^ 3 - (r ^ 3)⁻¹) = ν - ν⁻¹ := by
      rw [hμ]; exact div_mul_cancel₀ _ hden0.ne'
    have h2 := mul_le_mul_of_nonneg_left hden hμ0.le
    linarith
  have hμr : μ * r ≤ 2 := by
    have h1 : μ * r * r ^ 2 ≤ 2 * r ^ 2 := by
      calc μ * r * r ^ 2 = μ * r ^ 3 := by ring
        _ ≤ 2 * ν := hμb
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  -- bound for `s`
  have hsb : |s| * r ^ 3 * Y ^ 3 ≤ 2 * A := by
    have h1 : |s| * (r ^ 3 - (r ^ 3)⁻¹) ≤ (r ^ 3)⁻¹ + (Y ^ 3)⁻¹ * |m11| := by
      rw [← abs_of_pos hden0, ← abs_mul, hs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos hr3i0, abs_mul, hε, one_mul, abs_mul, abs_of_pos hY3i0]
    have h2 := mul_le_mul_of_nonneg_left hden (abs_nonneg s)
    have h3 : (r ^ 3)⁻¹ * Y ^ 3 ≤ (k ^ 3)⁻¹ := by
      rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc Y ^ 3 * k ^ 3 = (k * Y) ^ 3 := by ring
        _ ≤ r ^ 3 := by gcongr
    have h4 : (Y ^ 3)⁻¹ * |m11| * Y ^ 3 = |m11| := by field_simp
    have h5 : |s| * (r ^ 3 / 2) * Y ^ 3 ≤ ((r ^ 3)⁻¹ + (Y ^ 3)⁻¹ * |m11|) * Y ^ 3 := by
      gcongr; linarith
    rw [add_mul, h4] at h5
    linarith
  have hs2 : |s| ≤ 1 / 2 := by
    have h1 : |s| * r ^ 3 ≤ |s| * r ^ 3 * Y ^ 3 := le_mul_of_one_le_right (by positivity) hY3
    have h2 : |s| * (4 * A) ≤ |s| * r ^ 3 := by gcongr
    have h3 : |s| * (4 * A) ≤ 1 / 2 * (4 * A) := by linarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  obtain ⟨hs3, hs4⟩ := abs_le.mp hs2
  have u1 : ν * (1 / 2) ≤ ν * (1 + s) := mul_le_mul_of_nonneg_left (by linarith) hν0.le
  have u2 : ν * (1 + s) ≤ ν * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) hν0.le
  have u3 : |ν⁻¹ * s| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hνi0]
    calc ν⁻¹ * |s| ≤ 1 * (1 / 2) := mul_le_mul hνi.le hs2 (abs_nonneg s) zero_le_one
      _ = 1 / 2 := one_mul _
  obtain ⟨u4, u5⟩ := abs_le.mp u3
  have hB0 : 0 ≤ B := by linarith
  have q01 : |m01| ≤ B := by linarith
  have q10 : |m10| ≤ B := by linarith
  have hμ2 : μ ≤ 2 := (le_mul_of_one_le_right hμ0.le hr.le).trans hμr
  refine ⟨μ, hμ, hμ0, by linarith, ?_, ?_, ?_⟩
  · have := est_a (c := 4 * B ^ 2 + 8 * B * A + 0) hk0 hY0 hμ0 hYr hμr hμ2 q01 q10 (by positivity)
    simpa only [add_assoc] using this
  · exact est_b hY0 hμ0 hB0 hrY hμr hνr (abs_le.mpr ⟨by linarith, by linarith⟩) q01
      (by positivity) hr0
  · exact est_c hk0 hY0 hr hμ0 hν0 hYr hμb hμr hνr hsb hs2 q10 (by linarith) (by positivity)

lemma big_trace (m00 m01 m10 m11 : ℝ) (h00 : m00 ≠ 0) : ∃ C Y₁ : ℝ, 0 < C ∧ 1 ≤ Y₁ ∧
    ∀ Y : ℝ, Y₁ ≤ Y → 9 < (Y ^ 3 * m00 + (Y ^ 3)⁻¹ * m11) ^ 2 ∧
      (Y ^ 3 * m00) ^ 2 + (Y ^ 3 * m01) ^ 2 + ((Y ^ 3)⁻¹ * m10) ^ 2 + ((Y ^ 3)⁻¹ * m11) ^ 2 ≤
        C * ((Y ^ 3 * m00 + (Y ^ 3)⁻¹ * m11) ^ 2 + 1) := by
  have a00 : 0 < |m00| := abs_pos.mpr h00
  have p11 := abs_nonneg m11
  refine ⟨4 + 4 * (m01 ^ 2 / m00 ^ 2) + m10 ^ 2 + m11 ^ 2, 1 + 2 * (|m11| + 4) / |m00|,
    by positivity, le_add_of_nonneg_right (by positivity), fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := le_trans (le_add_of_nonneg_right (by positivity)) hY
  have hT1 : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
  have hYT : Y ≤ Y ^ 3 := le_self_pow₀ hY1 (by norm_num)
  generalize Y ^ 3 = T at *
  have hT0 : 0 < T := by linarith
  have hTi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  have hTi0 : 0 < T⁻¹ := by positivity
  have h1 : 2 * (|m11| + 4) ≤ T * |m00| := by
    have : 2 * (|m11| + 4) / |m00| ≤ T := by linarith
    rwa [div_le_iff₀ a00] at this
  obtain ⟨t, ht⟩ : ∃ t, t = T * m00 + T⁻¹ * m11 := ⟨_, rfl⟩
  rw [← ht]
  have h2 : T * |m00| - |m11| ≤ |t| := by
    have h3 := abs_sub_abs_le_abs_sub (T * m00) (-(T⁻¹ * m11))
    rw [abs_neg, sub_neg_eq_add, ← ht, abs_mul, abs_mul, abs_of_pos hT0, abs_of_pos hTi0] at h3
    have := mul_le_mul_of_nonneg_right hTi p11
    linarith
  have h4 : T * |m00| ≤ 2 * |t| := by linarith
  have h5 : (T * m00) ^ 2 ≤ 4 * t ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow, sq_abs, mul_pow, sq_abs] at this
    rw [mul_pow]; linarith
  have hsmall : ∀ m : ℝ, (T⁻¹ * m) ^ 2 ≤ m ^ 2 := fun m => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg m) (pow_le_one₀ hTi0.le hTi)
  have h6 : (T * m01) ^ 2 ≤ 4 * (m01 ^ 2 / m00 ^ 2) * t ^ 2 := by
    have e : (T * m01) ^ 2 = (T * m00) ^ 2 * (m01 ^ 2 / m00 ^ 2) := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ m01 ^ 2 / m00 ^ 2)
    linarith
  constructor
  · have h7 : 8 ≤ |t| := by linarith
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) h7 2
    rw [sq_abs] at this
    linarith
  · have h8 := hsmall m10
    have h9 := hsmall m11
    have q1 : 0 ≤ m01 ^ 2 / m00 ^ 2 := by positivity
    have q2 : 0 ≤ (m10 ^ 2 + m11 ^ 2) * t ^ 2 := by positivity
    linarith

/-- Smallness of a commutator, in the form needed below. -/
lemma small_entries (x x' ε : ℝ) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t₁ t₂ t₃ : ℝ,
    |t₁| < ρ → |t₂| < ρ → |t₃| < ρ →
      (1 + t₁ * (1 - x' ^ 2)) ^ 2 + (t₂ * (x ^ 2 - 1)) ^ 2 + (t₃ * (1 - x' ^ 2)) ^ 2 +
        (1 + t₁ * (1 - x ^ 2)) ^ 2 < 2 * Real.cosh ε := by
  have hcont : Continuous (fun t : ℝ × ℝ × ℝ =>
      (1 + t.1 * (1 - x' ^ 2)) ^ 2 + (t.2.1 * (x ^ 2 - 1)) ^ 2 + (t.2.2 * (1 - x' ^ 2)) ^ 2 +
        (1 + t.1 * (1 - x ^ 2)) ^ 2) := by fun_prop
  have hopen := isOpen_lt hcont (continuous_const (y := 2 * Real.cosh ε))
  have hc : 1 < Real.cosh ε := Real.one_lt_cosh.mpr hε.ne'
  have h0 : (1 + (0 : ℝ) * (1 - x' ^ 2)) ^ 2 + ((0 : ℝ) * (x ^ 2 - 1)) ^ 2 +
      ((0 : ℝ) * (1 - x' ^ 2)) ^ 2 + (1 + (0 : ℝ) * (1 - x ^ 2)) ^ 2 < 2 * Real.cosh ε := by
    simp only [zero_mul, add_zero]
    linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen (0, 0, 0) h0
  refine ⟨ρ, hρ, fun t₁ t₂ t₃ h1 h2 h3 => ?_⟩
  have hmem : ((t₁, t₂, t₃) : ℝ × ℝ × ℝ) ∈ Metric.ball ((0, 0, 0) : ℝ × ℝ × ℝ) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    exact max_lt h1 (max_lt h2 h3)
  exact hball hmem

/-- The matrix of `a ^ (6 * n) * b`. -/
lemma power_entries (n : ℕ) (L : ℝ) (M : SL(2, ℝ)) :
    (Dm ((6 * n : ℕ) * L) * M) 0 0 = Real.exp (n * L) ^ 3 * M 0 0 ∧
    (Dm ((6 * n : ℕ) * L) * M) 0 1 = Real.exp (n * L) ^ 3 * M 0 1 ∧
    (Dm ((6 * n : ℕ) * L) * M) 1 0 = (Real.exp (n * L) ^ 3)⁻¹ * M 1 0 ∧
    (Dm ((6 * n : ℕ) * L) * M) 1 1 = (Real.exp (n * L) ^ 3)⁻¹ * M 1 1 := by
  have h1 : Real.exp ((6 * n : ℕ) * L / 2) = Real.exp (n * L) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (-((6 * n : ℕ) * L / 2)) = (Real.exp (n * L) ^ 3)⁻¹ := by
    rw [Real.exp_neg, h1]
  simp only [mul_entry, Dm00, Dm01, Dm10, Dm11, h1, h2, zero_mul, add_zero, zero_add, and_self]

/-- The powers `w ^ k` with `k ≥ 3` do not occur among the elements `a ^ (6 * n) * b` with `n`
large. -/
lemma not_power (P : SL(2, ℝ)) (a b : S.G) (L : ℝ) (hL : 0 < L) (M : SL(2, ℝ))
    (ha : Rep P a (Dm L)) (hb : Rep P b M) (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (w : S.G) (k : ℕ), w ^ k = a ^ (6 * n) * b → k ≤ 2 := by
  obtain ⟨c, Y₀, hc, hY₀, hest⟩ := est (M 0 0) (M 0 1) (M 1 0) (M 1 1) h00
  obtain ⟨C, Y₁, hC, hY₁, hbig⟩ := big_trace (M 0 0) (M 0 1) (M 1 0) (M 1 1) h00
  obtain ⟨ε₀, hε₀, hgap⟩ := gap (S := S) (P • iy 0)
  obtain ⟨ρ, hρ, hsmall⟩ := small_entries (Real.exp (L / 2)) (Real.exp (-(L / 2))) ε₀ hε₀
  have hlim : Tendsto (fun n : ℕ => Real.exp (n * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hL)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_ge_atTop (Y₀ + Y₁ + c / ρ + 1))
  refine ⟨n₀, fun n hn w k hwk => ?_⟩
  by_contra hk
  rw [not_le] at hk
  have hYall := hn₀ n hn
  obtain ⟨g00, g01, g10, g11⟩ := power_entries n L M
  have hG : Rep P (a ^ (6 * n) * b) (Dm ((6 * n : ℕ) * L) * M) := (ha.pow (6 * n)).mul hb
  generalize Dm ((6 * n : ℕ) * L) * M = G at *
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = Real.exp (n * L) := ⟨_, rfl⟩
  rw [← hYdef] at g00 g01 g10 g11 hYall
  have hcρ : 0 < c / ρ := by positivity
  have hY0 : 0 < Y := by linarith
  have hcY : c / Y < ρ := by
    rw [div_lt_iff₀ hY0]
    have : c / ρ < Y := by linarith
    rwa [div_lt_iff₀ hρ, mul_comm] at this
  have htr9 : 9 < (G 0 0 + G 1 1) ^ 2 := by rw [g00, g11]; exact (hbig Y (by linarith)).1
  obtain ⟨l, hl, ⟨H, hH⟩, ht⟩ := HasAxis.of_trace G htr9
  let c₁ : ClosedGeodesic S :=
    { lift := fun t => P • H • iy t
      unitSpeed := (smul_isometry P).comp ((smul_isometry H).comp iy_isometry)
      length := l
      length_pos := hl
      deck := a ^ (6 * n) * b
      deck_smul := fun t => by rw [hG, hH, Dm_iy] }
  obtain ⟨-, hs⟩ := root_shift c₁ w k hwk
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = l / k := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ3 : τ ≤ l / 3 := by rw [hτ]; gcongr
  have hw2 : Rep (P * H) (w ^ 2) (Dm (2 * τ)) := sq_rep (P * H) w τ fun t => by
    have h1 : w • P • H • iy t = P • H • iy (t + l / k) := hs t
    rw [mul_smul, mul_smul, h1, hτ]
  have hV := hw2.change
  obtain ⟨ε, hε, hGe⟩ := same_action G (H * Dm l * H⁻¹) fun z => by
    rw [mul_smul, mul_smul, ← hH, smul_inv_smul]
  have hεabs : |ε| = 1 := by
    have h1 : |ε| ^ 2 = 1 := by rw [sq_abs, hε]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg ε) two_ne_zero).mp h1
  -- abbreviations for the exponentials
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (l / 6) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Real.exp τ := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hr, Real.one_lt_exp_iff]; positivity
  have hν1 : 1 < ν := by rw [hν, Real.one_lt_exp_iff]; exact hτ0
  have hνr : ν ≤ r ^ 2 := by
    rw [hν, hr, ← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith
  have hR : Real.exp (l / 2) = r ^ 3 := by
    rw [hr, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hR' : Real.exp (-(l / 2)) = (r ^ 3)⁻¹ := by rw [Real.exp_neg, hR]
  have hN : Real.exp (2 * τ / 2) = ν := by rw [hν]; congr 1; ring
  have hN' : Real.exp (-(2 * τ / 2)) = ν⁻¹ := by rw [Real.exp_neg, hN]
  have htr : r ^ 3 + (r ^ 3)⁻¹ = |Y ^ 3 * M 0 0 + (Y ^ 3)⁻¹ * M 1 1| := by
    have h1 : 2 * Real.cosh (l / 2) = r ^ 3 + (r ^ 3)⁻¹ := by rw [Real.cosh_eq, hR, hR']; ring
    rw [h1, g00, g11, ← sq_abs (Y ^ 3 * M 0 0 + _)] at ht
    exact (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp ht
  have hd := det_eq H
  have e01 := hGe 0 1
  have e10 := hGe 1 0
  have e11 := hGe 1 1
  rw [g01] at e01
  rw [g10] at e10
  rw [g11] at e11
  simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
    Dm11, hR, hR'] at e01 e10 e11
  have hseq : H 0 1 * H 1 0 * (r ^ 3 - (r ^ 3)⁻¹) =
      (r ^ 3)⁻¹ - ε * ((Y ^ 3)⁻¹ * M 1 1) := by
    linear_combination ε * e11 +
      (-(H 1 0 * r ^ 3 * H 0 1) + H 1 1 * (r ^ 3)⁻¹ * H 0 0) * hε + (r ^ 3)⁻¹ * hd
  obtain ⟨μ, hμ, hμ0, hv0, b1, b2, b3⟩ := hest Y r ν (H 0 1 * H 1 0) ε (by linarith) hr1 hν1 hνr
    hεabs htr hseq
  have hden : r ^ 3 - (r ^ 3)⁻¹ ≠ 0 := by
    have h1 : 1 < r ^ 3 := one_lt_pow₀ hr1 (by norm_num)
    have h2 : (r ^ 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hμ' : μ * (r ^ 3 - (r ^ 3)⁻¹) = ν - ν⁻¹ := by rw [hμ]; exact div_mul_cancel₀ _ hden
  -- entries of the matrix of `w ^ 2`
  have v00 : (H * Dm (2 * τ) * H⁻¹) 0 0 =
      ν * (1 + H 0 1 * H 1 0) - ν⁻¹ * (H 0 1 * H 1 0) := by
    simp only [mul_entry, inv_entry00, inv_entry10, Dm00, Dm01, Dm10, Dm11, hN, hN']
    linear_combination ν * hd
  have v11 : (H * Dm (2 * τ) * H⁻¹) 1 1 =
      ν⁻¹ * (1 + H 0 1 * H 1 0) - ν * (H 0 1 * H 1 0) := by
    simp only [mul_entry, inv_entry01, inv_entry11, Dm00, Dm01, Dm10, Dm11, hN, hN']
    linear_combination ν⁻¹ * hd
  have v01 : (H * Dm (2 * τ) * H⁻¹) 0 1 = ε * (μ * (Y ^ 3 * M 0 1)) := by
    simp only [mul_entry, inv_entry01, inv_entry11, Dm00, Dm01, Dm10, Dm11, hN, hN']
    linear_combination (-(μ * ε)) * e01 +
      μ * (H 0 0 * H 0 1 * (r ^ 3 - (r ^ 3)⁻¹)) * hε + H 0 0 * H 0 1 * hμ'
  have v10 : (H * Dm (2 * τ) * H⁻¹) 1 0 = ε * (μ * ((Y ^ 3)⁻¹ * M 1 0)) := by
    simp only [mul_entry, inv_entry00, inv_entry10, Dm00, Dm01, Dm10, Dm11, hN, hN']
    linear_combination (-(μ * ε)) * e10 -
      μ * (H 1 0 * H 1 1 * (r ^ 3 - (r ^ 3)⁻¹)) * hε - H 1 0 * H 1 1 * hμ'
  have hVd := det_eq (H * Dm (2 * τ) * H⁻¹)
  generalize H * Dm (2 * τ) * H⁻¹ = V at *
  -- the commutator of `w ^ 2` and `a`, conjugated to the middle of the axis
  have hU := ((ha.pow (5 * n)).inv.mul (((hV.mul ha).mul hV.inv).mul ha.inv)).mul
    (ha.pow (5 * n))
  have hZ : Real.exp ((5 * n : ℕ) * L / 2) * Real.exp (-((5 * n : ℕ) * L / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hx : Real.exp (L / 2) * Real.exp (-(L / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hZ2 : Real.exp ((5 * n : ℕ) * L / 2) ^ 2 = Y ^ 5 := by
    rw [hYdef, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hZ2' : Real.exp (-((5 * n : ℕ) * L / 2)) ^ 2 = (Y ^ 5)⁻¹ := by
    rw [Real.exp_neg, inv_pow, hZ2]
  obtain ⟨U, hUdef⟩ : ∃ U, U = (Dm ((5 * n : ℕ) * L))⁻¹ * (V * Dm L * V⁻¹ * (Dm L)⁻¹) *
    Dm ((5 * n : ℕ) * L) := ⟨_, rfl⟩
  have hx1 : 1 < Real.exp (L / 2) := by rw [Real.one_lt_exp_iff]; positivity
  have u00 : U 0 0 = 1 + V 0 1 * V 1 0 * (1 - Real.exp (-(L / 2)) ^ 2) := by
    rw [hUdef]
    simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
      Dm11]
    generalize Real.exp ((5 * n : ℕ) * L / 2) = Z at *
    generalize Real.exp (-((5 * n : ℕ) * L / 2)) = Z' at *
    generalize Real.exp (L / 2) = x at *
    generalize Real.exp (-(L / 2)) = x' at *
    linear_combination (V 0 0 * V 1 1 * x * x' - V 0 1 * V 1 0 * x' ^ 2) * hZ +
      V 0 0 * V 1 1 * hx + hVd
  have u01 : U 0 1 = -(V 0 0 * V 0 1 * (Y ^ 5)⁻¹ * (Real.exp (L / 2) ^ 2 - 1)) := by
    rw [hUdef, ← hZ2']
    simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
      Dm11]
    generalize Real.exp (-((5 * n : ℕ) * L / 2)) = Z' at *
    generalize Real.exp (L / 2) = x at *
    generalize Real.exp (-(L / 2)) = x' at *
    linear_combination Z' ^ 2 * V 0 0 * V 0 1 * hx
  have u10 : U 1 0 = V 1 0 * V 1 1 * Y ^ 5 * (1 - Real.exp (-(L / 2)) ^ 2) := by
    rw [hUdef, ← hZ2]
    simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
      Dm11]
    generalize Real.exp ((5 * n : ℕ) * L / 2) = Z at *
    generalize Real.exp (L / 2) = x at *
    generalize Real.exp (-(L / 2)) = x' at *
    linear_combination Z ^ 2 * V 1 0 * V 1 1 * hx
  have u11 : U 1 1 = 1 + V 0 1 * V 1 0 * (1 - Real.exp (L / 2) ^ 2) := by
    rw [hUdef]
    simp only [mul_entry, inv_entry00, inv_entry01, inv_entry10, inv_entry11, Dm00, Dm01, Dm10,
      Dm11]
    generalize Real.exp ((5 * n : ℕ) * L / 2) = Z at *
    generalize Real.exp (-((5 * n : ℕ) * L / 2)) = Z' at *
    generalize Real.exp (L / 2) = x at *
    generalize Real.exp (-(L / 2)) = x' at *
    linear_combination (V 0 0 * V 1 1 * x * x' - V 0 1 * V 1 0 * x ^ 2) * hZ +
      V 0 0 * V 1 1 * hx + hVd
  rw [← hUdef] at hU
  have t1 : |V 0 1 * V 1 0| < ρ := by
    have e : V 0 1 * V 1 0 = (μ * (Y ^ 3 * M 0 1)) * (μ * ((Y ^ 3)⁻¹ * M 1 0)) := by
      rw [v01, v10]
      linear_combination (μ * (Y ^ 3 * M 0 1)) * (μ * ((Y ^ 3)⁻¹ * M 1 0)) * hε
    rw [e]; exact b1.trans_lt hcY
  have t2 : |V 0 0 * V 0 1 * (Y ^ 5)⁻¹| < ρ := by
    have e : V 0 0 * V 0 1 * (Y ^ 5)⁻¹ = ε * ((ν * (1 + H 0 1 * H 1 0) -
        ν⁻¹ * (H 0 1 * H 1 0)) * (μ * (Y ^ 3 * M 0 1)) * (Y ^ 5)⁻¹) := by
      rw [v00, v01]; ring
    rw [e, abs_mul, hεabs, one_mul]; exact b2.trans_lt hcY
  have t3 : |V 1 0 * V 1 1 * Y ^ 5| < ρ := by
    have e : V 1 0 * V 1 1 * Y ^ 5 = ε * ((μ * ((Y ^ 3)⁻¹ * M 1 0)) *
        (ν⁻¹ * (1 + H 0 1 * H 1 0) - ν * (H 0 1 * H 1 0)) * Y ^ 5) := by
      rw [v10, v11]; ring
    rw [e, abs_mul, hεabs, one_mul]; exact b3.trans_lt hcY
  have hlt := hsmall _ _ _ t1 t2 t3
  have hcosh := hU.cosh
  rw [u00, u01, u10, u11, neg_sq] at hcosh
  rw [← hcosh] at hlt
  have hdist : dist (((a ^ (5 * n))⁻¹ * (w ^ 2 * a * (w ^ 2)⁻¹ * a⁻¹) * a ^ (5 * n)) • P • iy 0)
      (P • iy 0) < ε₀ := by
    have h1 : Real.cosh (dist (((a ^ (5 * n))⁻¹ * (w ^ 2 * a * (w ^ 2)⁻¹ * a⁻¹) *
        a ^ (5 * n)) • P • iy 0) (P • iy 0)) < Real.cosh ε₀ := by linarith
    rwa [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε₀] at h1
  have hone := hgap _ hdist
  rw [hone] at hU
  obtain ⟨ε', -, hε'⟩ := same_action U 1 fun z => by
    have h1 := hU z
    rw [one_smul] at h1
    rw [one_smul]
    exact (smul_left_cancel P h1).symm
  have h0 : U 0 1 = 0 := by rw [hε']; simp
  rw [u01, neg_eq_zero] at h0
  have hx2 : Real.exp (L / 2) ^ 2 - 1 ≠ 0 := by
    have : 1 < Real.exp (L / 2) ^ 2 := one_lt_pow₀ hx1 two_ne_zero
    linarith
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hx2 h0
  · rw [v00]; exact hv0.ne'
  · rw [v01]; exact mul_ne_zero hε0 (mul_ne_zero hμ0.ne' (mul_ne_zero (by positivity) h01))
  · positivity

/-- Primitive closed geodesics running along `c₀` many times, up to a bounded error. -/
lemma primitive_family (α c₀ : ClosedGeodesic S) (b : S.G) (M : SL(2, ℝ)) (hb : Rep (fr c₀) b M)
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) : ∃ (K : ℝ) (n₀ : ℕ), ∀ n ≥ n₀,
      ∃ (c : ClosedGeodesic S) (k : ℕ), k ≤ 2 ∧ c.Primitive ∧
        |k * c.length - 12 * n * c₀.length| ≤ K ∧
        |k * intersectionNumber α c - 12 * n * intersectionNumber α c₀| ≤ K := by
  have hl := c₀.length_pos
  have ha : Rep (fr c₀) (c₀.deck ^ 2) (Dm (2 * c₀.length)) := deck_sq c₀
  have hL : 0 < 2 * c₀.length := by positivity
  obtain ⟨n₁, hn₁⟩ := not_power (fr c₀) _ b _ hL M ha hb h00 h01
  obtain ⟨C, Y₁, hC, hY₁, hbig⟩ := big_trace (M 0 0) (M 0 1) (M 1 0) (M 1 1) h00
  have hlim : Tendsto (fun n : ℕ => Real.exp (n * (2 * c₀.length))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hL)
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop Y₁)
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (1 + 2 * C) + dist (b • c₀.lift 0) (c₀.lift 0) := ⟨_, rfl⟩
  have hD0 : 2 * (1 + 2 * C) ≤ D := by rw [hD]; exact le_add_of_nonneg_right dist_nonneg
  obtain ⟨Cx, hCx⟩ := X_compare_fixed α D
  refine ⟨max (2 * D) Cx, n₁ + n₂ + 1, fun n hn => ?_⟩
  obtain ⟨g00, g01, g10, g11⟩ := power_entries n (2 * c₀.length) M
  have hG : Rep (fr c₀) ((c₀.deck ^ 2) ^ (6 * n) * b) (Dm ((6 * n : ℕ) * (2 * c₀.length)) * M) :=
    (ha.pow (6 * n)).mul hb
  generalize Dm ((6 * n : ℕ) * (2 * c₀.length)) * M = G at *
  obtain ⟨htr, hnrm⟩ := hbig _ (hn₂ n (by omega))
  rw [← g00, ← g01, ← g10, ← g11] at hnrm
  rw [← g00, ← g11] at htr
  obtain ⟨l, hl', ⟨H, hH⟩, ht⟩ := HasAxis.of_trace G htr
  obtain ⟨τ, hτ⟩ := axis_near G H l C hC hH ht htr hnrm
  let c₁ : ClosedGeodesic S :=
    { lift := fun t => fr c₀ • H • iy (t + τ)
      unitSpeed := (smul_isometry (fr c₀)).comp ((smul_isometry H).comp
        (iy_isometry.comp (Isometry.of_dist_eq fun a b => by simp)))
      length := l
      length_pos := hl'
      deck := (c₀.deck ^ 2) ^ (6 * n) * b
      deck_smul := fun t => by
        rw [hG, hH, Dm_iy]; congr 3; ring }
  -- endpoints of `c₁` and of the `12 n`-fold iterate of `c₀` are close
  have d0 : dist (c₁.lift 0) (c₀.lift 0) ≤ 2 * (1 + 2 * C) := by
    change dist (fr c₀ • H • iy (0 + τ)) _ ≤ _
    rw [fr_spec c₀, dist_smul, zero_add]; exact hτ
  have hend : c₀.lift ((12 * n : ℕ) * c₀.length) = (c₀.deck ^ 2) ^ (6 * n) • c₀.lift 0 := by
    rw [← pow_mul, deck_pow_smul, zero_add]
    congr 3; ring
  have d1 : dist (c₁.lift c₁.length) (c₀.lift ((12 * n : ℕ) * c₀.length)) ≤ D := by
    have h1 : c₁.lift c₁.length = ((c₀.deck ^ 2) ^ (6 * n) * b) • c₁.lift 0 := by
      have := c₁.deck_smul 0
      rw [zero_add] at this
      exact this.symm
    rw [h1, hend, mul_smul, dist_smul]
    have h2 := dist_triangle (b • c₁.lift 0) (b • c₀.lift 0) (c₀.lift 0)
    rw [dist_smul] at h2
    rw [hD]; linarith
  have d0' := d0.trans hD0
  obtain ⟨c, k, hk, hprim, hdeck, hlen, hlift⟩ := exists_root c₁
  refine ⟨c, k, hn₁ n (by omega) c.deck k hdeck, hprim, ?_, ?_⟩
  · refine le_max_of_le_left ?_
    rw [← hlen]
    have h1 : dist (c₁.lift c₁.length) (c₁.lift 0) = c₁.length := by
      rw [c₁.unitSpeed.dist_eq, Real.dist_eq, sub_zero, abs_of_pos c₁.length_pos]
    have h2 : dist (c₀.lift ((12 * n : ℕ) * c₀.length)) (c₀.lift 0) =
        (12 * n : ℕ) * c₀.length := by
      rw [c₀.unitSpeed.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have h3 := dist_triangle4 (c₁.lift c₁.length) (c₀.lift ((12 * n : ℕ) * c₀.length))
      (c₀.lift 0) (c₁.lift 0)
    have h4 := dist_triangle4 (c₀.lift ((12 * n : ℕ) * c₀.length)) (c₁.lift c₁.length)
      (c₁.lift 0) (c₀.lift 0)
    rw [dist_comm (c₀.lift 0) (c₁.lift 0)] at h3
    rw [dist_comm (c₀.lift ((12 * n : ℕ) * c₀.length)) (c₁.lift c₁.length)] at h4
    have h5 : ((12 * n : ℕ) : ℝ) * c₀.length = 12 * n * c₀.length := by push_cast; ring
    rw [abs_le]; constructor <;> linarith
  · refine le_max_of_le_right ?_
    have hn0 : 0 < 12 * n := by omega
    have h1 : (k : ℝ) * intersectionNumber α c = ((X α c₁.lift 0 c₁.length).ncard : ℝ) := by
      have h2 : (X α c₁.lift 0 c₁.length).ncard = (crossings α (mult c k hk)).ncard := by
        rw [hlen, ← hlift]; rfl
      rw [h2, crossings_mult]; push_cast; rfl
    have h2 : (12 * n : ℝ) * intersectionNumber α c₀ =
        ((X α c₀.lift 0 ((12 * n : ℕ) * c₀.length)).ncard : ℝ) := by
      have h3 : (X α c₀.lift 0 ((12 * n : ℕ) * c₀.length)).ncard =
          (crossings α (mult c₀ (12 * n) hn0)).ncard := rfl
      rw [h3, crossings_mult]; push_cast; rfl
    have hpos : (0 : ℝ) ≤ (12 * n : ℕ) * c₀.length := by positivity
    have h3 := hCx c₁.lift c₀.lift c₁.unitSpeed c₀.unitSpeed 0 c₁.length 0 _ c₁.length_pos.le hpos
      d0' d1
    have h4 := hCx c₀.lift c₁.lift c₀.unitSpeed c₁.unitSpeed 0 _ 0 c₁.length hpos c₁.length_pos.le
      (by rwa [dist_comm]) (by rwa [dist_comm])
    rw [h1, h2]
    have h3' : ((X α c₁.lift 0 c₁.length).ncard : ℝ) ≤
        (X α c₀.lift 0 ((12 * n : ℕ) * c₀.length)).ncard + Cx := by exact_mod_cast h3
    have h4' : ((X α c₀.lift 0 ((12 * n : ℕ) * c₀.length)).ncard : ℝ) ≤
        (X α c₁.lift 0 c₁.length).ncard + Cx := by exact_mod_cast h4
    rw [abs_le]; constructor <;> linarith

/-- A bounded error on primitive geodesics forces an exact identity. -/
lemma exact_of_primitive (α c₀ : ClosedGeodesic S) (κ : ℝ)
    (h : ∀ c : ClosedGeodesic S, c.Primitive →
      |κ * c.length - intersectionNumber α c / α.length| < 1)
    (b : S.G) (M : SL(2, ℝ)) (hb : Rep (fr c₀) b M) (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) :
    κ * c₀.length - intersectionNumber α c₀ / α.length = 0 := by
  obtain ⟨K, n₀, hK⟩ := primitive_family α c₀ b M hb h00 h01
  have hα := α.length_pos
  by_contra hne
  have hpos := abs_pos.mpr hne
  obtain ⟨e, he⟩ : ∃ e, e = κ * c₀.length - intersectionNumber α c₀ / α.length := ⟨_, rfl⟩
  rw [← he] at hpos
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((2 + |κ| * K + K / α.length) / |e|)
  rw [div_lt_iff₀ hpos] at hn₁
  obtain ⟨c, k, hk, hprim, h1, h2⟩ := hK (n₀ + n₁) (by omega)
  have h3 := h c hprim
  have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have h4 : |(k : ℝ) * (κ * c.length - intersectionNumber α c / α.length)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hk0]
    have := mul_le_mul hkR h3.le (abs_nonneg _) zero_le_two
    linarith
  have h5 : |κ * (k * c.length - 12 * ((n₀ + n₁ : ℕ) : ℝ) * c₀.length)| ≤ |κ| * K := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)
  have h6 : |(k * intersectionNumber α c -
      12 * ((n₀ + n₁ : ℕ) : ℝ) * intersectionNumber α c₀) / α.length| ≤ K / α.length := by
    rw [abs_div, abs_of_pos hα]; gcongr
  have h7 : 12 * ((n₀ + n₁ : ℕ) : ℝ) * e =
      k * (κ * c.length - intersectionNumber α c / α.length) -
        κ * (k * c.length - 12 * ((n₀ + n₁ : ℕ) : ℝ) * c₀.length) +
        (k * intersectionNumber α c -
          12 * ((n₀ + n₁ : ℕ) : ℝ) * intersectionNumber α c₀) / α.length := by
    rw [he]; ring
  have h8 : |12 * ((n₀ + n₁ : ℕ) : ℝ) * e| ≤ 2 + |κ| * K + K / α.length := by
    rw [h7]
    refine (abs_add_le _ _).trans ?_
    have := abs_sub (k * (κ * c.length - intersectionNumber α c / α.length))
      (κ * (k * c.length - 12 * ((n₀ + n₁ : ℕ) : ℝ) * c₀.length))
    linarith
  rw [abs_mul, abs_of_nonneg (by positivity)] at h8
  have h9 : (n₁ : ℝ) * |e| ≤ 12 * ((n₀ + n₁ : ℕ) : ℝ) * |e| := by
    apply mul_le_mul_of_nonneg_right _ hpos.le
    push_cast
    have : (0 : ℝ) ≤ n₀ := by positivity
    have : (0 : ℝ) ≤ n₁ := by positivity
    linarith
  linarith

/-- A closed geodesic crossing `c` provides a deck transformation in general position to `c`. -/
lemma crossing_transverse (β c : ClosedGeodesic S) (h : (crossings β c).Nonempty) :
    ∃ (b : S.G) (M : SL(2, ℝ)), Rep (fr c) b M ∧ M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 := by
  obtain ⟨⟨s, t⟩, -, -, g, hg, hrange⟩ := h
  simp only at hg
  have hl := β.length_pos
  obtain ⟨K, hK⟩ := line_normal (fun τ => (fr c)⁻¹ • g⁻¹ • β.lift τ)
    ((smul_isometry (fr c)⁻¹).comp ((isometry_smul ℍ g⁻¹).comp β.unitSpeed))
  have hK' : ∀ τ, g⁻¹ • β.lift τ = fr c • K • iy τ := fun τ => by rw [← hK, smul_inv_smul]
  have hKt : K • iy s = iy t := by
    have h1 := hK' s
    rw [hg, inv_smul_smul, fr_spec] at h1
    exact (smul_left_cancel _ h1).symm
  have hnr : ¬ ∃ e : ℝ ≃ ℝ, ∀ τ, K • iy τ = iy (e τ) := by
    rintro ⟨e, he⟩
    apply hrange
    have h2 : ∀ τ, β.lift τ = g • c.lift (e τ) := fun τ => by
      rw [fr_spec c, ← he, ← hK', smul_inv_smul]
    ext z
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨_, ⟨e τ, rfl⟩, (h2 τ).symm⟩
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      refine ⟨e.symm τ, ?_⟩
      rw [h2, Equiv.apply_symm_apply]
  obtain ⟨hKC, hKD⟩ := offdiag K t s hKt hnr
  obtain ⟨e1, e2⟩ := (smul_eq_iff _ _ _).mp hKt
  simp only [iy_re, iy_im] at e1 e2
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  have hu : 0 < K 0 0 * K 1 1 := by
    have h1 : K 0 0 * K 1 1 * Real.exp s = Real.exp t * K 1 1 ^ 2 := by
      linear_combination K 1 1 * e2
    have h2 : 0 < K 0 0 * K 1 1 * Real.exp s := by rw [h1]; positivity
    exact pos_of_mul_pos_left h2 hs.le
  have hv : 0 < -(K 0 1 * K 1 0) := by
    have h1 : -(K 0 1 * K 1 0) = Real.exp t * Real.exp s * K 1 0 ^ 2 := by
      linear_combination -(K 1 0) * e1
    rw [h1]; positivity
  have hKA : K 0 0 ≠ 0 := fun h0 => by rw [h0] at hu; simp at hu
  have hKB : K 0 1 ≠ 0 := fun h0 => by rw [h0] at hv; simp at hv
  have hrep : Rep (fr c * K) ((g⁻¹ * β.deck * g) ^ 2) (Dm (2 * β.length)) :=
    sq_rep (fr c * K) _ β.length fun τ => by
      rw [mul_smul, mul_smul, mul_smul (fr c) K, mul_smul (fr c) K, ← hK', ← hK', smul_inv_smul,
        β.deck_smul]
  refine ⟨_, _, hrep.change, ?_, ?_⟩
  · simp only [mul_entry, inv_entry00, inv_entry10, Dm00, Dm01, Dm10, Dm11]
    have h1 := mul_pos hu (Real.exp_pos (2 * β.length / 2))
    have h2 := mul_pos hv (Real.exp_pos (-(2 * β.length / 2)))
    apply ne_of_gt
    linarith
  · simp only [mul_entry, inv_entry01, inv_entry11, Dm00, Dm01, Dm10, Dm11]
    have h1 : Real.exp (-(2 * β.length / 2)) - Real.exp (2 * β.length / 2) ≠ 0 := by
      have : Real.exp (-(2 * β.length / 2)) < Real.exp (2 * β.length / 2) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    have h2 := mul_ne_zero (mul_ne_zero hKA hKB) h1
    intro h3
    apply h2
    linear_combination h3

/-- Uniform convergence to a positive multiple of length fails already on the set of primitive
closed geodesics, for every sequence of closed geodesics on every surface. -/
theorem no_uniform_primitive (γ : ℕ → ClosedGeodesic S) (κ : ℝ) (hκ : 0 < κ) :
    ¬ TendstoUniformlyOn (ratio γ) (fun c => κ * c.length) atTop {c | c.Primitive} := by
  intro hu
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu) 1 one_pos).exists
  have hn' : ∀ c : ClosedGeodesic S, c.Primitive →
      |κ * c.length - intersectionNumber (γ n) c / (γ n).length| < 1 := fun c hc => by
    have := hn c hc
    rwa [Real.dist_eq] at this
  have hα := (γ n).length_pos
  refine not_proportional (γ n) κ hκ fun c => ?_
  obtain ⟨c', k, hk, hprim, -, hlen, hlift⟩ := exists_root c
  -- some `γ m` crosses the primitive root of `c`
  have hcross : ∃ m, (crossings (γ m) c').Nonempty := by
    have hpos : 0 < κ * c'.length := mul_pos hκ c'.length_pos
    obtain ⟨m, hm⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu) _ hpos).exists
    refine ⟨m, ?_⟩
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    have h1 := hm c' hprim
    have h2 : ratio γ m c' = 0 := by
      unfold ratio intersectionNumber; rw [h0]; simp
    rw [h2, Real.dist_eq, sub_zero, abs_of_pos hpos] at h1
    exact lt_irrefl _ h1
  obtain ⟨m, hm⟩ := hcross
  obtain ⟨b, M, hb, h00, h01⟩ := crossing_transverse (γ m) c' hm
  have h1 := exact_of_primitive (γ n) c' κ hn' b M hb h00 h01
  have h2 : intersectionNumber (γ n) c' = κ * (γ n).length * c'.length := by
    field_simp at h1
    linarith
  have h3 : intersectionNumber (γ n) c = k * intersectionNumber (γ n) c' := by
    have h4 : crossings (γ n) c = crossings (γ n) (mult c' k hk) := by
      change X (γ n) c.lift 0 c.length = X (γ n) c'.lift 0 (k * c'.length)
      rw [hlen, hlift]
    unfold intersectionNumber
    rw [h4, crossings_mult]; push_cast; rfl
  rw [h3, h2, hlen]; ring

/-! ### A sanity example: iterates of one closed geodesic -/

lemma crossings_symm (α β : ClosedGeodesic S) : (crossings α β).ncard = (crossings β α).ncard := by
  have key : ∀ α β : ClosedGeodesic S, Set.MapsTo Prod.swap (crossings α β) (crossings β α) := by
    rintro α β ⟨s, t⟩ ⟨h1, h2, g, h3, h4⟩
    refine ⟨h2, h1, g⁻¹, ?_, fun h => h4 ?_⟩
    · simp only [Prod.fst_swap, Prod.snd_swap] at h3 ⊢
      rw [h3, inv_smul_smul]
    · rw [h, Set.image_image]
      simp only [smul_inv_smul, Set.image_id']
  have h : crossings β α = Prod.swap '' crossings α β := by
    ext p
    constructor
    · intro hp; exact ⟨p.swap, key β α hp, Prod.swap_swap p⟩
    · rintro ⟨q, hq, rfl⟩; exact key α β hq
  rw [h, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- The iterates of a fixed closed geodesic `α` are long, and their functions `i(γ n, ·) / l(γ n)`
converge uniformly on all closed geodesics, namely to `i(α, ·) / l(α)`.  So the failure proved above
is about the length function as the limit, and not about uniform convergence as such. -/
theorem iterates_uniform (α : ClosedGeodesic S) :
    Tendsto (fun n : ℕ => (mult α (n + 1) n.succ_pos).length) atTop atTop ∧
    TendstoUniformly (ratio fun n : ℕ => mult α (n + 1) n.succ_pos)
      (fun c => intersectionNumber α c / α.length) atTop := by
  have hl := α.length_pos
  constructor
  · change Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * α.length) atTop atTop
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const hl
  · have h : ∀ (n : ℕ) (c : ClosedGeodesic S), ratio (fun n : ℕ => mult α (n + 1) n.succ_pos) n c =
        intersectionNumber α c / α.length := by
      intro n c
      have h1 : intersectionNumber (mult α (n + 1) n.succ_pos) c =
          ((n + 1 : ℕ) : ℝ) * intersectionNumber α c := by
        unfold intersectionNumber
        rw [crossings_symm, crossings_mult, crossings_symm c α]; push_cast; ring
      have h2 : (mult α (n + 1) n.succ_pos).length = ((n + 1 : ℕ) : ℝ) * α.length := rfl
      have h3 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      unfold ratio
      rw [h1, h2, mul_div_mul_left _ _ h3]
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun n c => by rw [h, dist_self]; exact hε

/-! ### The approximation hypothesis: integrability and normalisation -/

/-- The deck group is countable. -/
lemma countable_deck : Countable S.G := by
  have h : (Set.univ : Set S.G) = ⋃ n : ℕ,
      {g : S.G | ∃ z : ℍ, dist z UpperHalfPlane.I ≤ n ∧ dist (g • z) UpperHalfPlane.I ≤ n} := by
    refine (Set.eq_univ_of_forall fun g => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge (dist (g • UpperHalfPlane.I) UpperHalfPlane.I)
    exact Set.mem_iUnion.2 ⟨n, UpperHalfPlane.I, by simp, hn⟩
  rw [← Set.countable_univ_iff, h]
  exact Set.countable_iUnion fun n => (finite_near _ _).countable

/-- Isometries of the upper half plane preserve sets of area zero. -/
lemma null_preimage (φ : ℍ → ℍ) (hφ : Isometry φ) (A : Set ℍ)
    (hA : (volume : Measure ℍ) A = 0) : (volume : Measure ℍ) (φ ⁻¹' A) = 0 := by
  obtain ⟨h, hh | hh⟩ := isometry_normal φ hφ
  · have h1 : φ = fun z => (h : GL (Fin 2) ℝ) • z := funext hh
    rw [h1]
    exact measure_preimage_smul_null hA (h : GL (Fin 2) ℝ)
  · have h1 : φ = fun z => ((h : GL (Fin 2) ℝ) * UpperHalfPlane.J) • z := by
      funext z
      have h2 : rfx z = UpperHalfPlane.J • z := by
        apply UpperHalfPlane.coe_injective
        rw [UpperHalfPlane.coe_J_smul]
        apply Complex.ext <;> simp
      rw [hh, h2, mul_smul]; rfl
    rw [h1]
    exact measure_preimage_smul_null hA ((h : GL (Fin 2) ℝ) * UpperHalfPlane.J)

/-- The hyperbolic plane does not have area zero. -/
lemma volume_univ_ne_zero : (volume : Measure ℍ) Set.univ ≠ 0 := by
  intro h0
  have hc : Continuous fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) := by
    have h1 : Continuous fun z : ℍ => NNReal.mk z.im z.im_pos.le := continuous_im.subtype_mk _
    exact (continuous_const.div₀ h1 fun x => NNReal.ne_iff.mp x.im_ne_zero).pow 2
  have hac : (volume.comap UpperHalfPlane.coe) ≪ (volume : Measure ℍ) := by
    rw [UpperHalfPlane.volume_def]
    refine withDensity_absolutelyContinuous' hc.measurable.coe_nnreal_ennreal.aemeasurable
      (Eventually.of_forall fun z => ?_)
    have h1 : NNReal.mk z.im z.im_pos.le ≠ 0 := NNReal.ne_iff.mp z.im_ne_zero
    exact ENNReal.coe_ne_zero.2 (pow_ne_zero _ (one_div_ne_zero h1))
  have h1 := hac h0
  rw [UpperHalfPlane.measurableEmbedding_coe.comap_apply, Set.image_univ] at h1
  exact (UpperHalfPlane.isOpenEmbedding_coe.isOpen_range.measure_pos volume
    (Set.range_nonempty _)).ne' h1

/-- The total area of the surface is positive.  (It is finite by definition.) -/
theorem area_pos (S : HyperbolicSurface) : 0 < (volume : Measure ℍ).real S.D := by
  have := countable_deck (S := S)
  refine ENNReal.toReal_pos (fun h0 => ?_) S.finite_area.ne
  have h1 : (volume : Measure ℍ) (⋃ g : S.G, (fun z : ℍ => g • z) ⁻¹' S.D) = 0 :=
    measure_iUnion_null fun g => null_preimage _ (isometry_smul ℍ g) _ h0
  have h2 : ∀ᵐ z ∂(volume : Measure ℍ), z ∈ ⋃ g : S.G, (fun z : ℍ => g • z) ⁻¹' S.D := by
    filter_upwards [S.fundamental.ae_covers] with z hz
    exact Set.mem_iUnion.2 hz
  exact volume_univ_ne_zero
    (measure_mono_null (fun z _ => Classical.em _) (measure_union_null h1 h2))

lemma proj_continuous (S : HyperbolicSurface) : Continuous S.proj := continuous_quotient_mk'

/-- Bounded continuous functions are integrable, since the area is finite. -/
theorem integrable_of_bounded (f : BoundedContinuousFunction S.Points ℝ) :
    IntegrableOn (fun z => f (S.proj z)) S.D volume := by
  have : IsFiniteMeasure ((volume : Measure ℍ).restrict S.D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact S.finite_area⟩
  exact Integrable.of_bound
    (f.continuous.comp (proj_continuous S)).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun z => f.norm_coe_le_norm _)

/-- On a closed surface every continuous function is integrable. -/
theorem integrable_of_compact (hS : CompactSpace S.Points) (f : C(S.Points, ℝ)) :
    IntegrableOn (fun z => f (S.proj z)) S.D volume :=
  integrable_of_bounded (BoundedContinuousFunction.mkOfCompact f)

/-- On a closed surface the integrability clause in `ApproximatesArea` can be dropped: the condition
is literally the one of the source, for all continuous functions. -/
theorem approximatesArea_iff_of_compact (hS : CompactSpace S.Points) (γ : ℕ → ClosedGeodesic S) :
    ApproximatesArea γ ↔ ∀ f : C(S.Points, ℝ),
      Tendsto (fun n => (γ n).length⁻¹ * ∫ t in (0 : ℝ)..(γ n).length, f (S.proj ((γ n).lift t)))
        atTop (𝓝 (⨍ z in S.D, f (S.proj z))) :=
  ⟨fun h f => h f (integrable_of_compact hS f), fun h f _ => h f⟩

/-- The approximation condition with bounded continuous test functions only.  This is the usual
condition on a surface with cusps. -/
def ApproximatesAreaBounded (γ : ℕ → ClosedGeodesic S) : Prop :=
  ∀ f : BoundedContinuousFunction S.Points ℝ,
    Tendsto (fun n => (γ n).length⁻¹ * ∫ t in (0 : ℝ)..(γ n).length, f (S.proj ((γ n).lift t)))
      atTop (𝓝 (⨍ z in S.D, f (S.proj z)))

/-- `ApproximatesArea` tests all bounded continuous functions, among others. -/
theorem ApproximatesArea.bounded {γ : ℕ → ClosedGeodesic S} (h : ApproximatesArea γ) :
    ApproximatesAreaBounded γ :=
  fun f => h f.toContinuousMap (integrable_of_bounded f)

/-- Normalisation, by the constant function `1`.  If the averages along `γ n` converge to `κ` times
the integral over the surface, for all integrable continuous functions, then `κ` is the inverse of
the total area.  So `L_g` in the source has to be the area divided by the total area. -/
theorem normalization (γ : ℕ → ClosedGeodesic S) (κ : ℝ)
    (h : ∀ f : C(S.Points, ℝ), IntegrableOn (fun z => f (S.proj z)) S.D volume →
      Tendsto (fun n => (γ n).length⁻¹ * ∫ t in (0 : ℝ)..(γ n).length, f (S.proj ((γ n).lift t)))
        atTop (𝓝 (κ * ∫ z in S.D, f (S.proj z)))) :
    κ = ((volume : Measure ℍ).real S.D)⁻¹ := by
  have h1 := h (ContinuousMap.const _ 1)
    (integrable_of_bounded (BoundedContinuousFunction.const _ 1))
  have h2 : ∀ n, (γ n).length⁻¹ * ∫ t in (0 : ℝ)..(γ n).length,
      (ContinuousMap.const S.Points (1 : ℝ)) (S.proj ((γ n).lift t)) = 1 := fun n => by
    simp [(γ n).length_pos.ne']
  simp only [h2] at h1
  have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
  have h4 : κ * (volume : Measure ℍ).real S.D = 1 := by simpa using h3
  exact eq_inv_of_mul_eq_one_left h4

/-- With the normalisation used in `ApproximatesArea`, the total mass is `1`. -/
theorem mass_one (S : HyperbolicSurface) : ⨍ _z in S.D, (1 : ℝ) = 1 := by
  have h := (area_pos S).ne'
  rw [setAverage_eq]
  simp [h]

/-! ### Summary theorems -/

/-- The question with bounded continuous test functions: the answer is still no.  On a surface with
cusps this is the usual condition, and it is weaker than `ApproximatesArea`. -/
theorem no_uniform_of_bounded_tests (S : HyperbolicSurface) :
    ¬ ∃ γ : ℕ → ClosedGeodesic S, Tendsto (fun n => (γ n).length) atTop atTop ∧
      ApproximatesAreaBounded γ ∧ TendstoUniformly (ratio γ) (fun c => c.length) atTop := by
  rintro ⟨γ, -, -, hu⟩
  exact no_uniform_length γ hu

/-- All answers together, for each surface `S`:
1. no uniform convergence to the length for long sequences approximating the area (bounded tests);
2. no uniform convergence to `κ * length`, for any `κ > 0` and any sequence;
3. the failure in 2 already occurs on primitive closed geodesics;
4. on a closed surface, pointwise convergence to any `F` is uniform on curves of bounded length and,
   for long sequences, uniform on all curves relative to `l(c)`. -/
theorem full_answer (S : HyperbolicSurface) :
    (¬ ∃ γ : ℕ → ClosedGeodesic S, Tendsto (fun n => (γ n).length) atTop atTop ∧
      ApproximatesAreaBounded γ ∧ TendstoUniformly (ratio γ) (fun c => c.length) atTop) ∧
    (∀ (γ : ℕ → ClosedGeodesic S) (κ : ℝ), 0 < κ →
      ¬ TendstoUniformly (ratio γ) (fun c => κ * c.length) atTop) ∧
    (∀ (γ : ℕ → ClosedGeodesic S) (κ : ℝ), 0 < κ →
      ¬ TendstoUniformlyOn (ratio γ) (fun c => κ * c.length) atTop {c | c.Primitive}) ∧
    (CompactSpace S.Points → ∀ (γ : ℕ → ClosedGeodesic S) (F : ClosedGeodesic S → ℝ),
      (∀ c, Tendsto (fun n => ratio γ n c) atTop (𝓝 (F c))) →
      (∀ R : ℝ, TendstoUniformlyOn (ratio γ) F atTop {c | c.length ≤ R}) ∧
      (Tendsto (fun n => (γ n).length) atTop atTop →
        TendstoUniformly (fun n c => ratio γ n c / c.length) (fun c => F c / c.length) atTop)) :=
  ⟨no_uniform_of_bounded_tests S, no_uniform, no_uniform_primitive,
    fun hS γ F hF => ⟨uniform_bounded hS γ F hF, uniform_relative hS γ F hF⟩⟩

end OMA.Aux

/-- The answer to the question is no.  The proof uses only the uniform convergence: the hypotheses
on `γ` are discarded, so nothing depends on whether they can be met. -/
theorem OMA.solution : type_of% @OMA.S_mo_230676.main := by
  rintro S ⟨γ, -, -, hu⟩
  exact OMA.Aux.no_uniform_length γ hu
