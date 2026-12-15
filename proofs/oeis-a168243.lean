import OMAStatements.S_oeis_a168243

/-! ## LTSDevelopment.ArcErrors -/
section


/-!
# Combining the arc errors for A168243

The inputs to `coefficient_error_of_arc_bounds` are the three estimates for the
Cauchy integral. The scale is explicit, including the cutoff and the saving.
The theorem is conditional on these analytic inputs.
-/

open Filter Asymptotics
open scoped Topology

namespace A168243.ArcErrors

noncomputable section

/-- The power of the coefficient index used to compare error terms. -/
def scale (a : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ a

/-- Half-width of the central arc. -/
def width (n : ℕ) : ℝ := scale (-(3 / 4 : ℝ)) n

private theorem arcPower_bound {a b e : ℝ}
    (h : a + (-(3 / 4 : ℝ)) * b ≤ e) :
    (fun n : ℕ => scale a n * width n ^ b) =O[atTop] scale e := by
  apply IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  rw [width, scale, scale, scale, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le hn' h

/-- The major arc, boundary terms, and differentiated minor arc together give a
relative power saving of one twenty-fifth in the coefficient estimate. -/
theorem coefficient_error_of_arc_bounds
    {X : Type*} [NormedAddCommGroup X]
    (coeff model major boundary minor : ℕ → X)
    (decompose : coeff - model =ᶠ[atTop] major + boundary + minor)
    (hMajor : major =O[atTop] fun n => scale 1 n * width n ^ (3 - Real.log 2))
    (hBoundary : boundary =O[atTop] fun n => scale (-1) n * width n ^ (-Real.log 2))
    (hMinor : minor =O[atTop] fun n => scale (-1 / 2 + 3 / 1000) n *
      width n ^ (1 / 2 - Real.log 2 - 1 / 1000)) :
    (coeff - model) =O[atTop] scale (Real.log 2 - 1 - 1 / 25) := by
  have hm := hMajor.trans (arcPower_bound (e := Real.log 2 - 1 - 1 / 25)
    (by linarith only [Real.log_two_gt_d9]))
  have hb := hBoundary.trans (arcPower_bound (e := Real.log 2 - 1 - 1 / 25)
    (by linarith only [Real.log_two_gt_d9]))
  have hi := hMinor.trans (arcPower_bound (e := Real.log 2 - 1 - 1 / 25)
    (by linarith only [Real.log_two_gt_d9]))
  exact decompose.isBigO.trans ((hm.add hb).add hi)

/-- Multiplying the coefficient error by the normalizing power makes the error
tend to zero, using its explicit relative saving. -/
theorem normalized_limit_of_error (coeff model : ℕ → ℝ) {B : ℝ}
    (hError : (coeff - model) =O[atTop] scale (Real.log 2 - 1 - 1 / 25))
    (hModel : Tendsto (fun n : ℕ => model n * scale (1 - Real.log 2) n) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => coeff n * scale (1 - Real.log 2) n) atTop (𝓝 B) := by
  have hmul : ((coeff - model) * scale (1 - Real.log 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-(1 / 25 : ℝ))) :=
    IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow _ _ _ hError
      (isBigO_refl (scale (1 - Real.log 2)) _) (by linarith)
  have hzero := hmul.trans_tendsto
    ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 25 : ℝ))).comp tendsto_natCast_atTop_atTop)
  have htotal := hzero.add hModel
  simpa only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, sub_mul, sub_add_cancel,
    zero_add, Pi.add_def] using htotal


end

end A168243.ArcErrors
end

/-! ## MajorTransfer -/
section


namespace A168243.MajorTransfer

open Filter Asymptotics A168243.ArcErrors
open scoped Topology Interval

theorem gap {t : ℂ} (ht : ‖t‖ ≤ 1/2) :
    (1/2:ℝ)*‖t‖ ≤ ‖1-Complex.exp (-t)‖ := by
  have he := Complex.norm_exp_sub_one_sub_id_le (x := -t) (by rw [norm_neg]; linarith)
  have h := norm_sub_le (Complex.exp (-t)-1-(-t)) (Complex.exp (-t)-1)
  rw [show Complex.exp (-t)-1-(-t)-(Complex.exp (-t)-1) = t by ring,
    norm_sub_rev (Complex.exp (-t)) 1] at h
  rw [norm_neg] at he
  nlinarith [mul_nonneg (norm_nonneg t) (sub_nonneg.mpr ht)]

/-- A uniform estimate for the logarithmic remainder gives the desired
pointwise coefficient-integrand estimate, with all constants explicit. -/
theorem product_error {A ρ B N : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (_hB : 0 ≤ B) (_hN : 0 ≤ N) {t E : ℂ} (ht0 : 0 < ‖t‖)
    (ht : ‖t‖ ≤ 1/2) (he : ‖E‖ ≤ 1) (hE : ‖E‖ ≤ B*N*‖t‖^2) :
    let G := (A:ℂ)*(1-Complex.exp (-t))^((-ρ:ℝ):ℂ)
    ‖G * Complex.exp E - G‖ ≤ (2*A*(1/2:ℝ)^(-ρ)*B)*N*‖t‖^(2-ρ) := by
  dsimp only
  rw [← mul_sub_one, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hA, Complex.norm_cpow_real]
  have hg := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : 0 < (1/2:ℝ)) ht0)
    (gap ht) (neg_nonpos.mpr hρ)
  rw [Real.mul_rpow (by norm_num) ht0.le] at hg
  have h1 := (Complex.norm_exp_sub_one_le he).trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  calc
    _ ≤ (A*((1/2:ℝ)^(-ρ)*‖t‖^(-ρ))) * (2*(B*N*‖t‖^2)) := by gcongr
    _ = _ := by
      rw [show (2:ℝ)-ρ = -ρ+2 by ring, Real.rpow_add ht0, Real.rpow_two]
      ring

/-- Integrate a uniform pointwise estimate over the central arc. -/
theorem integrated {ρ : ℝ} (K : ℕ → ℝ → ℂ) (D : ℝ) (_hD : 0 ≤ D)
    (h : ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Set.Icc (-(width n)) (width n),
      ‖K n θ‖ ≤ D * (n:ℝ) * (width n)^(2-ρ)) :
    (fun n : ℕ => Real.exp 1/(2*Real.pi) * (∫ θ in -(width n)..width n, K n θ).re)
      =O[atTop] fun n : ℕ => scale 1 n * (width n)^(3-ρ) := by
  apply IsBigO.of_bound (Real.exp 1/(2*Real.pi) * (2*D))
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hw : 0 < width n := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  have hw' : -(width n) ≤ width n := by linarith
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(width n)) (b := width n)
    (f := K n) (fun θ hθ => hn θ (by rw [Set.uIoc_of_le hw'] at hθ; exact ⟨hθ.1.le,hθ.2⟩))
  rw [abs_of_nonneg (sub_nonneg.mpr hw')] at ht
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hs : 0 ≤ Real.exp 1/(2*Real.pi) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs, scale, Real.rpow_one,
    Real.norm_of_nonneg (mul_nonneg hn' (Real.rpow_nonneg hw.le _))]
  have hpow : (width n)^(3-ρ) = (width n)^(2-ρ)*(width n) := by
    rw [show (3:ℝ)-ρ=(2-ρ)+1 by ring, Real.rpow_add hw, Real.rpow_one]
  rw [hpow]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ht) hs
    _ = _ := by ring

/-- Logarithmic parameter on the coefficient circle. -/
noncomputable def time (n : ℕ) (θ : ℝ) : ℂ := (1/(n:ℝ):ℝ) - (θ:ℂ)*Complex.I

theorem time_bounds {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : |θ| ≤ width n) :
    0 < ‖time n θ‖ ∧ ‖time n θ‖ ≤ 2*width n ∧ (time n θ).re = (n:ℝ)⁻¹ := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn1
  have hsmall : 1/(n:ℝ) ≤ width n := by
    rw [width,scale,one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hre : (time n θ).re = (n:ℝ)⁻¹ := by simp [time,one_div]
  have h1 : 0 < (time n θ).re := by rw [hre]; positivity
  refine ⟨lt_of_lt_of_le h1 (Complex.re_le_norm _),?_,hre⟩
  apply (norm_sub_le _ _).trans
  rw [one_div] at hsmall
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
    one_div, abs_inv, abs_of_nonneg hn0.le]
  linarith only [hsmall,hθ]


private theorem eventual_bounds (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2*width n ≤ 1/2 ∧ B*(n:ℝ)*(2*width n)^2 ≤ 1 := by
  have hw : Tendsto width atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).comp tendsto_natCast_atTop_atTop
  have hw2 := (hw.const_mul (2:ℝ)).eventually (gt_mem_nhds (by norm_num : (2:ℝ)*0 < 1/2))
  have ht : Tendsto (fun n : ℕ => (4*B) * (n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp
      tendsto_natCast_atTop_atTop).const_mul (4*B))
  filter_upwards [hw2,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop (0:ℕ)] with n hn h1 hn0
  refine ⟨hn.le, ?_⟩
  have hpos : (0:ℝ)<n := by exact_mod_cast hn0
  have hpow : (n:ℝ) * (width n)^2 = (n:ℝ)^(-(1/2:ℝ)) := by
    rw [width, scale, ← Real.rpow_mul_natCast hpos.le]
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hpos]; norm_num
  calc
    _ = (4*B)*((n:ℝ)*(width n)^2) := by ring
    _ ≤ 1 := by rw [hpow]; exact h1.le

/-- The uniform right-half-plane factorization implies the normalized central
arc bound, for an arbitrary positive radial amplitude. -/
theorem pointwise_from_log_error {F : ℂ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℂ, 0 < t.re → ∃ E : ℂ,
      ‖E‖ ≤ B * t.re⁻¹ * ‖t‖^2 ∧
      F (Complex.exp (-t)) = (A:ℂ)*(1-Complex.exp (-t))^(-(Real.log 2:ℂ))*Complex.exp E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Set.Icc (-(width n)) (width n),
      ‖F (Complex.exp (-(time n θ))) -
        (A:ℂ)*(1-Complex.exp (-(time n θ)))^(-(Real.log 2:ℂ))‖ ≤
        D * (n:ℝ) * (width n)^(2-Real.log 2) := by
  let ρ := Real.log 2
  have hρ : 0 ≤ ρ := (Real.log_pos (by norm_num)).le
  have hρ' : 0 ≤ 2-ρ := by dsimp [ρ]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let D := 2*A*(1/2:ℝ)^(-ρ)*B
  refine ⟨D*(2:ℝ)^(2-ρ), by dsimp [D]; positivity, ?_⟩
  filter_upwards [eventual_bounds B,eventually_gt_atTop (0:ℕ)] with n hsmall hn
  intro θ hθ
  have θsmall := abs_le.mpr hθ
  obtain ⟨ht0,ht,hre⟩ := time_bounds hn θsmall
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have ht' : 0 < (time n θ).re := by rw [hre]; positivity
  obtain ⟨E,hE,hF⟩ := h _ ht'
  rw [hre, inv_inv] at hE
  have hE1 : ‖E‖ ≤ 1 := hE.trans <| le_trans (by gcongr) hsmall.2
  have herr := product_error (A:=A) (ρ:=ρ) hA hρ hB hn0.le ht0 (ht.trans hsmall.1) hE1 hE
  rw [hF]
  simp only [Complex.ofReal_neg] at herr
  refine herr.trans ?_
  have hb := Real.rpow_le_rpow (norm_nonneg _) ht hρ'
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ width n from Real.rpow_nonneg hn0.le _)] at hb
  calc
    _ ≤ D*(n:ℝ)*((2:ℝ)^(2-ρ)*(width n)^(2-ρ)) := mul_le_mul_of_nonneg_left hb (by dsimp [D]; positivity)
    _ = _ := by ring

/-- The uniform right-half-plane factorization implies the normalized central
arc bound, for an arbitrary positive radial amplitude. -/
theorem from_log_error {F : ℂ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℂ, 0 < t.re → ∃ E : ℂ,
      ‖E‖ ≤ B * t.re⁻¹ * ‖t‖^2 ∧
      F (Complex.exp (-t)) = (A:ℂ)*(1-Complex.exp (-t))^(-(Real.log 2:ℂ))*Complex.exp E) :
    (fun n : ℕ => Real.exp 1/(2*Real.pi) * (∫ θ in -(width n)..(width n),
      Complex.exp (-(n:ℂ)*θ*Complex.I) * (F (Complex.exp (-(time n θ))) -
      (A:ℂ)*(1-Complex.exp (-(time n θ)))^(-(Real.log 2:ℂ)))).re)
      =O[atTop] fun n : ℕ => scale 1 n * (width n)^(3-Real.log 2) := by
  obtain ⟨D,hD,hpw⟩ := pointwise_from_log_error hA hB h
  apply integrated _ D hD
  filter_upwards [hpw] with n hn
  intro θ hθ
  have hphase : ‖Complex.exp (-(n:ℂ)*θ*Complex.I)‖=1 := by
    simpa using Complex.norm_exp_ofReal_mul_I (-(n:ℝ)*θ)
  rw [norm_mul, hphase, one_mul]
  exact hn θ hθ

end A168243.MajorTransfer
end

/-! ## ContourRotation -/
section


open Complex Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace A168243.ContourRotation

/-- A disc contains the triangle with vertices 0,u,v and stays in the union
of the open right half-plane and any specified neighborhood of zero. -/
theorem triangle_disc {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℂ, ∃ r : ℝ, 0 ∈ Metric.ball c r ∧ u ∈ Metric.ball c r ∧ v ∈ Metric.ball c r ∧
      ∀ z ∈ Metric.ball c r, 0 < z.re ∨ ‖z‖ < η := by
  let C := 1 + ‖u‖^2 / u.re + ‖v‖^2 / v.re
  let R := Real.sqrt (C^2 + η^2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hR2 : R ^ 2 = C^2 + η^2 := Real.sq_sqrt (by positivity)
  have hdist (z : ℂ) : dist z (C : ℂ) ^ 2 = ‖z‖^2 + C^2 - 2 * C * z.re := by
    rw [dist_eq_norm, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq,
      normSq_ofReal, conj_ofReal, mul_re, ofReal_re, ofReal_im]
    ring
  have hcu : ‖u‖^2 ≤ C * u.re := by
    apply (div_le_iff₀ hu).1
    dsimp [C]
    linarith [show 0 ≤ ‖v‖^2 / v.re by positivity]
  have hcv : ‖v‖^2 ≤ C * v.re := by
    apply (div_le_iff₀ hv).1
    dsimp [C]
    linarith [show 0 ≤ ‖u‖^2 / u.re by positivity]
  have hm (z : ℂ) (hz : ‖z‖^2 ≤ 2*C*z.re) : z ∈ Metric.ball (C : ℂ) R := by
    rw [Metric.mem_ball]
    nlinarith [hdist z, sq_pos_of_pos hη, (dist_nonneg : 0 ≤ dist z (C:ℂ))]
  refine ⟨C, R, hm 0 (by simp), hm u (by nlinarith [mul_pos hC hu]),
    hm v (by nlinarith [mul_pos hC hv]), ?_⟩
  intro z hz
  rcases lt_or_ge 0 z.re with h|h
  · exact Or.inl h
  · right
    have hd : dist z (C:ℂ) < R := hz
    have hsq : dist z (C:ℂ)^2 < R^2 := (sq_lt_sq₀ dist_nonneg hR.le).mpr hd
    nlinarith [hdist z, mul_nonpos_of_nonneg_of_nonpos hC.le h, norm_nonneg z]

/-- Line integral on a directed straight edge, parametrized on the unit interval. -/
def edge (g : ℂ → ℂ) (u v : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, g (u + (x:ℂ) * (v-u)) * (v-u)

private theorem edge_primitive {g G : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hg : ContinuousOn g (Metric.ball c r))
    (hG : ∀ z ∈ Metric.ball c r, HasDerivAt G (g z) z)
    {u v : ℂ} (hu : u ∈ Metric.ball c r) (hv : v ∈ Metric.ball c r) :
    edge g u v = G v - G u := by
  let p (x : ℝ) : ℂ := u + (x:ℂ) * (v-u)
  have hmaps : MapsTo p (uIcc 0 1) (Metric.ball c r) := by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hx
    have h := (convex_ball c r).lineMap_mem hu hv hx'
    simpa [p, AffineMap.lineMap_apply_module', Complex.real_smul, add_comm] using h
  have hp (x : ℂ) : HasDerivAt (fun t : ℂ => u + t * (v-u)) (v-u) x := by
    simpa using ((hasDerivAt_id x).mul_const (v-u)).const_add u
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => G (p t)) (g (p x) * (v-u)) x := by
    have hg' : HasDerivAt G (g (p x)) (u + (x:ℂ)*(v-u)) := hG _ (hmaps hx)
    have hfull : HasDerivAt (G ∘ fun t : ℂ => u + t*(v-u)) (g (p x)*(v-u)) (x:ℂ) :=
      HasDerivAt.comp (h := fun t : ℂ => u + t * (v-u)) (x : ℂ) hg' (hp x)
    exact hfull.comp_ofReal
  have hc : Continuous p := by dsimp [p]; fun_prop
  have hi : IntervalIntegrable (fun x => g (p x) * (v-u)) volume (0:ℝ) 1 :=
    ((hg.comp hc.continuousOn hmaps).mul continuousOn_const).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa [edge, p] using he

/-- Deformation across any finite triangle with two rightward rays. -/
theorem triangle_rotation {g : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (han : ∀ z : ℂ, 0 < z.re ∨ ‖z‖ < η → DifferentiableAt ℂ g z)
    {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    edge g 0 v - edge g 0 u = edge g u v := by
  obtain ⟨c,r,hz,hu',hv',hdom⟩ := triangle_disc hu hv hη
  have hd : DifferentiableOn ℂ g (Metric.ball c r) :=
    fun z hz => (han z (hdom z hz)).differentiableWithinAt
  obtain ⟨G,hG⟩ := hd.isExactOn_ball
  rw [edge_primitive hd.continuousOn hG hz hv', edge_primitive hd.continuousOn hG hz hu',
    edge_primitive hd.continuousOn hG hu' hv']
  abel


/-- Decay of the vertical side connecting a complex endpoint to its projection
on the real axis. -/
theorem vertical_bound (g : ℂ → ℂ)
    (hdecay : ∀ z : ℂ, 0 < z.re → ‖g z‖ ≤ 2 / (z.re * ‖z‖))
    {w : ℂ} (hw : 0 < w.re) :
    ‖edge g (w.re : ℂ) w‖ ≤ 2 / w.re^2 * ‖w - (w.re : ℂ)‖ := by
  unfold edge
  have h0 (x : ℝ) : ((w.re : ℂ) + (x : ℂ) * (w - (w.re : ℂ))).re = w.re := by simp
  have h (x : ℝ) :
      ‖g ((w.re : ℂ) + (x : ℂ) * (w - (w.re : ℂ))) * (w - (w.re : ℂ))‖ ≤
      2 / w.re^2 * ‖w - (w.re : ℂ)‖ := by
    let z : ℂ := (w.re : ℂ) + (x : ℂ) * (w - (w.re : ℂ))
    have hz : z.re = w.re := h0 x
    have hzn : w.re ≤ ‖z‖ := hz ▸ Complex.re_le_norm z
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖g z‖ ≤ 2 / (z.re * ‖z‖) := hdecay z (by simpa [hz] using hw)
      _ ≤ 2 / w.re^2 := by
        rw [hz, pow_two]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left hzn hw.le
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (fun x _ => h x)

/-- Reparametrization of a straight radial segment by the real ray coordinate. -/
theorem edge_ray (g : ℂ → ℂ) (s : ℝ) (w : ℂ) :
    edge g 0 ((s : ℂ) * w) = (∫ x in (0:ℝ)..s, g ((x:ℂ)*w)) * w := by
  unfold edge
  simp only [zero_add, sub_zero, intervalIntegral.integral_mul_const]
  have h := intervalIntegral.smul_integral_comp_mul_right (fun x : ℝ => g ((x:ℂ)*w))
    (a := (0:ℝ)) (b := 1) s
  simp only [zero_mul, one_mul, Complex.real_smul, Complex.ofReal_mul] at h
  rw [← h]
  simp only [mul_assoc]
  ring

/-- Rotation under an integrable ray decay, before evaluation of the common
integral. This is the form needed by the ray mesh estimate. -/
theorem rotate {g : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (han : ∀ z : ℂ, 0 < z.re ∨ ‖z‖ < η → DifferentiableAt ℂ g z)
    (hdecay : ∀ z : ℂ, 0 < z.re → ‖g z‖ ≤ 2 / (z.re * ‖z‖))
    {w : ℂ} (hw : 0 < w.re)
    (hray : IntegrableOn (fun x : ℝ => g ((x:ℂ)*w)) (Ioi 0))
    (hreal : IntegrableOn (fun x : ℝ => g x) (Ioi 0)) :
    (∫ x in Ioi (0:ℝ), g ((x:ℂ)*w)) * w = ∫ x in Ioi (0:ℝ), g x := by
  let D (s : ℝ) : ℂ := (∫ x in (0:ℝ)..s, g ((x:ℂ)*w)) * w -
    ∫ x in (0:ℝ)..s*w.re, g x
  have hlimit : Tendsto D atTop (𝓝 ((∫ x in Ioi (0:ℝ), g ((x:ℂ)*w)) * w -
      ∫ x in Ioi (0:ℝ), g x)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hray tendsto_id).mul_const w).sub
      (intervalIntegral_tendsto_integral_Ioi 0 hreal (tendsto_id.atTop_mul_const hw))
  have hbound : ∀ᶠ s : ℝ in atTop, ‖D s‖ ≤
      (2 * ‖w - (w.re : ℂ)‖ / w.re^2) / s := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    let v : ℂ := (s:ℂ)*w
    have hv : v.re = s * w.re := by simp [v]
    have hvp : 0 < v.re := hv ▸ mul_pos hs hw
    have hrot := triangle_rotation hη han (u := (v.re:ℂ)) (v := v) (by simpa using hvp) hvp
    have he0 : edge g 0 (v.re:ℂ) = ∫ x in (0:ℝ)..s*w.re, g x := by
      simpa [hv] using edge_ray g v.re 1
    rw [he0, show edge g 0 v = _ from edge_ray g s w] at hrot
    have hdiff : v - (v.re : ℂ) = (s : ℂ) * (w - (w.re : ℂ)) := by
      rw [hv, Complex.ofReal_mul, mul_sub]
    have hD : D s = edge g (v.re:ℂ) v := hrot
    rw [hD]
    apply (vertical_bound g hdecay hvp).trans
    rw [hdiff, hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    apply le_of_eq
    field_simp
  have hzero : Tendsto D atTop (𝓝 0) := squeeze_zero_norm' hbound
    (tendsto_const_nhds.div_atTop tendsto_id)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlimit hzero)

end A168243.ContourRotation
end
end

/-! ## CentralArc -/
section


/-! A right-endpoint mesh estimate with an integrable derivative, for complex
functions on a ray parametrized by its length. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace A168243.CentralArc

private theorem one_interval (g D : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (D x) x)
    (hD : ContinuousOn D (Icc a b)) :
    ‖(b-a) • g b - ∫ x in a..b, g x‖ ≤ (b-a) * ∫ x in a..b, ‖D x‖ := by
  have hgcont : ContinuousOn g (Icc a b) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hgi : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hab] using hgcont
  have hDi : IntervalIntegrable (fun x => ‖D x‖) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hab] using hD.norm
  rw [← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (intervalIntegrable_const) hgi]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ∫ x in a..b, ‖D x‖) ?_).trans_eq ?_
  · intro x hx
    rw [uIoc_of_le hab] at hx
    have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1.le
    have hFTC : (∫ y in x..b, D y) = g b - g x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · rw [uIcc_of_le hx.2]
        exact fun z hz => hg z (hsub hz)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx.2]
        exact hD.mono hsub
    rw [← hFTC]
    exact (intervalIntegral.norm_integral_le_integral_norm hx.2).trans
      (intervalIntegral.integral_mono_interval hx.1.le hx.2 le_rfl
        (Eventually.of_forall (fun y => norm_nonneg (D y))) hDi)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]

/-- For any positive mesh, discretizing a finite ray costs at most the mesh
times the integral of the norm of the derivative, independently of its length. -/
theorem right_sum_error (g D : ℝ → ℂ) {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    (hg : ∀ x ∈ Ici 0, HasDerivAt g (D x) x) (hD : ContinuousOn D (Ici 0)) :
    ‖h • (∑ k ∈ Finset.range N, g ((k+1:ℕ)*h)) -
      ∫ x in 0..(N:ℝ)*h, g x‖ ≤ h * ∫ x in 0..(N:ℝ)*h, ‖D x‖ := by
  let x : ℕ → ℝ := fun k => k*h
  have hx (k : ℕ) : 0 ≤ x k := mul_nonneg (Nat.cast_nonneg k) hh
  have hstep (k : ℕ) : x (k+1) - x k = h := by simp [x, add_mul]
  have hle (k : ℕ) : x k ≤ x (k+1) := sub_nonneg.mp ((hstep k).symm ▸ hh)
  have hsub (k : ℕ) : Icc (x k) (x (k+1)) ⊆ Ici 0 := fun _ hy => (hx k).trans hy.1
  have hu (k : ℕ) : uIcc (x k) (x (k+1)) ⊆ Ici 0 := by
    rw [uIcc_of_le (hle k)]; exact hsub k
  have hgc : ContinuousOn g (Ici 0) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have sg := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := N)
    (fun k _ => (hgc.mono (hu k)).intervalIntegrable (μ := volume))
  have sd := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := N)
    (fun k _ => (hD.norm.mono (hu k)).intervalIntegrable (μ := volume))
  change ‖h • (∑ k ∈ Finset.range N, g (x (k+1))) - ∫ y in 0..x N, g y‖ ≤
    h * ∫ y in 0..x N, ‖D y‖
  have hx0 : x 0 = 0 := by simp [x]
  rw [hx0] at sg sd
  rw [← sg, ← sd, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hk := one_interval g D (hle k) (fun z hz => hg z (hsub k hz)) (hD.mono (hsub k))
  simpa only [hstep] using hk

/-- The error of the infinite right-endpoint sum on a ray of unit speed. -/
theorem infinite_right_sum_error (g D : ℝ → ℂ) {h : ℝ} (hh : 0 < h)
    (hg : ∀ x ∈ Ici 0, HasDerivAt g (D x) x) (hD : ContinuousOn D (Ici 0))
    (hgi : IntegrableOn g (Ioi 0)) (hDi : IntegrableOn D (Ioi 0))
    (hs : Summable (fun k : ℕ => g ((k+1:ℕ)*h))) :
    ‖h • (∑' k : ℕ, g ((k+1:ℕ)*h)) - ∫ x in Ioi 0, g x‖ ≤
      h * ∫ x in Ioi 0, ‖D x‖ := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)*h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have hgLim := intervalIntegral_tendsto_integral_Ioi 0 hgi ht
  have hdLim := intervalIntegral_tendsto_integral_Ioi 0 hDi.norm ht
  exact le_of_tendsto_of_tendsto'
    ((hs.hasSum.tendsto_sum_nat.const_smul h).sub hgLim).norm
    (hdLim.const_mul h) (fun n => right_sum_error g D hh.le n hg hD)




noncomputable def logFactor (u : ℂ) : ℂ := Complex.log (1 + Complex.exp (-u))

private theorem decay_factor {u : ℂ} (hu : 0 < u.re) : ‖Complex.exp (-u)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hu

/-- The complex log factor and its derivative have the same uniform
reciprocal-real-part upper bound in the right half-plane. -/
theorem logFactor_bounds {u : ℂ} (hu : 0 < u.re) :
    ‖logFactor u‖ ≤ (u.re)⁻¹ ∧ ‖deriv logFactor u‖ ≤ (u.re)⁻¹ := by
  have he := decay_factor hu
  have hp : 0 < Real.exp u.re - 1 := by linarith [Real.add_one_le_exp u.re]
  have hl : ‖logFactor u‖ ≤ ‖Complex.exp (-u)‖ * (1 - ‖Complex.exp (-u)‖)⁻¹ := by
    have hb := Complex.norm_log_sub_logTaylor_le 0 he
    simpa [logFactor, Complex.logTaylor_succ, Complex.logTaylor_zero] using hb
  have hden : 0 < 1 - (Real.exp u.re)⁻¹ := by
    simpa only [sub_pos, Complex.norm_exp, Complex.neg_re, Real.exp_neg] using he
  have hr : ‖logFactor u‖ ≤ (Real.exp u.re - 1)⁻¹ := by
    apply hl.trans_eq
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
    field_simp [ne_of_gt hp, ne_of_gt hden, Real.exp_ne_zero]
  have hu' := (Complex.mem_slitPlane_of_norm_lt_one he)
  have hder := (((hasDerivAt_id u).neg.cexp).const_add 1).clog hu'
  have hs : deriv logFactor u = -Complex.exp (-u) / (1 + Complex.exp (-u)) := by
    change deriv (fun z : ℂ => Complex.log (1 + Complex.exp (-z))) u = _
    simpa using hder.deriv
  have hfinal : (Real.exp u.re - 1)⁻¹ ≤ (u.re)⁻¹ :=
    inv_anti₀ hu (by linarith [Real.add_one_le_exp u.re])
  refine ⟨hr.trans hfinal, ?_⟩
  rw [hs, norm_div, norm_neg]
  have hb := norm_sub_le_norm_add (1:ℂ) (Complex.exp (-u))
  rw [norm_one] at hb
  calc
    _ ≤ ‖Complex.exp (-u)‖ / (1 - ‖Complex.exp (-u)‖) := by
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr he) hb
    _ = (Real.exp u.re - 1)⁻¹ := by
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
      field_simp [ne_of_gt hp, ne_of_gt hden, Real.exp_ne_zero]
    _ ≤ _ := hfinal

/-- The regularization used in the central-arc Riemann sum, away from zero. -/
noncomputable def remainderKernel (u : ℂ) : ℂ :=
  (logFactor u - (Real.log 2 : ℂ) * Complex.exp (-u)) / u

/-- As the ray approaches the imaginary axis the derivative costs just
one reciprocal cosine: at u = v exp(iφ), the right side is 4/(v² cos φ). -/
theorem remainderKernel_deriv_tail {u : ℂ} (hu : 0 < u.re) (hr : 1 ≤ ‖u‖) :
    ‖deriv remainderKernel u‖ ≤ 4 / (u.re * ‖u‖) := by
  let A : ℂ := Real.log 2
  let E := Complex.exp (-u)
  have he : ‖E‖ ≤ u.re⁻¹ := by
    dsimp [E]
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
    exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u.re])
  have hA : ‖A‖ ≤ 1 := by
    dsimp [A]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hAE : ‖A*E‖ ≤ u.re⁻¹ := by
    rw [norm_mul]
    simpa using (mul_le_mul hA he (norm_nonneg _) zero_le_one)
  obtain ⟨hval,hder⟩ := logFactor_bounds hu
  have hdiff : DifferentiableAt ℂ logFactor u := by
    exact (((hasDerivAt_id u).neg.cexp.const_add 1).clog
      (Complex.mem_slitPlane_of_norm_lt_one (decay_factor hu))).differentiableAt
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hex : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-E) u := by
    simpa [E] using (hasDerivAt_id u).neg.cexp
  have hd' := ((hdiff.hasDerivAt.sub (hex.const_mul A)).div (hasDerivAt_id u) hu0).deriv
  have hd : deriv remainderKernel u =
      ((deriv logFactor u + A*E)*u - (logFactor u - A*E)) / u^2 := by
    change deriv ((logFactor - fun z => A * Complex.exp (-z)) / id) u = _
    simpa [A, E] using hd'
  have hD : ‖deriv logFactor u + A*E‖ ≤ 2 * u.re⁻¹ :=
    (norm_add_le _ _).trans (by linarith)
  have hg : ‖logFactor u - A*E‖ ≤ 2 * u.re⁻¹ :=
    (norm_sub_le _ _).trans (by linarith)
  have huNorm : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hr
  rw [hd, norm_div, norm_pow]
  calc
    _ ≤ (2 * u.re⁻¹ * ‖u‖ + 2 * u.re⁻¹) / ‖u‖^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add ?_ hg)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hD huNorm.le
    _ ≤ 4 / (u.re * ‖u‖) := by
      field_simp [hu.ne', huNorm.ne']
      nlinarith



noncomputable def regularizedKernel : ℂ → ℂ :=
  dslope (fun u : ℂ => logFactor u - (Real.log 2 : ℂ) * Complex.exp (-u)) 0

theorem regularizedKernel_eq {u : ℂ} (hu : u ≠ 0) :
    regularizedKernel u = remainderKernel u := by
  rw [regularizedKernel, dslope_of_ne _ hu, slope_def_module, remainderKernel]
  norm_num [logFactor, div_eq_inv_mul]

private theorem regularized_eq_eventually {u : ℂ} (hu : u ≠ 0) :
    regularizedKernel =ᶠ[𝓝 u] remainderKernel :=
  Filter.eventually_of_mem (isOpen_ne.mem_nhds hu) fun _ hz => regularizedKernel_eq hz

theorem regularizedKernel_analytic {u : ℂ} (hs : 1 + Complex.exp (-u) ∈ Complex.slitPlane) :
    AnalyticAt ℂ regularizedKernel u := by
  have hl : AnalyticAt ℂ logFactor u :=
    AnalyticAt.clog (f := fun z : ℂ => 1 + Complex.exp (-z)) (by fun_prop) hs
  have hn : AnalyticAt ℂ (fun z : ℂ => logFactor z - (Real.log 2 : ℂ) * Complex.exp (-z)) u :=
    hl.sub (by fun_prop)
  rcases eq_or_ne u 0 with rfl | hne
  · obtain ⟨p, hp⟩ := hn
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · apply (analyticAt_congr (regularized_eq_eventually hne)).2
    exact hn.div (by fun_prop) hne

private theorem slit_unit_disk {u : ℂ} (hu : ‖u‖ ≤ 1) :
    1 + Complex.exp (-u) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.add_re, Complex.one_re, Complex.exp_re, Complex.neg_im, Real.cos_neg]
  have him := (abs_le.mp ((Complex.abs_im_le_norm u).trans hu))
  have hc : 0 < Real.cos u.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, him.1],
       by linarith [Real.pi_gt_three, him.2]⟩
  positivity

/-- The kernel is holomorphic on the right half-plane and across the origin. -/
theorem regularizedKernel_region (z : ℂ) (hz : 0 < z.re ∨ ‖z‖ < 1) :
    DifferentiableAt ℂ regularizedKernel z := by
  apply AnalyticAt.differentiableAt
  apply regularizedKernel_analytic
  rcases hz with hr | hb
  · exact Complex.mem_slitPlane_of_norm_lt_one (decay_factor hr)
  · exact slit_unit_disk hb.le

theorem regularizedKernel_bound_on_disk :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, ‖u‖ ≤ 1 →
      ‖regularizedKernel u‖ + ‖deriv regularizedKernel u‖ ≤ C := by
  have hc : ContinuousOn (fun u : ℂ => ‖regularizedKernel u‖ + ‖deriv regularizedKernel u‖)
      (Metric.closedBall 0 1) := by
    intro u hu
    have hn : ‖u‖ ≤ 1 := by simpa using hu
    have ha := regularizedKernel_analytic (slit_unit_disk hn)
    exact (ha.continuousAt.norm.add ha.deriv.continuousAt.norm).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hc
  exact ⟨max C 0, le_max_right _ _, fun u hu =>
    le_trans (hC ⟨u, by simpa using hu, rfl⟩) (le_max_left _ _)⟩
/-- Pointwise integrable decay of the kernel itself along every right ray. -/
theorem regularizedKernel_tail {u : ℂ} (hu : 0 < u.re) :
    ‖regularizedKernel u‖ ≤ 2 / (u.re * ‖u‖) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have he : ‖Complex.exp (-u)‖ ≤ u.re⁻¹ := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
    exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u.re])
  have hA : ‖(Real.log 2 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [regularizedKernel_eq hu0, remainderKernel, norm_div]
  calc
    _ ≤ (u.re⁻¹ + u.re⁻¹) / ‖u‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add (logFactor_bounds hu).1 ?_)
      rw [norm_mul]
      simpa using (mul_le_mul hA he (norm_nonneg _) zero_le_one)
    _ = _ := by field_simp <;> norm_num

theorem regularizedKernel_deriv_tail {u : ℂ} (hu : 0 < u.re) (hr : 1 ≤ ‖u‖) :
    ‖deriv regularizedKernel u‖ ≤ 4 / (u.re * ‖u‖) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [(regularized_eq_eventually hu0).deriv_eq]
  exact remainderKernel_deriv_tail hu hr


end A168243.CentralArc
end

/-! ## CentralArcMesh -/
section


open Set Filter MeasureTheory
open scoped Topology Interval
namespace A168243.CentralArc

private theorem ray_integral_bound (f : ℝ → ℂ) {B D : ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hs : ∀ x ∈ Ioc 0 1, ‖f x‖ ≤ B)
    (hl : ∀ x ∈ Ioi 1, ‖f x‖ ≤ D * x ^ (-(2 : ℝ))) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi 0, ‖f x‖) ≤ B + D := by
  have hf0 : IntegrableOn f (Ioc 0 1) :=
    ((hf.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hp : IntegrableOn (fun x : ℝ => x ^ (-(2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hg1 := hp.const_mul D
  have hf1 : IntegrableOn f (Ioi 1) := hg1.mono'
    ((hf.mono (fun _ hx => (zero_le_one : (0:ℝ) ≤ 1).trans (Set.mem_Ioi.mp hx).le)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hl))
  have hlow : ∫ x in Ioc 0 1, ‖f x‖ ≤ B := by
    calc
      _ ≤ ∫ _ in Ioc (0:ℝ) 1, B :=
        setIntegral_mono_on hf0.norm (integrableOn_const (by simp)) measurableSet_Ioc hs
      _ = B := by simp
  have hhigh : ∫ x in Ioi 1, ‖f x‖ ≤ D := by
    calc
      _ ≤ ∫ x in Ioi 1, D * x ^ (-(2:ℝ)) :=
        setIntegral_mono_on hf1.norm hg1 measurableSet_Ioi hl
      _ = D := by rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact ⟨hf0.union hf1, (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hf0.norm hf1.norm).trans_le (add_le_add hlow hhigh)⟩

private theorem analytic_on_ray {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    AnalyticAt ℂ regularizedKernel ((x:ℂ)*w) := by
  apply regularizedKernel_analytic
  rcases hx.eq_or_lt with rfl | h
  · norm_num [Complex.mem_slitPlane_iff]
  · apply Complex.mem_slitPlane_of_norm_lt_one
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    simpa [Complex.mul_re] using neg_lt_zero.mpr (mul_pos h hw)

private theorem norm_ray {w : ℂ} (hw : ‖w‖ = 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖(x : ℂ)*w‖ = x := by simp [hw, Real.norm_eq_abs, abs_of_nonneg hx]

private theorem regularizedKernel_ray_summable {w : ℂ} (hwr : 0 < w.re) (hw : ‖w‖ = 1)
    {h : ℝ} (hh : 0 < h) :
    Summable (fun k : ℕ => regularizedKernel ((((k+1 : ℕ) : ℝ)*h:ℝ) * w)) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ)^2)) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsn := (summable_nat_add_iff 1).mpr hs
  refine (hsn.mul_left (2 / (w.re * h^2))).of_norm_bounded ?_
  intro k
  have hkh : 0 < ((k+1 : ℕ) : ℝ)*h := mul_pos (by positivity) hh
  have hre : (((((k+1 : ℕ) : ℝ)*h:ℝ):ℂ) * w).re = ((k+1 : ℕ) : ℝ)*h*w.re := by
    simp [Complex.mul_re]
  have ht := regularizedKernel_tail (u := (((((k+1 : ℕ) : ℝ)*h:ℝ):ℂ) * w))
    (hre ▸ mul_pos hkh hwr)
  rw [hre, norm_ray hw hkh.le] at ht
  refine ht.trans_eq ?_
  try push_cast
  field_simp

/-- Uniform Riemann-sum error for the actual regularized logarithm on any right
unit ray; its dependence on the ray is at most one reciprocal cosine. -/
theorem regularizedKernel_mesh_integrable :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℂ), 0 < w.re → ‖w‖ = 1 →
      IntegrableOn (fun x : ℝ => regularizedKernel ((x:ℂ)*w)) (Ioi 0) ∧ ∀ (h : ℝ), 0 < h →
    ‖h • (∑' k : ℕ, regularizedKernel (((((k+1:ℕ):ℝ)*h):ℝ) * w)) -
       ∫ x : ℝ in Ioi 0, regularizedKernel ((x:ℂ)*w)‖ ≤ h * (C + 4 / w.re) := by
  obtain ⟨C,hC,hb⟩ := regularizedKernel_bound_on_disk
  refine ⟨C,hC,?_⟩
  intro w hwr hw
  let g (x : ℝ) := regularizedKernel ((x:ℂ)*w)
  let D (x : ℝ) := deriv regularizedKernel ((x:ℂ)*w) * w
  have hDer (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (D x) x := by
    have H := (analytic_on_ray hwr hx).differentiableAt.hasDerivAt
    simpa [g,D] using (H.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).mul_const w)).comp_ofReal
  have hgc : ContinuousOn g (Ici 0) := fun x hx => (hDer x hx).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Ici 0) := by
    intro x hx
    have hInner : ContinuousAt (fun y : ℝ => (y : ℂ) * w) x := by fun_prop
    have hComp : ContinuousAt (fun y : ℝ => deriv regularizedKernel ((y : ℂ)*w)) x :=
      ContinuousAt.comp (f := fun y : ℝ => (y : ℂ)*w) (analytic_on_ray hwr hx).deriv.continuousAt hInner
    exact (hComp.mul_const w).continuousWithinAt
  have hsm1 (x : ℝ) (hx : x ∈ Ioc 0 1) : ‖g x‖ ≤ C := by
    have hh' := hb ((x:ℂ)*w) (by rw [norm_ray hw hx.1.le]; exact hx.2)
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hh'
  have hsm2 (x : ℝ) (hx : x ∈ Ioc 0 1) : ‖D x‖ ≤ C := by
    have hh' := hb ((x:ℂ)*w) (by rw [norm_ray hw hx.1.le]; exact hx.2)
    simp only [D,norm_mul,hw,mul_one]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh'
  have hre (x : ℝ) : ((x : ℂ)*w).re = x*w.re := by simp [Complex.mul_re]
  have htail (A x : ℝ) (hx : 0 < x) :
      A / (x*w.re*x) = (A / w.re) * x ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hx.le]; norm_num; field_simp
  have hlg1 (x : ℝ) (hx : x ∈ Ioi 1) : ‖g x‖ ≤ (2 / w.re)*x ^ (-(2:ℝ)) := by
    have hxp := (zero_lt_one : (0:ℝ)<1).trans (Set.mem_Ioi.mp hx)
    have H := regularizedKernel_tail (u := (x:ℂ)*w) ((hre x) ▸ (mul_pos hxp hwr))
    rw [hre, norm_ray hw hxp.le] at H
    exact H.trans_eq (htail _ _ hxp)
  have hlg2 (x : ℝ) (hx : x ∈ Ioi 1) : ‖D x‖ ≤ (4 / w.re)*x ^ (-(2:ℝ)) := by
    have hxp := (zero_lt_one : (0:ℝ)<1).trans (Set.mem_Ioi.mp hx)
    have H := regularizedKernel_deriv_tail (u := (x:ℂ)*w) ((hre x) ▸ (mul_pos hxp hwr))
      (by rw [norm_ray hw hxp.le]; exact (Set.mem_Ioi.mp hx).le)
    rw [hre, norm_ray hw hxp.le] at H
    simpa only [D,norm_mul,hw,mul_one] using H.trans_eq (htail _ _ hxp)
  have hgI := (ray_integral_bound g hgc hsm1 hlg1).1
  obtain ⟨hDI,hInt⟩ := ray_integral_bound D hDc hsm2 hlg2
  refine ⟨hgI, ?_⟩
  intro h hh
  exact (infinite_right_sum_error g D hh hDer hDc hgI hDI
    (regularizedKernel_ray_summable hwr hw hh)).trans (mul_le_mul_of_nonneg_left hInt hh.le)

theorem regularizedKernel_mesh_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℂ), 0 < w.re → ‖w‖ = 1 → ∀ (h : ℝ), 0 < h →
    ‖h • (∑' k : ℕ, regularizedKernel (((((k+1:ℕ):ℝ)*h):ℝ) * w)) -
       ∫ x : ℝ in Ioi 0, regularizedKernel ((x:ℂ)*w)‖ ≤ h * (C + 4 / w.re) := by
  obtain ⟨C,hC,H⟩ := regularizedKernel_mesh_integrable
  exact ⟨C,hC,fun w hwr hw => (H w hwr hw).2⟩

theorem regularizedKernel_integrable {w : ℂ} (hwr : 0 < w.re) (hw : ‖w‖ = 1) :
    IntegrableOn (fun x : ℝ => regularizedKernel ((x:ℂ)*w)) (Ioi 0) := by
  obtain ⟨C,hC,H⟩ := regularizedKernel_mesh_integrable
  exact (H w hwr hw).1



/-- Splitting off the geometric logarithm isolates a summable ray mesh. -/
theorem logarithmic_sum_decomposition {w : ℂ} (hwr : 0 < w.re) (hw : ‖w‖ = 1)
    {h : ℝ} (hh : 0 < h) :
    (∑' k : ℕ, Complex.log (1 + (Complex.exp (-((h:ℂ)*w)))^(k+1)) / ((k+1:ℕ):ℂ)) =
    -(Real.log 2 : ℂ) * Complex.log (1 - Complex.exp (-((h:ℂ)*w))) +
      ((h:ℂ)*w) * ∑' k : ℕ, regularizedKernel (((((k+1:ℕ):ℝ)*h):ℝ) * w) := by
  let t : ℂ := (h:ℂ) * w
  have ht : 0 < t.re := by simpa [t, Complex.mul_re] using mul_pos hh hwr
  have he : ‖Complex.exp (-t)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr ht
  have htz : t ≠ 0 := by intro h0; simp [h0] at ht
  have hgeom := (Complex.hasSum_taylorSeries_neg_log' he).mul_left (Real.log 2 : ℂ)
  have hray := ((regularizedKernel_ray_summable hwr hw hh).hasSum).mul_left t
  have H := hgeom.add hray
  have oneTerm (k : ℕ) :
      (Real.log 2 : ℂ) * ((Complex.exp (-t))^(k+1) / (k+1:ℂ)) +
      t * regularizedKernel (((((k+1:ℕ):ℝ)*h):ℝ) * w) =
      Complex.log (1 + (Complex.exp (-t))^(k+1)) / ((k+1:ℕ):ℂ) := by
    let j : ℂ := (k+1 : ℕ)
    have hj : j ≠ 0 := by dsimp [j]; exact_mod_cast Nat.succ_ne_zero k
    have heq : (((((k+1:ℕ):ℝ)*h):ℝ):ℂ) * w = j*t := by simp [j,t,mul_assoc]
    have hz : j*t ≠ 0 := mul_ne_zero hj htz
    have ep : Complex.exp (-(j*t)) = (Complex.exp (-t))^(k+1) := by
      rw [← Complex.exp_nat_mul]; congr 1; simp [j]
    rw [heq, regularizedKernel_eq hz, remainderKernel, logFactor, ep]
    change _ = _ / j
    have hjcast : (k+1 : ℂ) = j := by simp [j]
    rw [hjcast]
    field_simp [hj, htz] <;> ring
  rw [← tsum_congr oneTerm]
  simpa [t, neg_mul] using H.tsum_eq

end A168243.CentralArc
end

/-! ## InsideDisk -/
section


open Finset
open OMA.S_oeis_a168243

namespace A168243

theorem abs_divisor_difference_le (k : ℕ) : |(b k : ℝ)| ≤ k := by
  have ho := (Finset.card_filter_le k.divisors Odd).trans (Nat.card_divisors_le_self k)
  have he := (Finset.card_filter_le k.divisors Even).trans (Nat.card_divisors_le_self k)
  rw [b, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ (k.divisors.filter Odd).card by positivity,
    show (0:ℝ) ≤ (k.divisors.filter Even).card by positivity,
    show ((k.divisors.filter Odd).card:ℝ) ≤ k by exact_mod_cast ho,
    show ((k.divisors.filter Even).card:ℝ) ≤ k by exact_mod_cast he]

private theorem coeff_recurrence_real (n : ℕ) :
    ((n+1:ℕ):ℝ) * (c (n+1):ℝ) =
    ∑ k : Fin (n+1), ((b (k+1)):ℝ) * (c (n-k):ℝ) := by
  rw [c]
  push_cast
  field_simp

private theorem weighted_step (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ((n+1:ℕ):ℝ) * (|(c (n+1):ℝ)| * r^(n+1)) ≤
    ∑ k : Fin (n+1), (((k.val+1:ℕ):ℝ) * r^(k.val+1)) * (|(c (n-k):ℝ)| * r^(n-k.val)) := by
  have ha := congrArg abs (coeff_recurrence_real n)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ))] at ha
  rw [← mul_assoc, ha]
  apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have hk : k.val+1+(n-k.val) = n+1 := by have := k.isLt; omega
  have hp : r^(n+1) = r^(k.val+1)*r^(n-k.val) := by rw [← pow_add, hk]
  rw [abs_mul, hp]
  calc
    _ ≤ ((((k.val+1:ℕ):ℝ) * |(c (n-k):ℝ)|) * (r^(k.val+1)*r^(n-k.val))) := by
      gcongr
      exact abs_divisor_difference_le _
    _ = _ := by ring

theorem weighted_coeff_bounded (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |(c n : ℝ)| * r^n ≤ M := by
  let w := fun k : ℕ => (k:ℝ)*r^k
  have hw : Summable w := by
    simpa [w] using summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)
  have hw0 (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (∑' k, w k)
  let v := fun k : ℕ => |(c k:ℝ)| * r^k
  have hv0 (k : ℕ) : 0 ≤ v k := by dsimp [v]; positivity
  let M := ∑ k ∈ Finset.range (N+1), v k
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => hv0 i)
  refine ⟨M,hM,?_⟩
  intro n
  change v n ≤ M
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N
    · exact Finset.single_le_sum (fun i _ => hv0 i) (Finset.mem_range.mpr (by omega))
    · cases n with
      | zero => omega
      | succ n =>
        have hsteps := weighted_step r hr n
        have hm : ((n+1:ℕ):ℝ) * v (n+1) ≤ ((n+1:ℕ):ℝ) * M := calc
          _ ≤ ∑ k : Fin (n+1), w (k.val+1) * v (n-k.val) := hsteps
          _ ≤ ∑ k : Fin (n+1), w (k.val+1) * M := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (ih _ (by omega)) (hw0 _)
          _ = (∑ k : Fin (n+1), w (k.val+1)) * M := (Finset.sum_mul ..).symm
          _ ≤ (∑' k, w k) * M := by
            apply mul_le_mul_of_nonneg_right _ hM
            rw [← Finset.sum_range (fun k => w (k+1))]
            have hs := hw.sum_le_tsum (Finset.range (n+2)) (fun k _ => hw0 k)
            simpa [Finset.sum_range_succ', w] using hs
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hM
            exact le_trans (le_of_lt hN) (by exact_mod_cast (show N ≤ n+1 by omega))
        exact le_of_mul_le_mul_left hm (by positivity)

theorem coeff_summable_inside (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => |(c n:ℝ)| * r^n) := by
  obtain ⟨s, hrs, hs1⟩ := exists_between hr1
  have hs : 0 < s := lt_of_le_of_lt hr hrs
  obtain ⟨M,hM,hm⟩ := weighted_coeff_bounded s hs.le hs1
  have hg := (summable_geometric_of_lt_one (div_nonneg hr hs.le) ((div_lt_one hs).2 hrs)).mul_left M
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hg
  intro n
  have h := mul_le_mul_of_nonneg_right (hm n) (pow_nonneg (div_nonneg hr hs.le) n)
  have heq : s * (r / s) = r := by field_simp
  simpa only [mul_assoc, ← mul_pow, heq] using h

end A168243
end

/-! ## LambertSeries -/
section


open Finset Nat
open OMA.S_oeis_a168243

namespace A168243

/-- The signed divisor count is the divisor sum appearing in the logarithm. -/
theorem b_eq_sum_sign (n : ℕ) :
    (b n : ℂ) = ∑ d ∈ n.divisors, (-1 : ℂ) ^ (d + 1) := by
  have hsign (d : ℕ) : (-1 : ℂ) ^ (d + 1) = if Odd d then 1 else -1 := by
    by_cases hd : Odd d
    · simp [hd, pow_succ, hd.neg_one_pow]
    · have he : Even d := Nat.not_odd_iff_even.mp hd
      simp [hd, pow_succ, he.neg_one_pow]
  simp [b, hsign, Finset.sum_ite, Nat.not_odd_iff_even, sub_eq_add_neg]

private noncomputable def lambertTerm (z : ℂ) (p : ℕ+ × ℕ+) :=
  (-1 : ℂ) ^ (p.2.val + 1) * z ^ (p.1.val * p.2.val) / (p.1.val * p.2.val : ℕ)

/-- Absolute convergence of the double series justifies regrouping by the product of its indices. -/
private theorem summable_lambertTerm {z : ℂ} (hz : ‖z‖ < 1) : Summable (lambertTerm z) := by
  apply Summable.of_norm
  have h := (summable_prod_mul_pow 0 hz).norm
  simp only [pow_zero, one_mul, norm_pow] at h
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
  intro p
  simp only [lambertTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast]
  have hh : (1 : ℝ) ≤ (p.1.val * p.2.val : ℕ) := by exact_mod_cast (mul_pos p.1.pos p.2.pos)
  exact div_le_self (by positivity) hh

private theorem lambert_inner (z : ℂ) (hz : ‖z‖ < 1) (j : ℕ+) :
    (∑' m : ℕ+, lambertTerm z (j,m)) = Complex.log (1 + z ^ j.val) / j.val := by
  have hzj : ‖z ^ j.val‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz j.ne_zero
  have hs := (Complex.hasSum_taylorSeries_log hzj).mul_right (j.val : ℂ)⁻¹
  let u (m : ℕ) : ℂ := (-1 : ℂ) ^ (m + 1) * (z ^ j.val) ^ m / m * (j.val : ℂ)⁻¹
  have hu : ∑' m : ℕ+, u m.val = ∑' m : ℕ, u m := by
    have h' := tsum_zero_pnat_eq_tsum_nat (f := u) hs.summable
    simpa [u] using h'
  calc
    _ = ∑' m : ℕ+, u m.val := tsum_congr fun m => by simp only [lambertTerm,u,Nat.cast_mul,pow_mul]; ring
    _ = _ := hu.trans (by simpa [u, div_eq_mul_inv] using hs.tsum_eq)

theorem logarithm_lambert_series {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' j : ℕ+, Complex.log (1 + z ^ j.val) / j.val) =
    ∑' n : ℕ+, (b n.val : ℂ) * z ^ n.val / n.val := by
  have hs := summable_lambertTerm hz
  have ht := sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  calc
    _ = ∑' j : ℕ+, ∑' m : ℕ+, lambertTerm z (j,m) := tsum_congr fun j => (lambert_inner z hz j).symm
    _ = ∑' p : ℕ+ × ℕ+, lambertTerm z p := hs.tsum_prod.symm
    _ = ∑' p, lambertTerm z (sigmaAntidiagonalEquivProd p) := (sigmaAntidiagonalEquivProd.tsum_eq _).symm
    _ = ∑' n : ℕ+, ∑' p : Nat.divisorsAntidiagonal n.val, lambertTerm z (divisorsAntidiagonalFactors n p) := ht.tsum_sigma
    _ = _ := by
      apply tsum_congr
      intro n
      rw [tsum_fintype, Finset.univ_eq_attach]
      change ∑ p ∈ n.val.divisorsAntidiagonal.attach,
        ((-1 : ℂ) ^ (p.val.2 + 1) * z ^ (p.val.1*p.val.2) / ((p.val.1*p.val.2 : ℕ) : ℂ)) = _
      rw [n.val.divisorsAntidiagonal.sum_attach (fun p : ℕ × ℕ =>
        (-1 : ℂ) ^ (p.2+1) * z ^ (p.1*p.2) / ((p.1*p.2 : ℕ) : ℂ))]
      rw [Nat.sum_divisorsAntidiagonal' (fun i j => (-1 : ℂ) ^ (j+1) * z ^ (i*j) / ((i*j : ℕ) : ℂ))]
      rw [b_eq_sum_sign, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]


/-- The logarithmic coefficient series, with ordinary natural indexing. -/
theorem logarithm_lambert_series_succ {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' j : ℕ, Complex.log (1 + z ^ (j+1)) / ((j+1:ℕ):ℂ)) =
      ∑' n : ℕ, (b (n+1) : ℂ) * z ^ (n+1) / ((n+1:ℕ):ℂ) := by
  rw [← tsum_pnat_eq_tsum_succ (f := fun j : ℕ => Complex.log (1 + z ^ j) / (j : ℂ)),
    ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (b n : ℂ) * z ^ n / (n : ℂ))]
  exact logarithm_lambert_series hz

theorem summable_logarithm_factors {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ+ => Complex.log (1 + z ^ j.val) / j.val) :=
  (summable_lambertTerm hz).prod.congr (lambert_inner z hz)

/-- The product of principal branches equals the exponential of the series formed from b. -/
theorem hasProd_euler_product {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun j : ℕ+ => (1 + z ^ j.val) ^ (j.val : ℂ)⁻¹)
      (Complex.exp (∑' n : ℕ+, (b n.val : ℂ) * z ^ n.val / n.val)) := by
  rw [← logarithm_lambert_series hz]
  have hp := (summable_logarithm_factors hz).hasSum.cexp
  refine hp.congr_fun ?_
  intro j
  have hj : ‖z ^ j.val‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz j.ne_zero
  have hne : 1 + z ^ j.val ≠ 0 := by
    intro h
    have h' : z ^ j.val = -1 := by linear_combination h
    simp [h'] at hj
  simp [Complex.cpow_def_of_ne_zero hne, div_eq_mul_inv]

end A168243
end

/-! ## Model -/
section


open Filter Finset
open scoped Topology

namespace A168243

/-- Coefficients of the generalized binomial series (1-z)^{-r}. -/
noncomputable def binomialModel (r : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ range n, (r + j)) / n.factorial


/-- The scaled Taylor coefficients used below are precisely those of the real analytic model. -/
theorem binomialModel_coeff (r : ℝ) (n : ℕ) :
    iteratedDeriv n (fun z : ℝ => (1-z) ^ (-r)) 0 / n.factorial = binomialModel r n := by
  have hd : ∀ k : ℕ, ∀ x : ℝ, x < 1 →
      iteratedDeriv k (fun z : ℝ => (1-z) ^ (-r)) x =
      (∏ j ∈ range k, (r + (j : ℝ))) * (1-x) ^ (-r - (k : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      have heq : iteratedDeriv k (fun z : ℝ => (1-z) ^ (-r)) =ᶠ[𝓝 x]
          (fun z => (∏ j ∈ range k, (r + (j : ℝ))) * (1-z) ^ (-r - (k : ℝ))) :=
        (gt_mem_nhds hx).mono fun z hz => ih z hz
      have hbase : HasDerivAt (fun z : ℝ => 1-z) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hpow := hbase.rpow_const (p := -r-(k:ℝ)) (Or.inl (sub_pos.mpr hx).ne')
      rw [iteratedDeriv_succ, heq.deriv_eq, (hpow.const_mul (∏ j ∈ range k, (r + (j : ℝ)))).deriv,
        prod_range_succ, Nat.cast_succ]
      rw [show -r - ((k : ℝ) + 1) = -r - k - 1 by ring]
      ring
  simpa [binomialModel] using congrArg (fun y : ℝ => y / n.factorial) (hd n 0 (by norm_num))

/-- Euler's limit for Γ gives the normalized binomial-coefficient asymptotic. -/
theorem binomialModel_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => binomialModel r n * (n : ℝ) ^ (1 - r)) atTop (𝓝 (Real.Gamma r)⁻¹) := by
  have hG := (Real.GammaSeq_tendsto_Gamma r).inv₀ (Real.Gamma_pos_of_pos hr).ne'
  have hfac : Tendsto (fun n : ℕ => (1 + r / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 + r / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (C := r))
    simpa using h.inv₀ (by norm_num)
  refine (show Tendsto (fun n : ℕ => (Real.GammaSeq r n)⁻¹ * (1 + r / (n : ℝ))⁻¹) atTop
      (𝓝 (Real.Gamma r)⁻¹) by simpa using hG.mul hfac).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : (∏ j ∈ range n, (r + (j : ℝ))) ≠ 0 :=
    (prod_pos fun i _ => by positivity).ne'
  have hu : (n : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hnp _).ne'
  have hplus : (1 : ℝ) + r / n ≠ 0 := by positivity
  have hsum : r + (n : ℝ) ≠ 0 := by positivity
  rw [binomialModel, Real.GammaSeq, prod_range_succ, Real.rpow_sub hnp, Real.rpow_one]
  field_simp
  ring

/-- Complex Taylor coefficients of the analytic branch used in contour extraction. -/
theorem binomialModel_complex_coeff (r : ℝ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => (1-z) ^ (-(r : ℂ))) 0 / n.factorial = (binomialModel r n : ℂ) := by
  have hd : ∀ k : ℕ, ∀ x : ℂ, x.re < 1 →
      iteratedDeriv k (fun z : ℂ => (1-z) ^ (-(r : ℂ))) x =
      (∏ j ∈ range k, ((r : ℂ) + j)) * (1-x) ^ (-(r : ℂ) - k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      have heq : iteratedDeriv k (fun z : ℂ => (1-z) ^ (-(r : ℂ))) =ᶠ[𝓝 x]
          (fun z => (∏ j ∈ range k, ((r : ℂ) + j)) * (1-z) ^ (-(r : ℂ) - k)) :=
        ((Complex.continuous_re.tendsto x).eventually (gt_mem_nhds hx)).mono fun z hz => ih z hz
      have hbase : HasDerivAt (fun z : ℂ => 1-z) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hslit : 1 - x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
        (Or.inl (by simpa using sub_pos.mpr hx))
      have hpow := hbase.cpow_const (c := -(r : ℂ)-(k:ℂ)) hslit
      rw [iteratedDeriv_succ, heq.deriv_eq, (hpow.const_mul (∏ j ∈ range k, ((r : ℂ) + j))).deriv,
        prod_range_succ, Nat.cast_succ]
      rw [show -(r : ℂ) - ((k : ℂ) + 1) = -(r : ℂ) - k - 1 by ring]
      ring
  simpa [binomialModel] using congrArg (fun y : ℂ => y / n.factorial) (hd n 0 (by norm_num))

end A168243
end

/-! ## LTSDevelopment.CauchyDefinitions -/
section


/-!
# Cauchy arcs for the exact A168243 target

The integrals below are real parts of normalized Cauchy integrals. The two
arc estimates are independent. Their combination is unconditional once the
coefficient identity and these estimates are supplied.
-/

open Asymptotics Filter A168243 A168243.ArcErrors
open scoped Topology Interval

noncomputable section

namespace A168243.SeriesArc


/-- Radial multiplier in front of the binomial model. -/
def amplitude : ℝ :=
  Real.exp (∫ x : ℝ in Set.Ioi 0, (Real.log (1 + Real.exp (-x)) - (Real.log 2) * Real.exp (-x)) / x)

def modelCoeff (n : ℕ) : ℝ := amplitude * binomialModel (Real.log 2) n

/-- Sum of the convergent coefficient series on the open unit disc. -/
def productValue (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((OMA.S_oeis_a168243.c k : ℚ) : ℂ) * z ^ k

/-- Normalized Cauchy integrand for the difference of product and model.
For every positive n, r = exp(-1/n) gives r^(-n) = e. -/
def kernel (n : ℕ) (θ : ℝ) : ℂ :=
  let r := Real.exp (-1 / (n : ℝ))
  let z := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  Complex.exp (-((n : ℂ) * θ * Complex.I)) *
    (productValue z - (amplitude : ℂ) * (1 - z) ^ (-((Real.log 2) : ℂ)))

def arc (n : ℕ) (a b : ℝ) : ℝ :=
  Real.exp 1 / (2 * Real.pi) * (∫ θ in a..b, kernel n θ).re

def central (n : ℕ) : ℝ := arc n (-width n) (width n)

def outer (n : ℕ) : ℝ :=
  arc n (-Real.pi) (-width n) + arc n (width n) Real.pi

end A168243.SeriesArc


end
end

/-! ## AnalyticProduct -/
section


/-! The analytic generating function of the recurrence on the open unit disc. -/
noncomputable section
open Finset Filter OMA.S_oeis_a168243
open scoped Topology
namespace A168243.SeriesArc

private def factorTerm (z : ℂ) (k : ℕ) := (b (k+1) : ℂ) * z^k
private def coeffTerm (z : ℂ) (k : ℕ) := (c k : ℂ) * z^k

private theorem coeffNorm {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k => ‖coeffTerm z k‖) := by
  simpa [coeffTerm, norm_pow] using coeff_summable_inside ‖z‖ (norm_nonneg _) hz

private theorem factorNorm {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k => ‖factorTerm z k‖) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖z‖) (by simpa using hz)
  have h0 := summable_geometric_of_lt_one (norm_nonneg z) hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h1.add h0)
  intro k
  simp only [factorTerm, norm_mul, norm_pow, Complex.norm_intCast, pow_one]
  simpa only [Nat.cast_add_one, add_mul, one_mul] using
    mul_le_mul_of_nonneg_right (abs_divisor_difference_le (k+1)) (pow_nonneg (norm_nonneg z) k)

private theorem coeff_convolution (z : ℂ) (n : ℕ) :
    (∑ k ∈ range (n+1), factorTerm z k * coeffTerm z (n-k)) =
      ((c (n+1) : ℂ) * ((n+1:ℕ):ℂ)) * z^n := by
  have hrec : (c (n+1) : ℂ) * ((n+1:ℕ):ℂ) =
      ∑ k : Fin (n+1), (b (k+1) : ℂ) * (c (n-k) : ℂ) := by
    rw [c]
    push_cast
    field_simp
  rw [hrec, Finset.sum_mul, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.val + (n-k.val) = n := by have := k.isLt; omega
  dsimp [factorTerm, coeffTerm]
  calc
    _ = ((b (k.val+1):ℂ) * (c (n-k.val):ℂ)) * (z^k.val * z^(n-k.val)) := by ring
    _ = _ := by rw [← pow_add, hk]

/-- Differentiate a power series having no constant term at any interior point. -/
private theorem deriv_tail (a : ℕ → ℂ)
    (ha : ∀ s : ℝ, 0 < s → s < 1 →
      Summable (fun k : ℕ => ‖a k * ((k+1:ℕ):ℂ)‖ * s^k))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun y : ℂ => ∑' k : ℕ, a k * y^(k+1))
      (∑' k : ℕ, (a k * ((k+1:ℕ):ℂ)) * z^k) z := by
  obtain ⟨s,hs,hs1⟩ := exists_between hz
  have hs0 := (norm_nonneg z).trans_lt hs
  apply hasDerivAt_tsum_of_isPreconnected (ha s hs0 hs1)
    (g := fun n (y : ℂ) => a n * y^(n+1))
    (g' := fun n (y : ℂ) => (a n * ((n+1:ℕ):ℂ)) * y^n) (y₀ := 0) (y := z)
    (t := Metric.ball (0:ℂ) s) Metric.isOpen_ball (convex_ball _ _).isPreconnected
  · intro n y _
    simpa only [Nat.add_sub_cancel, mul_assoc] using
      (hasDerivAt_pow (n+1) y).const_mul (a n)
  · intro n y hy
    have hys : ‖y‖ < s := by simpa using hy
    rw [norm_mul, norm_pow]
    gcongr
  · exact Metric.mem_ball_self hs0
  · simp
  · simpa using hs

private def logValue (z : ℂ) := ∑' k : ℕ, ((b (k+1) : ℂ) / ((k+1:ℕ):ℂ)) * z^(k+1)
private def coeffValue (z : ℂ) := 1 + ∑' k : ℕ, (c (k+1) : ℂ) * z^(k+1)

private theorem coeffValue_eq {z : ℂ} (hz : ‖z‖ < 1) : coeffValue z = productValue z := by
  simpa [coeffValue, productValue, coeffTerm, c] using (coeffNorm hz).of_norm.tsum_eq_zero_add.symm

private theorem logValue_deriv {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt logValue (∑' k, factorTerm z k) z := by
  unfold logValue
  have hfac (k : ℕ) : ((b (k+1):ℂ) / ((k+1:ℕ):ℂ)) * ((k+1:ℕ):ℂ) = (b (k+1):ℂ) :=
    div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)
  simpa only [hfac, factorTerm] using deriv_tail (fun k => (b (k+1):ℂ) / ((k+1:ℕ):ℂ))
    (fun s hs hs1 => by
      simpa only [hfac, factorTerm, norm_mul, norm_pow, Complex.norm_of_nonneg hs.le]
        using factorNorm (z := (s:ℂ)) (by rw [Complex.norm_of_nonneg hs.le]; exact hs1)) hz

private theorem coeffValue_deriv {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt coeffValue ((∑' k, factorTerm z k) * coeffValue z) z := by
  have hs (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
      Summable (fun k : ℕ => ‖(c (k+1) : ℂ) * ((k+1:ℕ):ℂ)‖ * s^k) := by
    have hsc : ‖(s:ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hs0.le]; exact hs1
    have h := summable_norm_sum_mul_range_of_summable_norm (factorNorm hsc) (coeffNorm hsc)
    simpa only [coeff_convolution, norm_mul, norm_pow, Complex.norm_of_nonneg hs0.le] using h
  have hconv := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (factorNorm hz) (coeffNorm hz)
  rw [coeffValue_eq hz]
  change HasDerivAt _ ((∑' k, factorTerm z k) * ∑' k, coeffTerm z k) z
  rw [hconv]
  simp only [coeff_convolution]
  exact (deriv_tail (fun k => (c (k+1):ℂ)) hs hz).const_add 1

/-- The logarithmic differential equation of the coefficient series holds throughout the disc. -/
theorem productValue_hasDerivAt {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt productValue ((∑' k : ℕ, (b (k+1) : ℂ) * z^k) * productValue z) z := by
  rw [← coeffValue_eq hz]
  apply (coeffValue_deriv hz).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  exact (coeffValue_eq hw).symm

/-- The recurrence times the exponential integrating factor is constant in the disc. -/
theorem productValue_eq_exp_logarithm {z : ℂ} (hz : ‖z‖ < 1) :
    productValue z = Complex.exp (∑' n : ℕ, (b (n+1):ℂ) * z^(n+1) / ((n+1:ℕ):ℂ)) := by
  let f (y : ℂ) := coeffValue y * Complex.exp (-logValue y)
  have hd (y : ℂ) (hy : y ∈ Metric.ball (0:ℂ) 1) : HasDerivAt f 0 y := by
    have hys : ‖y‖ < 1 := by simpa using hy
    have h := (coeffValue_deriv hys).mul ((logValue_deriv hys).neg.cexp)
    change HasDerivAt (fun u => coeffValue u * Complex.exp (-logValue u)) 0 y
    convert h using 1 <;> first | rfl | (dsimp only [Pi.neg_apply, Pi.mul_apply]; ring)
  have h0 : f 0 = 1 := by simp [f, coeffValue, logValue]
  have he := Metric.isOpen_ball.is_const_of_deriv_eq_zero (𝕜 := ℂ)
    (convex_ball (0:ℂ) 1).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv)
    (show z ∈ Metric.ball (0:ℂ) 1 by simpa using hz)
    (Metric.mem_ball_self (by norm_num : (0:ℝ)<1))
  rw [h0] at he
  change coeffValue z * Complex.exp (-logValue z) = 1 at he
  rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _), coeffValue_eq hz] at he
  apply he.trans
  congr 1
  apply tsum_congr
  intro n
  ring

theorem productValue_eq_tprod {z : ℂ} (hz : ‖z‖ < 1) :
    productValue z = ∏' j : ℕ+, (1 + z^j.val) ^ (j.val:ℂ)⁻¹ := by
  rw [(hasProd_euler_product hz).tprod_eq, productValue_eq_exp_logarithm hz,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (b n:ℂ) * z^n / (n:ℂ))]

end A168243.SeriesArc

end
end

/-! ## CentralArcProduct -/
section


open Set Filter MeasureTheory
open scoped Topology Interval
namespace A168243.CentralArc

/-- The integral along a right ray, with the complex line element. -/
noncomputable def rayConstant (w : ℂ) : ℂ :=
  w * ∫ x : ℝ in Ioi 0, regularizedKernel ((x:ℂ)*w)

/-- Logarithm of the positive radial amplitude, expressed as a convergent real integral. -/
noncomputable def radialLogAmplitude : ℝ :=
  ∫ x : ℝ in Ioi 0, (Real.log (1 + Real.exp (-x)) - Real.log 2 * Real.exp (-x)) / x

theorem rayConstant_one : rayConstant 1 = (radialLogAmplitude : ℂ) := by
  rw [rayConstant, one_mul, radialLogAmplitude, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (Set.mem_Ioi.mp hx).ne'
  rw [mul_one, regularizedKernel_eq hx0, remainderKernel, logFactor, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_log (by positivity : 0 ≤ 1+Real.exp (-x)),
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]

theorem rayConstant_one_exp : Complex.exp (rayConstant 1) = (Real.exp radialLogAmplitude : ℂ) := by
  rw [rayConstant_one, Complex.ofReal_exp]

/-- Uniform relative-error expansion of the actual recurrence generating series
at e^(-hw), with an explicit mesh error and the integral along the ray w. -/
theorem product_factorization :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℂ), 0 < w.re → ‖w‖ = 1 → ∀ (h : ℝ), 0 < h →
    let z := Complex.exp (-((h:ℂ)*w))
    let M := Complex.exp (rayConstant w) * (1 - z) ^ (-(Real.log 2 : ℂ))
    ∃ E : ℂ, ‖E‖ ≤ h * (C + 4 / w.re) ∧
      A168243.SeriesArc.productValue z = M * Complex.exp E := by
  obtain ⟨C,hC,hm⟩ := regularizedKernel_mesh_error
  refine ⟨C,hC,?_⟩
  intro w hw hw1 h hh
  let t := (h:ℂ)*w
  let z := Complex.exp (-t)
  let I := ∫ x : ℝ in Ioi 0, regularizedKernel ((x:ℂ)*w)
  let S := ∑' k : ℕ, regularizedKernel (((((k+1:ℕ):ℝ)*h):ℝ) * w)
  let E := t*S - w*I
  let M := Complex.exp (rayConstant w) * (1 - z) ^ (-(Real.log 2 : ℂ))
  change ∃ E : ℂ, ‖E‖ ≤ h*(C+4/w.re) ∧ A168243.SeriesArc.productValue z = M * Complex.exp E
  have ht : 0 < t.re := by simpa [t,Complex.mul_re] using mul_pos hh hw
  have hz : ‖z‖ < 1 := by
    dsimp [z]; rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr ht
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (by intro H; simp [← H] at hz)
  have hE : ‖E‖ ≤ h*(C+4/w.re) := by
    have heq : E = w*(h • S-I) := by dsimp [E,t]; ring
    rw [heq,norm_mul,hw1,one_mul]
    exact hm w hw hw1 h hh
  have hM : A168243.SeriesArc.productValue z = M*Complex.exp E := by
    rw [A168243.SeriesArc.productValue_eq_exp_logarithm hz, ← A168243.logarithm_lambert_series_succ hz]
    have H := logarithmic_sum_decomposition hw hw1 hh
    change (∑' k : ℕ, Complex.log (1+z^(k+1)) / ((k+1:ℕ):ℂ)) =
      -(Real.log 2 : ℂ) * Complex.log (1-z) + t*S at H
    rw [H]
    dsimp only [M,rayConstant,E,I]
    rw [Complex.cpow_def_of_ne_zero hz1, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  exact ⟨E,hE,hM⟩

/-- Logarithmic error for an arbitrary right half-plane parameter t. -/
theorem product_factorization_at :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℂ, 0 < t.re →
    ∃ E : ℂ, ‖E‖ ≤ B * (t.re)⁻¹ * ‖t‖^2 ∧
      A168243.SeriesArc.productValue (Complex.exp (-t)) =
      (Complex.exp (rayConstant ((‖t‖ : ℂ)⁻¹*t)) *
       (1 - Complex.exp (-t)) ^ (-(Real.log 2 : ℂ))) * Complex.exp E := by
  obtain ⟨C,hC,H⟩ := product_factorization
  refine ⟨C+4, by linarith, ?_⟩
  intro t ht
  have ht0 : t ≠ 0 := by intro hh; simp [hh] at ht
  have hr : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  let w := (‖t‖ : ℂ)⁻¹*t
  have hr' : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : (‖t‖ : ℂ)*w = t := by dsimp [w]; rw [← mul_assoc, mul_inv_cancel₀ hr', one_mul]
  have hwre : w.re = ‖t‖⁻¹ * t.re := by simp [w, ← Complex.ofReal_inv, Complex.mul_re]
  have hwpos : 0 < w.re := hwre ▸ mul_pos (inv_pos.mpr hr) ht
  have hwn : ‖w‖ = 1 := by
    simp [w,ht0]
  obtain ⟨E,hE,hF⟩ := H w hwpos hwn ‖t‖ hr
  rw [hs] at hF
  refine ⟨E,hE.trans ?_,hF⟩
  rw [hwre]
  have hre : t.re ≤ ‖t‖ := Complex.re_le_norm t
  field_simp [hr.ne', ht.ne']
  nlinarith [mul_nonneg (mul_nonneg hC hr.le) (sub_nonneg.mpr hre)]


end A168243.CentralArc
end

/-! ## KernelRotation -/
section


open Complex Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace A168243.CentralArc

/-- Rotation identifies every rightward ray constant with the real logarithm
of the positive radial amplitude. -/
theorem rayConstant_eq_radialLogAmplitude {w : ℂ} (hwr : 0 < w.re) (hw : ‖w‖ = 1) :
    rayConstant w = (radialLogAmplitude : ℂ) := by
  rw [← rayConstant_one]
  unfold rayConstant
  rw [mul_comm w,one_mul]
  simp only [mul_one]
  apply ContourRotation.rotate zero_lt_one regularizedKernel_region
    (fun _ h => regularizedKernel_tail h) hwr (regularizedKernel_integrable hwr hw)
  simpa using regularizedKernel_integrable (w := 1) (by simp) (by simp)

/-- Right half-plane factorization of the actual recurrence generating series,
uniform in the angle, with a common real amplitude. -/
theorem product_factorization_radial :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℂ, 0 < t.re →
    ∃ E : ℂ, ‖E‖ ≤ B * (t.re)⁻¹ * ‖t‖^2 ∧
      A168243.SeriesArc.productValue (Complex.exp (-t)) =
      ((Real.exp radialLogAmplitude : ℂ) *
       (1 - Complex.exp (-t)) ^ (-(Real.log 2 : ℂ))) * Complex.exp E := by
  obtain ⟨B,hB,H⟩ := product_factorization_at
  refine ⟨B,hB,?_⟩
  intro t ht
  obtain ⟨E,hE,hF⟩ := H t ht
  refine ⟨E,hE,?_⟩
  have ht0 : t ≠ 0 := by intro hz; simp [hz] at ht
  have hr : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  let w := (‖t‖ : ℂ)⁻¹*t
  have hwpos : 0 < w.re := by
    simpa [w, ← Complex.ofReal_inv, Complex.mul_re] using mul_pos (inv_pos.mpr hr) ht
  have hwn : ‖w‖ = 1 := by
    simp [w, ht0]
  rw [rayConstant_eq_radialLogAmplitude hwpos hwn, ← Complex.ofReal_exp] at hF
  exact hF

/-- The exact model and uniform error in the usual Cauchy-circle coordinates. -/
theorem circle_major_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ θ : ℝ,
      let t : ℂ := ((1/(n:ℝ):ℝ):ℂ) - (θ:ℂ)*Complex.I
      let z := ((Real.exp (-1 / (n:ℝ))) : ℂ) * Complex.exp ((θ:ℂ)*Complex.I)
      ∃ E : ℂ, ‖E‖ ≤ C * (n:ℝ) * ‖t‖^2 ∧
        A168243.SeriesArc.productValue z = (Real.exp radialLogAmplitude : ℂ) *
         (1-z) ^ (-(Real.log 2 : ℂ)) * Complex.exp E := by
  obtain ⟨C,hC,H⟩ := product_factorization_radial
  refine ⟨C,hC,?_⟩
  intro n hn θ t z
  have hr : t.re = 1/(n:ℝ) := by simp [t,Complex.mul_re]
  have hp : 0 < t.re := hr ▸ (by positivity)
  have hz : Complex.exp (-t) = z := by
    dsimp [t,z]
    rw [neg_sub,sub_eq_neg_add,Complex.exp_add,← Complex.ofReal_neg,← Complex.ofReal_exp]
    simp only [neg_div]
  obtain ⟨E,hE,hF⟩ := H t hp
  exact ⟨E,by simpa [hr] using hE,hz ▸ hF⟩

end A168243.CentralArc
end
end

/-! ## LTSDevelopment.MinorArcParts -/
section


/-! Angular integration by parts on the two outer arcs. -/

open MeasureTheory A168243.ArcErrors OMA.S_oeis_a168243
open scoped Real Topology NNReal ENNReal

noncomputable section
namespace A168243.SeriesArc

theorem analyticAt_productValue {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ productValue z := by
  obtain ⟨s, hzs, hs⟩ := exists_between hz
  let s' : ℝ≥0 := ⟨s, (norm_nonneg z).trans hzs.le⟩
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (c k : ℂ))
  have hrad : (s' : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable (r := s')
    simp only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_ratCast]
    change Summable (fun k : ℕ => |(c k : ℝ)| * s ^ k)
    exact coeff_summable_inside _ s'.property hs
  have hzr : z ∈ Metric.eball 0 p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    apply lt_of_lt_of_le _ hrad
    exact_mod_cast hzs
  have hp : p.sum = productValue := by
    funext x
    simpa only [FormalMultilinearSeries.ofScalarsSum, p, productValue, smul_eq_mul] using
      FormalMultilinearSeries.ofScalars_sum_eq (fun k => (c k : ℂ)) x
  rw [← hp]
  exact p.analyticOnNhd z hzr

/-- The coefficient radius and parameterized circle. -/
def circlePoint (n : ℕ) (θ : ℝ) : ℂ :=
  (Real.exp (-1 / (n : ℝ)) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

def angularDifference (n : ℕ) (θ : ℝ) : ℂ :=
  productValue (circlePoint n θ) - (amplitude : ℂ) *
    (1 - circlePoint n θ) ^ (-((Real.log 2 : ℝ) : ℂ))

/-- The angular difference is continuously differentiable on the extraction circle. -/
theorem contDiff_angularDifference (n : ℕ) (hn : 0 < n) :
    ContDiff ℝ 1 (angularDifference n) := by
  have hnorm (θ : ℝ) : ‖circlePoint n θ‖ < 1 := by
    have h := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
      (by exact_mod_cast hn : (0 : ℝ) < n))
    simpa only [circlePoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  rw [contDiff_iff_contDiffAt]
  intro θ
  have hcircle : ContDiffAt ℝ 1 (circlePoint n) θ :=
    contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).cexp)
  have hmodel : AnalyticAt ℂ (fun x : ℂ => (1-x) ^ (-((Real.log 2 : ℝ) : ℂ))) (circlePoint n θ) := by
    apply (analyticAt_const.sub analyticAt_id).cpow analyticAt_const
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (by simpa using sub_pos.mpr ((Complex.re_le_norm _).trans_lt (hnorm θ)))
  exact (((analyticAt_productValue (hnorm θ)).contDiffAt.restrict_scalars ℝ).comp θ hcircle).sub
    (contDiffAt_const.mul ((hmodel.contDiffAt.restrict_scalars ℝ).comp θ hcircle))

/-- Complex exponential carrying the negative frequency in a Cauchy integral. -/
def angularPhase (n : ℕ) (θ : ℝ) : ℂ := Complex.exp ((-(n : ℂ) * Complex.I) * θ)

private theorem phase_deriv (n : ℕ) (θ : ℝ) :
    HasDerivAt (angularPhase n) ((-(n : ℂ) * Complex.I) * angularPhase n θ) θ := by
  unfold angularPhase
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_comm (Complex.exp _) _] using
    ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-(n : ℂ) * Complex.I)).cexp

private theorem integration_by_parts (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    (∫ θ in a..b, kernel n θ) =
      ((angularPhase n b * angularDifference n b - angularPhase n a * angularDifference n a) -
        ∫ θ in a..b, angularPhase n θ * deriv (angularDifference n) θ) /
          (-(n : ℂ) * Complex.I) := by
  let u := angularDifference n
  let w := angularPhase n
  let m := -(n : ℂ) * Complex.I
  have hm : m ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn.ne')) Complex.I_ne_zero
  have hu := contDiff_angularDifference n hn
  have hw : Continuous w := by unfold w angularPhase; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (v := w) (u' := deriv u) (v' := fun θ => m * w θ)
    (fun θ _ => (hu.differentiable (by norm_num) θ).hasDerivAt)
    (fun θ _ => phase_deriv n θ)
    ((hu.continuous_deriv (by norm_num)).intervalIntegrable a b)
    ((continuous_const.mul hw).intervalIntegrable a b)
  have hident (θ : ℝ) : kernel n θ = u θ * w θ := by
    dsimp [u, w, kernel, angularPhase, angularDifference, circlePoint]
    rw [mul_comm, show -(n : ℂ) * Complex.I * θ = -((n : ℂ) * θ * Complex.I) by ring]
  simp_rw [hident]
  apply (eq_div_iff hm).mpr
  calc
    _ = ∫ θ in a..b, u θ * (m * w θ) := by
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      ring
    _ = _ := by
      simpa only [u, w, mul_comm] using h

/-- The only surviving boundary evaluations of the two outer arcs, both at
the interfaces with the central arc. -/
def boundaryPart (n : ℕ) : ℝ :=
  Real.exp 1 / (2 * Real.pi) *
    (((angularPhase n (-width n) * angularDifference n (-width n) -
      angularPhase n (width n) * angularDifference n (width n)) /
        (-(n : ℂ) * Complex.I)).re)

/-- The normalized differentiated integral from the two outer arcs. -/
def derivativePart (n : ℕ) : ℝ :=
  let f (θ : ℝ) := angularPhase n θ * deriv (angularDifference n) θ
  let J := (∫ θ in -Real.pi..-width n, f θ) + (∫ θ in width n..Real.pi, f θ)
  show ℝ from -(Real.exp 1 / (2 * Real.pi)) * (J / (-(n : ℂ) * Complex.I)).re

theorem outer_parts (n : ℕ) (hn : 0 < n) :
    outer n = boundaryPart n + derivativePart n := by
  have hp : angularPhase n (-Real.pi) = angularPhase n Real.pi := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨(n : ℤ), ?_⟩
    push_cast
    ring
  have hz : circlePoint n (-Real.pi) = circlePoint n Real.pi := by
    simp only [circlePoint, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]
  have hd : angularDifference n (-Real.pi) = angularDifference n Real.pi := by
    simp only [angularDifference, hz]
  unfold outer arc boundaryPart derivativePart
  dsimp only
  rw [integration_by_parts n hn, integration_by_parts n hn, hp, hd]
  simp only [sub_div, add_div, Complex.sub_re, Complex.add_re]
  ring

end A168243.SeriesArc

end
end

/-! ## MajorMain -/
section


open Filter Asymptotics A168243.ArcErrors
open scoped Topology Interval

namespace A168243.SeriesArc

private theorem time_to_circle (n : ℕ) (θ : ℝ) :
    Complex.exp (-(MajorTransfer.time n θ)) = circlePoint n θ := by
  unfold MajorTransfer.time circlePoint
  rw [neg_sub,sub_eq_add_neg,add_comm,Complex.exp_add]
  push_cast
  congr 2
  ring

/-- The actual central arc in the recurrence problem obeys the required bound. -/
theorem central_bound :
    central =O[atTop] fun n => scale 1 n * width n ^ (3 - Real.log 2) := by
  obtain ⟨B,hB,h⟩ := A168243.CentralArc.product_factorization_radial
  have ht := MajorTransfer.from_log_error (A:=Real.exp A168243.CentralArc.radialLogAmplitude)
    (Real.exp_pos _).le hB h
  change (fun n : ℕ => Real.exp 1/(2*Real.pi) * (∫ θ in -(width n)..width n, kernel n θ).re) =O[atTop] _
  simpa only [time_to_circle, central, arc, kernel, circlePoint, amplitude,
    A168243.CentralArc.radialLogAmplitude, neg_mul] using ht

/-- The endpoint values used in the integration by parts on the outer arc. -/
theorem endpoint_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖angularDifference n (-(width n))‖ + ‖angularDifference n (width n)‖ ≤
        C * (width n)^(-(Real.log 2)) := by
  obtain ⟨B,hB,h⟩ := A168243.CentralArc.product_factorization_radial
  obtain ⟨D,hD,hpw⟩ := MajorTransfer.pointwise_from_log_error
    (A:=Real.exp A168243.CentralArc.radialLogAmplitude) (Real.exp_pos _).le hB h
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [hpw,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn1
  have hx : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hw : 0 < width n := Real.rpow_pos_of_pos hx _
  have hle : -(width n) ≤ width n := by linarith
  have hh (θ : ℝ) (hθ : θ ∈ Set.Icc (-(width n)) (width n)) :
      ‖angularDifference n θ‖ ≤ D * (n:ℝ) * (width n)^(2-Real.log 2) := by
    simpa only [angularDifference, time_to_circle, amplitude, A168243.CentralArc.radialLogAmplitude] using hn θ hθ
  have hl := hh _ ⟨le_rfl,hle⟩
  have hr := hh _ ⟨hle,le_rfl⟩
  have hW : (n:ℝ)*(width n)^2 ≤ 1 := by
    rw [width,scale, ← Real.rpow_mul_natCast hx.le]
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
  have hex : (width n)^(2-Real.log 2) = (width n)^2*(width n)^(-(Real.log 2)) := by
    rw [sub_eq_add_neg,Real.rpow_add hw,Real.rpow_two]
  calc
    _ ≤ 2*(D*(n:ℝ)*(width n)^(2-Real.log 2)) := by linarith only [hl,hr]
    _ = (2*D)*(width n)^(-(Real.log 2))*((n:ℝ)*(width n)^2) := by rw [hex]; ring
    _ ≤ _ := by
      have hcoef : 0 ≤ (2*D)*(width n)^(-(Real.log 2)) := by positivity
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hW hcoef)

end A168243.SeriesArc

end

/-! ## LTSDevelopment.FourierExtraction -/
section


/-! Fourier extraction for an absolutely convergent power series on a circle. -/
open MeasureTheory
open scoped Real

namespace A168243Proof

private noncomputable def wave (m : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * θ * Complex.I)

private theorem norm_wave (m : ℤ) (θ : ℝ) : ‖wave m θ‖ = 1 := by
  simpa [wave] using Complex.norm_exp_ofReal_mul_I ((m : ℝ) * θ)

private theorem integral_wave (m : ℤ) :
    (∫ θ in -Real.pi..Real.pi, wave m θ) = if m = 0 then (2 : ℂ) * Real.pi else 0 := by
  split_ifs with hm
  · subst m
    simp [wave, intervalIntegral.integral_const, Complex.real_smul]
    ring
  · let a : ℂ := (m : ℂ) * Complex.I
    have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have hperiod : Complex.exp (a * Real.pi) = Complex.exp (a * (-Real.pi : ℝ)) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨m, ?_⟩
      dsimp [a]
      push_cast
      ring
    have hw : wave m = fun θ : ℝ => Complex.exp (a * θ) := by
      funext θ
      unfold wave a
      congr 1
      ring
    rw [hw, integral_exp_mul_complex ha, hperiod, sub_self, zero_div]

/-- The Fourier integral over one full turn extracts the coefficient of index
`n` from an absolutely convergent power series on the circle of radius `r`. -/
theorem fourier_coefficient_integral (c : ℕ → ℂ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable fun k => ‖c k‖ * r ^ k) :
    (∫ θ in -Real.pi..Real.pi, Complex.exp (-(n : ℂ) * θ * Complex.I) *
      ∑' k, c k * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ k) =
      (2 : ℂ) * Real.pi * (r : ℂ) ^ n * c n := by
  let term (k : ℕ) (θ : ℝ) := (c k * (r : ℂ) ^ k) * wave ((k : ℤ) - n) θ
  have hnorm (k : ℕ) (θ : ℝ) : ‖term k θ‖ = ‖c k‖ * r ^ k := by
    simp [term, norm_pow, norm_wave, abs_of_nonneg hr]
  have hsum (θ : ℝ) : Summable (fun k => term k θ) := by
    apply Summable.of_norm
    simpa only [hnorm] using hs
  have hcomm : HasSum (fun k => ∫ θ in -Real.pi..Real.pi, term k θ)
      (∫ θ in -Real.pi..Real.pi, ∑' k, term k θ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => ‖c k‖ * r ^ k)
    · intro k
      apply Continuous.aestronglyMeasurable
      unfold term wave
      fun_prop
    · intro k
      exact Filter.Eventually.of_forall fun θ _ => (hnorm k θ).le
    · exact Filter.Eventually.of_forall fun _ _ => hs
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun θ _ => (hsum θ).hasSum
  have hterm (k : ℕ) (θ : ℝ) :
      Complex.exp (-(n : ℂ) * θ * Complex.I) *
        (c k * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ k) = term k θ := by
    unfold term wave
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    calc
      _ = (c k * (r : ℂ) ^ k) *
            (Complex.exp (-(n : ℂ) * θ * Complex.I) *
             Complex.exp ((k : ℂ) * (θ * Complex.I))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; ring
  have hint (k : ℕ) : (∫ θ in -Real.pi..Real.pi, term k θ) =
      if k = n then (2 : ℂ) * Real.pi * (r : ℂ) ^ n * c n else 0 := by
    unfold term
    rw [intervalIntegral.integral_const_mul, integral_wave]
    by_cases h : k = n
    · subst k
      simp
      ring
    · have hh : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [h, hh]
  calc
    _ = ∫ θ in -Real.pi..Real.pi, ∑' k, term k θ := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [← tsum_mul_left]
      exact tsum_congr fun k => hterm k θ
    _ = ∑' k, ∫ θ in -Real.pi..Real.pi, term k θ := hcomm.tsum_eq.symm
    _ = _ := by simp [hint]

/-- On the circle of radius `exp (−1/n)`, the reciprocal of the
usual extraction factor `2π rⁿ` is the constant `exp 1 / (2π)`. -/
theorem normalized_fourier_coefficient_integral (c : ℕ → ℂ) (n : ℕ) (hn : 0 < n)
    (hs : Summable fun k => ‖c k‖ * Real.exp (-1 / (n : ℝ)) ^ k) :
    (Real.exp 1 / (2 * Real.pi) : ℝ) *
      (∫ θ in -Real.pi..Real.pi, Complex.exp (-(n : ℂ) * θ * Complex.I) *
        ∑' k, c k * (((Real.exp (-1 / (n : ℝ)) : ℝ) : ℂ) *
          Complex.exp (θ * Complex.I)) ^ k) = c n := by
  rw [fourier_coefficient_integral c n (Real.exp_pos _).le hs]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : Real.exp (-1 / (n : ℝ)) ^ n = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [← Complex.ofReal_pow, hpow]
  have hreal : Real.exp 1 / (2 * Real.pi) * (2 * Real.pi * Real.exp (-1)) = 1 := by
    rw [Real.exp_neg]
    field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']
  have hc := congrArg Complex.ofReal hreal
  push_cast at hc
  push_cast
  linear_combination (c n) * hc

end A168243Proof


end

/-! ## ModelSeries -/
section


namespace A168243
theorem binomialModel_hasSum (r : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (binomialModel r n : ℂ) * z ^ n) ((1-z) ^ (-(r : ℂ))) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => (1-z) ^ (-(r : ℂ))) (Metric.ball 0 1) := by
    intro w hw
    have hw' : w.re < 1 := lt_of_le_of_lt (Complex.re_le_norm _) (by simpa using hw)
    have hslit : 1 - w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simpa using sub_pos.mpr hw'))
    exact (((hasDerivAt_id w).const_sub (1 : ℂ)).cpow_const hslit).differentiableAt.differentiableWithinAt
  have h := Complex.hasSum_taylorSeries_on_ball hdiff (z := z) (by simpa using hz)
  refine h.congr_fun fun n => ?_
  rw [← binomialModel_complex_coeff]
  simp only [smul_eq_mul, sub_zero, div_eq_mul_inv]
  ring

open scoped Interval
/-- Positivity makes the absolute convergence at positive real radii immediate. -/
theorem binomialModel_summable_norm (r : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    Summable (fun n : ℕ => ‖(binomialModel r n : ℂ)‖ * s ^ n) := by
  have hy : ‖(s : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] using hs'
  have h := (binomialModel_hasSum r hy).summable.norm
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] using h

theorem normalized_model_fourier_integral (r : ℝ) (n : ℕ) (hn : 0 < n) :
    (Real.exp 1 / (2 * Real.pi) : ℝ) *
      (∫ θ in -Real.pi..Real.pi, Complex.exp (-(n : ℂ) * θ * Complex.I) *
        (1 - (((Real.exp (-1 / (n : ℝ)) : ℝ) : ℂ) *
          Complex.exp (θ * Complex.I))) ^ (-(r : ℂ))) = (binomialModel r n : ℂ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.exp (-1 / (n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hn')
  have heq := A168243Proof.normalized_fourier_coefficient_integral (fun n => (binomialModel r n : ℂ))
    n hn (binomialModel_summable_norm r (Real.exp_pos _).le hs)
  conv_rhs => rw [← heq]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hz : ‖((Real.exp (-1 / (n : ℝ)) : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
    simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one] using hs
  exact congrArg (fun u : ℂ => Complex.exp (-(n : ℂ) * θ * Complex.I) * u) (binomialModel_hasSum r hz).tsum_eq.symm

end A168243
end

/-! ## LTSDevelopment.SeriesArcIdentity -/
section


/-! Cauchy extraction and subdivision on the circle of radius `exp (−1/n)`. -/

open Filter A168243.ArcErrors
open OMA.S_oeis_a168243
open scoped Topology Real

noncomputable section
namespace A168243.SeriesArc

private theorem split_at (n : ℕ) (hn : 0 < n)
    (hmodel :
      (Real.exp 1 / (2 * Real.pi) : ℝ) *
        (∫ θ in -Real.pi..Real.pi, Complex.exp (-(n : ℂ) * θ * Complex.I) *
          (1 - (Real.exp (-1 / (n : ℝ)) : ℂ) * Complex.exp (θ * Complex.I)) ^
            (-((Real.log 2 : ℝ) : ℂ))) = (binomialModel (Real.log 2) n : ℂ)) :
    (c n : ℝ) - modelCoeff n = central n + outer n := by
  let r := Real.exp (-1 / (n : ℝ))
  let z (θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  let phase (θ : ℝ) := Complex.exp (-(n : ℂ) * θ * Complex.I)
  let F (θ : ℝ) := phase θ * productValue (z θ)
  let G (θ : ℝ) := phase θ * (1-z θ) ^ (-((Real.log 2 : ℝ) : ℂ))
  let K : ℝ := Real.exp 1 / (2 * Real.pi)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hz (θ : ℝ) : ‖z θ‖ = r := by
    rw [show z θ = (r : ℂ) * Complex.exp (θ * Complex.I) from rfl, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hs : Summable (fun k => ‖(c k : ℂ)‖ * r ^ k) := by
    simpa only [Complex.norm_ratCast] using coeff_summable_inside r hr.le hr1
  have contz : Continuous z := by unfold z; fun_prop
  have contph : Continuous phase := by unfold phase; fun_prop
  have contF : Continuous F := by
    apply contph.mul
    unfold productValue
    apply continuous_tsum (fun k => continuous_const.mul (contz.pow k)) hs
    intro k θ
    simp [norm_pow, hz]
  have contG : Continuous G := by
    apply contph.mul
    refine (continuous_const.sub contz).cpow continuous_const ?_
    intro θ
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (by simpa using sub_pos.mpr ((Complex.re_le_norm (z θ)).trans_lt
      (by rw [hz]; exact hr1)))
  have hk (θ : ℝ) : kernel n θ = F θ - (amplitude : ℂ) * G θ := by
    dsimp [kernel, F, G, phase, r, z]
    rw [← neg_mul, ← neg_mul]
    ring
  have hka : kernel n = fun θ => F θ - (amplitude : ℂ) * G θ := funext hk
  have contK : Continuous (kernel n) := hka ▸ (contF.sub (continuous_const.mul contG))
  have hF : (K : ℂ) * (∫ θ in -Real.pi..Real.pi, F θ) = (c n : ℂ) :=
    A168243Proof.normalized_fourier_coefficient_integral (fun k => (c k : ℂ)) n hn hs
  have hG : (K : ℂ) * (∫ θ in -Real.pi..Real.pi, G θ) = (binomialModel (Real.log 2) n : ℂ) :=
    hmodel
  have hint : (K : ℂ) * (∫ θ in -Real.pi..Real.pi, kernel n θ) =
      (c n : ℂ) - (amplitude : ℂ) * (binomialModel (Real.log 2) n : ℂ) := by
    rw [hka]
    dsimp only
    have cg : Continuous (fun θ => (amplitude : ℂ) * G θ) := continuous_const.mul contG
    rw [intervalIntegral.integral_sub (contF.intervalIntegrable ..) (cg.intervalIntegrable ..),
      intervalIntegral.integral_const_mul]
    linear_combination hF - (amplitude : ℂ) * hG
  have hwhole : arc n (-Real.pi) Real.pi = (c n : ℝ) - modelCoeff n := by
    change K * _ = (c n : ℝ) - amplitude * _
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.ratCast_re] using congrArg Complex.re hint
  rw [← hwhole]
  unfold central outer arc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (contK.intervalIntegrable (-Real.pi) (-width n)) (contK.intervalIntegrable (-width n) (width n))
  have hfull := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (contK.intervalIntegrable (-Real.pi) (width n)) (contK.intervalIntegrable (width n) Real.pi)
  rw [← hfull, ← hsplit]
  simp only [Complex.add_re]
  ring

/-- For each positive index, the two outer arcs and the central arc give
the difference of the original coefficient and the singular model coefficient. -/
theorem coefficient_split (n : ℕ) (hn : 0 < n) :
    (c n : ℝ) - modelCoeff n = central n + outer n :=
  split_at n hn (normalized_model_fourier_integral (Real.log 2) n hn)

theorem split : (fun n : ℕ => (c n : ℝ)) - modelCoeff =ᶠ[atTop] central + outer := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact coefficient_split n hn

end A168243.SeriesArc

end
end

/-! ## LogScale -/
section


open Filter
open scoped Topology

namespace A168243

/-- A positive power-law leading constant implies the corresponding logarithmic equivalent. -/
theorem log_ratio_of_power_limit (a : ℕ → ℝ) {s B : ℝ} (hs : s ≠ 0) (hB : 0 < B)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ (-s)) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => Real.log (a n) / (s * Real.log n)) atTop (𝓝 1) := by
  have hl := (Real.continuousAt_log hB.ne').tendsto.comp h
  have hn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => Real.log (a n * (n : ℝ) ^ (-s)) / Real.log n / s)
      atTop (𝓝 0) := by
    simpa using (hl.div_atTop hn).div_const s
  have hlim : Tendsto (fun n : ℕ => 1 + Real.log (a n * (n : ℝ) ^ (-s)) / Real.log n / s)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add herr
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ), h.eventually (lt_mem_nhds hB)] with n hn' hp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn'
  have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
  have hlog : Real.log n ≠ 0 := (Real.log_pos hn1).ne'
  have hprod : a n * (n : ℝ) ^ (-s) ≠ 0 := ne_of_gt hp
  have ha := left_ne_zero_of_mul hprod
  rw [Real.log_mul ha (Real.rpow_pos_of_pos hn0 _).ne', Real.log_rpow hn0]
  field_simp
  ring

/-- The specialization to the logarithmic exponent in OEIS A168243. -/
theorem kotesovec_log_ratio (a : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ (1 - Real.log 2)) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => Real.log (a n) / ((Real.log 2 - 1) * Real.log n))
      atTop (𝓝 1) := by
  apply log_ratio_of_power_limit a _ hB
  · simpa only [neg_sub] using h
  · have h₂ := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    linarith

end A168243
end

/-! ## ArcReductionTwo -/
section


open Asymptotics Filter A168243 A168243.ArcErrors
open scoped Topology Interval
noncomputable section

namespace OMA.R_oeis_a168243_R1

open A168243.SeriesArc

/-- Uniform expansion near +1, integrated on the central arc. -/
def H1 : Prop :=
  central =O[atTop] fun n => scale 1 n * width n ^ (3 - (Real.log 2))

/-- Outer-arc integration by parts, split into the boundary term and the
derivative integral, each with its own asymptotic estimate. -/
def H2 : Prop := ∃ boundary derivative : ℕ → ℝ,
  outer =ᶠ[atTop] boundary + derivative ∧
  (boundary =O[atTop] fun n => scale (-1) n * width n ^ (-(Real.log 2))) ∧
  (derivative =O[atTop] fun n =>
    scale (-1 / 2 + 3 / 1000) n * width n ^ (1 / 2 - (Real.log 2) - 1 / 1000))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a168243.main := by
  intro h2 h3
  have h1 := A168243.SeriesArc.split
  obtain ⟨boundary, derivative, houter, hb, hd⟩ := h3
  have hsplit : ((fun n : ℕ => (OMA.S_oeis_a168243.c n : ℝ))) - modelCoeff =ᶠ[atTop] central + boundary + derivative := by
    filter_upwards [h1, houter] with n h₁ h₂
    simpa only [Pi.add_apply, add_assoc] using h₁.trans
      (congrArg (central n + ·) h₂)
  have he := coefficient_error_of_arc_bounds ((fun n : ℕ => (OMA.S_oeis_a168243.c n : ℝ))) modelCoeff central boundary derivative
    hsplit h2 hb hd
  have hr : 0 < (Real.log 2) := Real.log_pos (by norm_num)
  have hm : Tendsto (fun n : ℕ => modelCoeff n * scale (1 - (Real.log 2)) n)
      atTop (𝓝 (amplitude * (Real.Gamma (Real.log 2))⁻¹)) := by
    simpa only [modelCoeff, scale, mul_assoc] using
      (binomialModel_limit hr).const_mul amplitude
  exact kotesovec_log_ratio _ (mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.Gamma_pos_of_pos hr)))
    (normalized_limit_of_error _ _ he hm)


end OMA.R_oeis_a168243_R1

end
end

/-! ## DivisorGrowth -/
section


open Finset

namespace A168243

/-- The divisor count grows more slowly than every positive power. -/
theorem divisor_count_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  let a : ℝ := (2 : ℝ)^ε
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) hε
  let D := 1 + 1 / (a-1)
  have hden : 0 < a-1 := sub_pos.mpr ha
  have hD : 1 ≤ D := by dsimp [D]; linarith [one_div_pos.mpr hden]
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 : ℝ)^(1/ε))
  refine ⟨D^N, pow_pos (zero_lt_one.trans_le hD) _, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n; simp [Real.zero_rpow hε.ne']
  have small (k : ℕ) : (k:ℝ)+1 ≤ D * a^k := by
    have hb := one_add_mul_sub_le_pow (show -1 ≤ a by linarith) k
    have hone : 1 ≤ a^k := one_le_pow₀ ha.le
    dsimp [D]
    field_simp [hden.ne']
    nlinarith
  have large (p : ℕ) (hp : N ≤ p) : (2 : ℝ) ≤ (p : ℝ)^ε := by
    have hP : (2:ℝ)^(1/ε) ≤ (p:ℝ) := hN.le.trans (by exact_mod_cast hp)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) hP hε.le
    simpa [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), hε.ne'] using h
  let factor := fun p : ℕ => ((p:ℝ)^ε) ^ n.factorization p
  have hf (p : ℕ) : 0 ≤ factor p := pow_nonneg (Real.rpow_nonneg (by positivity) _) _
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ)+1) ≤ (if p < N then D else 1) * factor p := by
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hx : p < N
    · rw [if_pos hx]
      exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^ε) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _) (zero_le_one.trans hD))
    · rw [if_neg hx, one_mul]
      have h2 := one_add_mul_sub_le_pow (by norm_num : (-1:ℝ) ≤ 2) (n.factorization p)
      norm_num at h2
      exact (by linarith : (n.factorization p:ℝ)+1 ≤ (2:ℝ)^n.factorization p).trans
        (pow_le_pow_left₀ (by norm_num) (large p (by omega)) _)
  have hcard : (n.primeFactors.filter (· < N)).card ≤ N := by
    simpa using Finset.card_le_card (show n.primeFactors.filter (· < N) ⊆ Finset.range N from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have hextra : (∏ p ∈ n.primeFactors, (if p < N then D else 1)) ≤ D^N := by
    rw [← Finset.prod_filter]; simp only [Finset.prod_const]
    exact pow_le_pow_right₀ hD hcard
  have hprod : (∏ p ∈ n.primeFactors, factor p) = (n:ℝ)^ε := by
    have hid (p : ℕ) : factor p = ((p:ℝ)^n.factorization p)^ε := by
      dsimp [factor]
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm ε,
        Real.rpow_natCast_mul (by positivity)]
    simp_rw [hid]
    rw [Real.finsetProd_rpow _ _ (by intros; positivity)]
    have hh := congrArg (fun x : ℕ => (x:ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
    push_cast at hh
    rw [← hh]
  rw [Nat.card_divisors hn, Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < N then D else 1) * factor p := Finset.prod_le_prod (by intros; positivity) hlocal
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := by rw [hprod]; exact mul_le_mul_of_nonneg_right hextra (Real.rpow_nonneg (by positivity) _)

end A168243
end

/-! ## DerivativeEnergy -/
section


open Finset
open OMA.S_oeis_a168243

namespace A168243

private theorem abs_b (k : ℕ) : |(b k : ℝ)| ≤ (k.divisors.card : ℝ) := by
  have ho := Finset.card_filter_le k.divisors Odd
  have he := Finset.card_filter_le k.divisors Even
  rw [b, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ (k.divisors.filter Odd).card by positivity,
    show (0:ℝ) ≤ (k.divisors.filter Even).card by positivity,
    show ((k.divisors.filter Odd).card:ℝ) ≤ k.divisors.card by exact_mod_cast ho,
    show ((k.divisors.filter Even).card:ℝ) ≤ k.divisors.card by exact_mod_cast he]

private theorem pow_le_exp {a x : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) :
    x^a ≤ Real.exp x := by
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_one hx h ha).trans ((Real.one_le_exp_iff).2 hx)
  · calc
      _ ≤ x^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) ha1
      _ ≤ Real.exp x := by rw [Real.rpow_one]; linarith [Real.add_one_le_exp x]

/-- Squared divisor coefficients with the radial weight used in Parseval's identity. -/
theorem log_derivative_energy_bound {ε : ℝ} (hε : 0 < ε) (hε1 : 2*ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      (∑' k : ℕ, (b k : ℝ)^2 * Real.exp (-2*(k:ℝ)/n)) ≤ K * (n:ℝ)^(1+2*ε) := by
  obtain ⟨C,hC,hcoef⟩ := divisor_count_bound hε
  refine ⟨2*C^2, by positivity, ?_⟩
  intro n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let q := Real.exp (-1 / (n:ℝ))
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hn0)
  have hsum := (summable_geometric_of_lt_one hq.le hq1).mul_left (C^2*(n:ℝ)^(2*ε))
  have term (k : ℕ) : (b k:ℝ)^2 * Real.exp (-2*(k:ℝ)/n) ≤ C^2*(n:ℝ)^(2*ε) * q^k := by
    have hb := (abs_b k).trans (hcoef k)
    have hsquare := pow_le_pow_left₀ (abs_nonneg (b k:ℝ)) hb 2
    rw [sq_abs, mul_pow] at hsquare
    have hpp : ((k:ℝ)^ε)^ (2:ℕ) = (k:ℝ)^(2*ε) := by
      rw [← Real.rpow_mul_natCast (by positivity)]; norm_num; ring_nf
    rw [hpp] at hsquare
    let x : ℝ := k/n
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hpk : (k:ℝ)^(2*ε) = (n:ℝ)^(2*ε) * x^(2*ε) := by
      rw [← Real.mul_rpow (by positivity) hx]
      congr 1
      dsimp [x]; field_simp
    have hqk : q^k = Real.exp (-x) := by
      dsimp [q,x]
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp : Real.exp (-2*(k:ℝ)/n) = Real.exp (-(x+x)) := by dsimp [x]; congr 1; ring
    rw [hpk] at hsquare
    rw [hqk, hexp]
    calc
      _ ≤ C^2 * ((n:ℝ)^(2*ε) * x^(2*ε)) * Real.exp (-(x+x)) :=
        mul_le_mul_of_nonneg_right hsquare (Real.exp_pos _).le
      _ ≤ C^2 * ((n:ℝ)^(2*ε) * Real.exp x) * Real.exp (-(x+x)) := by
        gcongr; exact pow_le_exp (by positivity) hε1 hx
      _ = _ := by
        rw [show -(x+x) = -x + -x by ring, Real.exp_add, Real.exp_neg]
        have := (Real.exp_pos x).ne'
        field_simp
  have hs := Summable.of_nonneg_of_le (fun k => by positivity) term hsum
  have htop := hs.tsum_le_tsum term hsum
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq.le hq1] at htop
  have hinv : (1-q)⁻¹ ≤ (n:ℝ)+1 := by
    have he := Real.add_one_le_exp (1/(n:ℝ))
    have hqi : q = (Real.exp (1/(n:ℝ)))⁻¹ := by dsimp [q]; rw [← Real.exp_neg]; congr 1; ring
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hq1)).2
    rw [hqi]
    have hpos := Real.exp_pos (1/(n:ℝ))
    field_simp
    field_simp at he
    nlinarith
  calc
    _ ≤ _ := htop
    _ ≤ C^2*(n:ℝ)^(2*ε) * ((n:ℝ)+1) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ ≤ C^2*(n:ℝ)^(2*ε) * (2*(n:ℝ)) := by gcongr; linarith
    _ = _ := by rw [Real.rpow_add hn0, Real.rpow_one]; ring

end A168243
end

/-! ## LTSDevelopment.CircleParseval -/
section


/-! Parseval on a centered circle, in the interval integral convention of A168243. -/
open MeasureTheory
open scoped ComplexConjugate Real

namespace A168243Proof

theorem circle_parseval (a : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable fun k => ‖a k‖ * r ^ k) :
    (∫ θ in -Real.pi..Real.pi, ‖∑' k, a k * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ k‖ ^ 2) =
      2 * Real.pi * ∑' k, ‖a k‖ ^ 2 * r ^ (2*k) := by
  let z (θ : ℝ) := (r : ℂ) * Complex.exp (θ * Complex.I)
  let v (k : ℕ) (θ : ℝ) := a k * z θ ^ k
  let F (θ : ℝ) := ∑' k, v k θ
  let B := ∑' k, ‖a k‖ * r ^ k
  let term (k : ℕ) (θ : ℝ) := conj (v k θ) * F θ
  have hz (θ : ℝ) : ‖z θ‖ = r := by
    rw [show z θ = (r : ℂ) * Complex.exp (θ * Complex.I) from rfl,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
  have hv (k : ℕ) (θ : ℝ) : ‖v k θ‖ = ‖a k‖ * r ^ k := by simp [v, norm_pow, hz]
  have hF (θ : ℝ) : ‖F θ‖ ≤ B := by
    exact (norm_tsum_le_tsum_norm (by simpa only [hv] using hs)).trans_eq
      (tsum_congr fun k => hv k θ)
  have cont (k : ℕ) : Continuous (v k) := by unfold v z; fun_prop
  have contF : Continuous F := continuous_tsum cont hs fun k θ => (hv k θ).le
  have bound (k : ℕ) (θ : ℝ) : ‖term k θ‖ ≤ (‖a k‖ * r ^ k) * B := by
    simpa only [term, norm_mul, Complex.norm_conj, hv] using
      mul_le_mul_of_nonneg_left (hF θ) (mul_nonneg (norm_nonneg _) (pow_nonneg hr k))
  have hsum : HasSum (fun k => ∫ θ in -Real.pi..Real.pi, term k θ)
      (∫ θ in -Real.pi..Real.pi, ∑' k, term k θ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => (‖a k‖ * r ^ k) * B)
    · intro k
      exact ((Complex.continuous_conj.comp (cont k)).mul contF).aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun θ _ => bound k θ
    · exact Filter.Eventually.of_forall fun _ _ => hs.mul_right B
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ _ => Summable.hasSum ?_
      exact Summable.of_norm_bounded (hs.mul_right B) fun k => bound k θ
  have point (θ : ℝ) : ∑' k, term k θ = ((‖F θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    unfold term F
    rw [Complex.conj_tsum, tsum_mul_right]
  have part (k : ℕ) : (∫ θ in -Real.pi..Real.pi, term k θ) =
      (2 * Real.pi : ℝ) * ((‖a k‖ ^ 2 * r ^ (2*k) : ℝ) : ℂ) := by
    have heq (θ : ℝ) : term k θ = (conj (a k) * (r : ℂ) ^ k) *
        (Complex.exp (-(k : ℂ) * θ * Complex.I) * F θ) := by
      dsimp only [term, v, z]
      rw [map_mul, mul_pow, map_mul, map_pow, Complex.conj_ofReal, map_pow,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_nat_mul]
      rw [show (k : ℂ) * (θ * -Complex.I) = -(k : ℂ) * θ * Complex.I by ring]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul]
    have hex := fourier_coefficient_integral a k hr hs
    change (conj (a k) * (r : ℂ) ^ k) * _ = _
    change (∫ θ in -Real.pi..Real.pi, Complex.exp (-(k : ℂ) * θ * Complex.I) * F θ) = _ at hex
    rw [hex]
    push_cast
    rw [show (2*k) = k+k by omega, pow_add]
    linear_combination (2 * (Real.pi : ℂ) * (r : ℂ)^k * (r : ℂ)^k) * Complex.conj_mul' (a k)
  apply Complex.ofReal_injective
  change ((∫ θ in -Real.pi..Real.pi, ‖F θ‖ ^ 2 : ℝ) : ℂ) = _
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_tsum,
    ← tsum_mul_left]
  simpa only [point, part] using hsum.tsum_eq.symm

end A168243Proof
end

/-! ## LTSDevelopment.DivisorCircleEnergy -/
section


/-! Unconditional mean-square estimate for the A168243 divisor series. -/
open OMA.S_oeis_a168243
open scoped Real

noncomputable section
namespace A168243.SeriesArc

/-- The divisor series appearing in the logarithmic derivative of the product. -/
def divisorSeries (z : ℂ) : ℂ := ∑' k, (b k : ℂ) * z ^ k

theorem divisorSeries_summable_norm {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k => ‖(b k : ℂ)‖ * r ^ k) := by
  have h : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) _ h
  intro k
  rw [Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (abs_divisor_difference_le k) (pow_nonneg hr k)

/-- On the Cauchy circle of radius `exp (−1/n)`, the integral of the squared
modulus of the divisor series is bounded by a constant times `n^(1+2ε)`. -/
theorem divisorSeries_circle_energy {ε : ℝ} (hε : 0 < ε) (hε1 : 2*ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (∫ θ in -Real.pi..Real.pi, ‖divisorSeries (circlePoint n θ)‖ ^ 2) ≤
        C * (n : ℝ) ^ (1 + 2*ε) := by
  obtain ⟨K, hK, hb⟩ := log_derivative_energy_bound hε hε1
  refine ⟨(2 * Real.pi) * K, by positivity, ?_⟩
  intro n hn
  let r := Real.exp (-1 / (n : ℝ))
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hsum := A168243Proof.circle_parseval (fun k => (b k : ℂ)) hr.le
    (divisorSeries_summable_norm hr.le hr1)
  have hpow (k : ℕ) : r ^ (2*k) = Real.exp (-2*(k:ℝ)/n) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcircle : (∫ θ in -Real.pi..Real.pi, ‖divisorSeries (circlePoint n θ)‖ ^ 2) =
      2 * Real.pi * ∑' k : ℕ, (b k : ℝ)^2 * Real.exp (-2*(k:ℝ)/n) := by
    simpa only [divisorSeries, circlePoint, Complex.norm_intCast, sq_abs, hpow] using hsum
  rw [hcircle, mul_assoc (2 * Real.pi) K]
  exact mul_le_mul_of_nonneg_left (hb n hn) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)

end A168243.SeriesArc

end
end

/-! ## LTSDevelopment.AngularDerivative -/
section


/-! Angular differentiation gives the full divisor series with no shifted indices. -/
open OMA.S_oeis_a168243

namespace A168243.SeriesArc

private theorem divisor_shift {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (b (k+1) : ℂ) * z ^ k) * z = divisorSeries z := by
  have hs : Summable (fun k => (b k : ℂ) * z ^ k) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_pow] using divisorSeries_summable_norm (norm_nonneg z) hz
  unfold divisorSeries
  rw [hs.tsum_eq_zero_add, ← tsum_mul_right]
  simp only [show b 0 = 0 by simp [b], Int.cast_zero, zero_mul, zero_add, pow_succ,
    mul_assoc]

/-- Along the Cauchy circle, the angular derivative of the product is
`i B(z) F(z)`, where `B` has the signed divisor counts as coefficients. -/
theorem angularProduct_hasDerivAt (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => productValue (circlePoint n t))
      (Complex.I * divisorSeries (circlePoint n θ) * productValue (circlePoint n θ)) θ := by
  have hz : ‖circlePoint n θ‖ < 1 := by
    have h := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
      (by exact_mod_cast hn : (0 : ℝ) < n))
    simpa only [circlePoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  have hc : HasDerivAt (circlePoint n) (Complex.I * circlePoint n θ) θ := by
    have he := (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp.const_mul
      (Real.exp (-1 / (n : ℝ)) : ℂ))
    change HasDerivAt (fun t : ℝ => (Real.exp (-1 / (n : ℝ)) : ℂ) *
      Complex.exp ((t : ℂ) * Complex.I)) _ _
    simpa only [circlePoint, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul,
      mul_left_comm, mul_comm, mul_assoc] using he
  have hp := (productValue_hasDerivAt hz).comp θ hc
  rw [show Complex.I * divisorSeries (circlePoint n θ) * productValue (circlePoint n θ) =
      ((∑' k : ℕ, (b (k+1) : ℂ) * circlePoint n θ ^ k) * productValue (circlePoint n θ)) *
        (Complex.I * circlePoint n θ) by rw [← divisor_shift hz]; ring]
  exact hp

end A168243.SeriesArc

end

/-! ## AngularMass -/
section


/-! Integration of finitely many power singularities on the complementary arcs. -/
open Set Filter MeasureTheory intervalIntegral
open scoped Interval Topology

noncomputable section
namespace A168243.AngularMass

/-- The integral of a real function on the two arcs cut out by |θ| ≥ δ. -/
def minorMass (δ : ℝ) (f : ℝ → ℝ) :=
  (∫ θ in -Real.pi..-δ, f θ) + ∫ θ in δ..Real.pi, f θ

/-- Secondary angular singularities with squared-modulus exponent below one
are integrable across every interval, uniformly in the radial cutoff. -/
theorem secondary_integrable {q : ℝ} (hq : q < 1) (a l u : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x-a| ^ (-q)) volume l u := by
  have h (L U : ℝ) : IntervalIntegrable (fun x : ℝ => |x| ^ (-q)) volume L U := by
    apply intervalIntegrable_of_even (fun _ => by simp)
    intro t ht
    apply (intervalIntegrable_rpow' (a:=0) (b:=t) (show -1 < -q by linarith)).congr
    intro x hx
    rw [uIoc_of_le ht.le] at hx
    simp [abs_of_pos hx.1]
  simpa only [sub_add_cancel] using (h (l-a) (u-a)).comp_sub_right a

private theorem origin_positive {p δ R : ℝ} (hp : 1 < p) (hδ : 0 < δ) (hR : δ ≤ R) :
    (∫ θ in δ..R, |θ|^(-p)) ≤ δ^(1-p)/(p-1) := by
  have hI : (0:ℝ) ∉ [[δ,R]] := by rw [uIcc_of_le hR]; simp [not_le.mpr hδ]
  have heq : (∫ θ in δ..R, |θ|^(-p)) = ∫ θ in δ..R, θ^(-p) :=
    integral_congr fun x hx => by
      rw [uIcc_of_le hR] at hx
      rw [abs_of_pos (hδ.trans_le hx.1)]
  rw [heq, integral_rpow (Or.inr ⟨by linarith, hI⟩)]
  have hd : 0 < p - 1 := by linarith
  rw [show -p+1 = 1-p by ring, show 1-p = -(p-1) by ring]
  rw [div_neg, ← neg_div]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith [Real.rpow_nonneg (hδ.le.trans hR) (-(p-1))]

private theorem origin_reflect (δ R p : ℝ) :
    (∫ θ in -R..-δ, |θ|^(-p)) = ∫ θ in δ..R, |θ|^(-p) := by
  simpa only [abs_neg, neg_neg] using
    (integral_comp_neg (fun θ : ℝ => |θ|^(-p)) (a := -R) (b := -δ))

/-- Both sides of the puncture at zero have the exact cutoff exponent 1−p. -/
theorem origin_mass_bound {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    minorMass δ (fun θ => |θ|^(-p)) ≤ 2 * δ^(1-p)/(p-1) := by
  unfold minorMass
  rw [origin_reflect]
  rw [mul_div_assoc]
  simpa only [two_mul] using add_le_add (origin_positive hp hδ hδπ) (origin_positive hp hδ hδπ)

private theorem sec_nonneg (S : Finset ℝ) (q x : ℝ) :
    0 ≤ 1 + ∑ a ∈ S, |x-a| ^ (-q) := by positivity

private theorem sec_int {q : ℝ} (hq : q < 1) (S : Finset ℝ) (l u : ℝ) :
    IntervalIntegrable (fun x => 1 + ∑ a ∈ S, |x-a| ^ (-q)) volume l u :=
  by
    simpa only [Finset.sum_apply] using (intervalIntegrable_const (c := (1:ℝ))).add
      (IntervalIntegrable.sum S (f := fun a x => |x-a|^(-q)) fun a _ => secondary_integrable hq a l u)

private theorem origin_int_pos {δ R p : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) :
    IntervalIntegrable (fun x : ℝ => |x|^(-p)) volume δ R := by
  apply ContinuousOn.intervalIntegrable
  refine continuous_abs.continuousOn.rpow_const ?_
  intro x hx
  rw [uIcc_of_le hR] at hx
  exact Or.inl (abs_pos.mpr (hδ.trans_le hx.1).ne').ne'

/-- Integrating finitely many secondary angular poles and the cut-off pole at zero. -/
theorem finite_poles_bound {p q : ℝ} (hp : 1 < p) (hq : q < 1) (S : Finset ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ C : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ C →
      ∀ f : ℝ → ℝ, Continuous f →
      (∀ θ, θ ∉ S → δ ≤ |θ| → |θ| ≤ Real.pi →
        f θ ≤ C * (|θ|^(-p) + (1 + ∑ a ∈ S, |θ-a|^(-q)))) →
      minorMass δ f ≤ C * K * δ^(1-p) := by
  let g (x : ℝ) := 1 + ∑ a ∈ S, |x-a|^(-q)
  let J := ∫ x in -Real.pi..Real.pi, g x
  have hπ := Real.pi_pos
  have hJ : 0 ≤ J := integral_nonneg (by linarith) (fun x _ => sec_nonneg S q x)
  refine ⟨2/(p-1)+2*J, by positivity, ?_⟩
  intro δ C hδ hδ1 hC f hf hdom
  have hδπ : δ ≤ Real.pi := hδ1.trans (by linarith only [Real.two_le_pi])
  let h (x : ℝ) := |x|^(-p)
  have hpos : IntervalIntegrable h volume δ Real.pi := origin_int_pos hδ hδπ
  have hneg : IntervalIntegrable h volume (-Real.pi) (-δ) := by
    have hh := (IntervalIntegrable.iff_comp_neg (f := h) (a := δ) (b := Real.pi)).mp hpos
    simpa [h] using hh.symm
  have hpiece (l u : ℝ) (hlu : l ≤ u) (hl : -Real.pi ≤ l) (hu : u ≤ Real.pi)
      (haway : ∀ x ∈ Icc l u, δ ≤ |x|) (hpow : IntervalIntegrable h volume l u) :
      (∫ x in l..u, f x) ≤ C * ((∫ x in l..u, h x) + J) := by
    have hg := sec_int hq S l u
    have hh : IntervalIntegrable (fun x => C * (h x + g x)) volume l u :=
      (hpow.add hg).const_mul C
    have hnull : ∀ᵐ x ∂volume.restrict (Icc l u), x ∉ S :=
      ae_restrict_of_ae (S.finite_toSet.countable.ae_notMem volume)
    have hle : (∫ x in l..u, f x) ≤ ∫ x in l..u, C * (h x + g x) := by
      apply integral_mono_ae_restrict hlu (hf.intervalIntegrable ..) hh
      filter_upwards [hnull, ae_restrict_mem measurableSet_Icc] with x hx hxl
      exact hdom x hx (haway x hxl) (abs_le.mpr ⟨hl.trans hxl.1,hxl.2.trans hu⟩)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hpow hg] at hle
    apply hle.trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply add_le_add_right
    exact integral_mono_interval hl hlu hu (ae_of_all _ (sec_nonneg S q)) (sec_int hq S _ _)
  have hleft := hpiece (-Real.pi) (-δ) (by linarith) le_rfl (by linarith)
    (fun x hx => (neg_le_abs x).trans' (by linarith [hx.2])) hneg
  have hright := hpiece δ Real.pi hδπ (by linarith) le_rfl
    (fun x hx => hx.1.trans (le_abs_self x)) hpos
  have hδpow : 1 ≤ δ^(1-p) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have h0 := origin_mass_bound hp hδ hδπ
  change (∫ x in -Real.pi..-δ, h x) + (∫ x in δ..Real.pi, h x) ≤ _ at h0
  unfold minorMass
  calc
    _ ≤ C * (((∫ x in -Real.pi..-δ, h x) + (∫ x in δ..Real.pi, h x)) + 2*J) := by
      linarith only [hleft, hright]
    _ ≤ C * (2*δ^(1-p)/(p-1) + 2*J*δ^(1-p)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add h0 (le_mul_of_one_le_right (by positivity) hδpow)
    _ = _ := by ring

/-- A finite-root pointwise squared-modulus bound yields the L² cutoff exponent
`1/2−P`. The prefactor `C` may vary with the coefficient index. -/
theorem finite_poles_L2 {P Q : ℝ} (hP : 1/2 < P) (hQ : Q < 1/2) (S : Finset ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ C : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ C →
      ∀ F : ℝ → ℂ, Continuous F →
      (∀ θ, θ ∉ S → δ ≤ |θ| → |θ| ≤ Real.pi →
        ‖F θ‖^2 ≤ C^2 * (|θ|^(-(2*P)) + (1 + ∑ a ∈ S, |θ-a|^(-(2*Q))))) →
      Real.sqrt (minorMass δ (fun θ => ‖F θ‖^2)) ≤ C * K * δ^(1/2-P) := by
  obtain ⟨K,hK,h⟩ := finite_poles_bound (p := 2*P) (q := 2*Q) (by linarith) (by linarith) S
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK, ?_⟩
  intro δ C hδ hδ1 hC F hF hdom
  have hb := h δ (C^2) hδ hδ1 (sq_nonneg C) (fun θ => ‖F θ‖^2) (hF.norm.pow 2) hdom
  apply (Real.sqrt_le_sqrt hb).trans_eq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  rw [Real.sqrt_eq_rpow (δ^(1-2*P)), ← Real.rpow_mul hδ.le]
  congr 2
  ring

end A168243.AngularMass

end
end

/-! ## LTSDevelopment.MinorArcSchwarz -/
section


open MeasureTheory Set Filter A168243.AngularMass
open scoped Real Topology
noncomputable section
namespace A168243.SeriesArc

private theorem schwarz_interval (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, ‖f x‖ * ‖g x‖) ≤
      Real.sqrt (∫ x in a..b, ‖f x‖^2) * Real.sqrt (∫ x in a..b, ‖g x‖^2) := by
  let μ := volume.restrict (Ioc a b)
  have hmem (u : ℝ → ℂ) (hu : Continuous u) : MemLp u (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable]
    exact ((hu.norm.pow 2).intervalIntegrable a b).1
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hmem f hf) (hmem g hg)
  simp only [intervalIntegral.integral_of_le hab, Real.sqrt_eq_rpow]
  simpa [μ, Real.rpow_two] using h

private theorem circlePoint_norm (n : ℕ) (θ : ℝ) :
    ‖circlePoint n θ‖ = Real.exp (-1 / (n : ℝ)) := by
  simp only [circlePoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem circlePoint_inside (n : ℕ) (hn : 0 < n) (θ : ℝ) : ‖circlePoint n θ‖ < 1 := by
  rw [circlePoint_norm]
  exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))

/-- Mean-square control of the divisor factor bounds the angular derivative
integrated over both outer arcs in terms of the mean square of the product. -/
theorem derivative_minorMass_schwarz (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (hδπ : δ ≤ Real.pi) :
    minorMass δ (fun θ => ‖deriv (fun t => productValue (circlePoint n t)) θ‖) ≤
      2 * Real.sqrt (∫ θ in -Real.pi..Real.pi, ‖divisorSeries (circlePoint n θ)‖ ^ 2) *
        Real.sqrt (minorMass δ (fun θ => ‖productValue (circlePoint n θ)‖ ^ 2)) := by
  let F (θ : ℝ) := productValue (circlePoint n θ)
  let B (θ : ℝ) := divisorSeries (circlePoint n θ)
  have hc : Continuous (circlePoint n) := by unfold circlePoint; fun_prop
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun θ =>
    ((analyticAt_productValue (circlePoint_inside n hn θ)).continuousAt.comp hc.continuousAt)
  have hb : Continuous B := by
    have hr1 : Real.exp (-1 / (n : ℝ)) < 1 := by
      simpa only [circlePoint_norm] using circlePoint_inside n hn 0
    apply continuous_tsum (fun k => continuous_const.mul (hc.pow k))
      (divisorSeries_summable_norm (Real.exp_pos _).le hr1)
    intro k θ
    change ‖((OMA.S_oeis_a168243.b k : ℂ) * circlePoint n θ ^ k)‖ ≤ _
    rw [norm_mul, norm_pow, circlePoint_norm]
  have hd (θ : ℝ) : ‖deriv (fun t => productValue (circlePoint n t)) θ‖ = ‖B θ‖ * ‖F θ‖ := by
    rw [(angularProduct_hasDerivAt n hn θ).deriv]
    simp [B, F]
  have hleft : -Real.pi ≤ -δ := neg_le_neg hδπ
  have hright : δ ≤ Real.pi := hδπ
  have outside {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b) (hbπ : b ≤ Real.pi)
      (hFmass : (∫ x in a..b, ‖F x‖^2) ≤ minorMass δ (fun x => ‖F x‖^2)) :
      (∫ θ in a..b, ‖B θ‖ * ‖F θ‖) ≤
        Real.sqrt (∫ x in -Real.pi..Real.pi, ‖B x‖^2) *
          Real.sqrt (minorMass δ (fun x => ‖F x‖^2)) := by
    apply (schwarz_interval B F hb hf hab).trans
    apply mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt hFmass) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact intervalIntegral.integral_mono_interval ha hab hbπ
      (Filter.Eventually.of_forall fun x => sq_nonneg _) ((hb.norm.pow 2).intervalIntegrable ..)
  have hl0 : 0 ≤ ∫ x in -Real.pi..-δ, ‖F x‖^2 :=
    intervalIntegral.integral_nonneg hleft (fun _ _ => sq_nonneg _)
  have hr0 : 0 ≤ ∫ x in δ..Real.pi, ‖F x‖^2 :=
    intervalIntegral.integral_nonneg hright (fun _ _ => sq_nonneg _)
  have hl := outside (a := -Real.pi) (b := -δ) le_rfl hleft (by linarith [Real.pi_pos])
    (le_add_of_nonneg_right hr0)
  have hr := outside (a := δ) (b := Real.pi) (by linarith [Real.pi_pos]) hright le_rfl
    (le_add_of_nonneg_left hl0)
  simp_rw [hd]
  change _ + _ ≤ 2 * _ * _
  linarith only [hl, hr]

end A168243.SeriesArc
end
end

/-! ## LTSDevelopment.ExtractionRadius -/
section


/-! # The extraction radii and the polynomial loss from logarithmic smoothing -/

open Filter Topology

namespace A168243

/-- The Cauchy radii approach 1 from the left. -/
theorem extraction_radius_tendsto :
    Tendsto (fun n : ℕ => Real.exp (-1/(n:ℝ))) atTop (𝓝[<] (1:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    simpa only [Function.comp_def, neg_div, neg_zero, Real.exp_zero] using h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.exp_lt_one_iff.mpr <| div_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hn)

/-- Reciprocal distance to the boundary grows at most linearly. -/
theorem extraction_radius_gap {n : ℕ} (hn : 0 < n) :
    (1-Real.exp (-1/(n:ℝ)))⁻¹ ≤ (n:ℝ)+1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh := Real.add_one_le_exp (1/(n:ℝ))
  have hsmall : Real.exp (-1/(n:ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hn')
  apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hsmall)).2
  rw [neg_div, Real.exp_neg]
  have he := Real.exp_pos (1/(n:ℝ))
  field_simp
  field_simp at hh
  nlinarith

/-- The logarithmic-smoothing loss on the Cauchy circles is bounded by
a fixed constant times the ε-th power of the index. -/
theorem extraction_radius_loss {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 0 < n) :
    (1-Real.exp (-1/(n:ℝ)))^(-ε) ≤ (2:ℝ)^ε*(n:ℝ)^ε := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : Real.exp (-1/(n:ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  rw [Real.rpow_neg_eq_inv_rpow, ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow (inv_nonneg.mpr (sub_nonneg.mpr hsmall.le)) _ hε
  linarith [extraction_radius_gap hn]

end A168243

end

/-! ## FiniteCover -/
section


/-! A local bound at each direction of approach yields a single minor-arc L² estimate. -/
noncomputable section
open Set Filter Topology

namespace A168243.AngularMass

/-- Compactness makes the local multiplicative constants and the radial cutoff uniform.
The pole angles that are ever used form one finite set independent of the radius. -/
theorem local_poles_L2 {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℂ} {scale : ι → ℝ}
    {P Q : ℝ} (hP : 1/2 < P) (hQ : Q < 1/2)
    (hscale : ∀ᶠ r in l, 0 ≤ scale r) (hcont : ∀ᶠ r in l, Continuous (F r))
    (hloc : ∀ a ∈ Icc (-Real.pi) Real.pi, ∃ d > 0, ∃ C > 0,
      ∀ᶠ r in l, ∀ θ : ℝ, |θ-a| < d → θ ≠ a →
        ‖F r θ‖ ≤ C * scale r * |θ-a| ^ (-(if a = 0 then P else Q))) :
    ∃ M > 0, ∀ᶠ r in l, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Real.sqrt (minorMass δ (fun θ => ‖F r θ‖^2)) ≤ M * scale r * δ^(1/2-P) := by
  classical
  let K := Icc (-Real.pi) Real.pi
  choose d hd C hC h using (fun a : K => hloc (a:ℝ) a.2)
  have hU (a : K) : Metric.ball (a:ℝ) (d a) ∈ 𝓝 (a:ℝ) := Metric.ball_mem_nhds _ (hd a)
  obtain ⟨t, ht⟩ := (isCompact_Icc : IsCompact K).elim_nhds_subcover'
    (fun x hx => Metric.ball x (d ⟨x,hx⟩)) (fun x hx => hU ⟨x,hx⟩)
  let S := t.image (fun a : K => (a:ℝ))
  let D := 1 + ∑ a ∈ t, C a
  have hD' : 0 ≤ ∑ a ∈ t, C a := Finset.sum_nonneg fun a _ => (hC a).le
  have hD : 0 < D := by dsimp [D]; linarith
  obtain ⟨B,hB,hint⟩ := finite_poles_L2 hP hQ S
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  have hull : ∀ᶠ r in l, ∀ a ∈ t, ∀ θ : ℝ, |θ-(a:ℝ)| < d a → θ ≠ (a:ℝ) →
      ‖F r θ‖ ≤ C a * scale r * |θ-(a:ℝ)| ^ (-(if (a:ℝ) = 0 then P else Q)) :=
    t.eventually_all.mpr (fun a _ => h a)
  filter_upwards [hull, hscale, hcont] with r hr hs hc
  intro δ hδ hδ1
  have hmajor θ (hθS : θ ∉ S) (hθ0 : δ ≤ |θ|) (hθπ : |θ| ≤ Real.pi) :
      ‖F r θ‖^2 ≤ (D * scale r)^2 *
        (|θ|^(-(2*P)) + (1 + ∑ a ∈ S, |θ-a|^(-(2*Q)))) := by
    have hθK : θ ∈ K := abs_le.mp hθπ
    obtain ⟨a, ha, hθ⟩ : ∃ a ∈ t, θ ∈ Metric.ball (a:ℝ) (d a) := by
      simpa only [Set.mem_iUnion, exists_prop] using ht hθK
    have haS : (a:ℝ) ∈ S := Finset.mem_image_of_mem _ ha
    have hne : θ ≠ (a:ℝ) := fun he => hθS (he ▸ haS)
    have hb := hr a ha θ (by simpa [Real.dist_eq] using hθ) hne
    have hCD : C a ≤ D := by
      have hsum : C a ≤ ∑ x ∈ t, C x := Finset.single_le_sum (f := C) (fun x _ => (hC x).le) ha
      dsimp [D]; linarith
    let e := if (a:ℝ) = 0 then P else Q
    have hh : ‖F r θ‖ ≤ D * scale r * |θ-(a:ℝ)|^(-e) :=
      hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hs) (Real.rpow_nonneg (abs_nonneg _) _))
    have hh2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg _)] at hh2
    refine hh2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    by_cases he : (a:ℝ)=0
    · simp only [e, if_pos he, he, sub_zero, Nat.cast_ofNat]
      rw [show -P * 2 = -(2*P) by ring]
      exact le_add_of_nonneg_right (by positivity)
    · have hsum : |θ-(a:ℝ)| ^ (-(2*Q)) ≤ ∑ b ∈ S, |θ-b|^(-(2*Q)) :=
        Finset.single_le_sum (f := fun b => |θ-b|^(-(2*Q))) (fun _ _ => by positivity) haS
      simp only [e, if_neg he, Nat.cast_ofNat]
      have hg : 0 ≤ |θ|^(-(2*P)) := by positivity
      rw [show -Q * 2 = -(2*Q) by ring]
      linarith
  simpa only [mul_right_comm D (scale r) B] using hint δ (D * scale r) hδ hδ1
    (mul_nonneg hD.le hs) (F r) hc hmajor

end A168243.AngularMass
end
end

/-! ## LTSDevelopment.DiskSmoothing -/
section


/-! # Smoothing the logarithm on the unit disk

These inequalities uniformly bound the logarithmic factors in the generating
function for A168243 by functions whose Taylor coefficients decay geometrically.
-/

namespace A168243

/-- Sharp norm bound after radially smoothing the zero of `1 + w` at `-1`. -/
theorem disk_smoothing (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖1 + w‖ ≤ 2 / (1 + q) * ‖1 + (q : ℂ) * w‖ := by
  have hsq : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hre : 0 ≤ 1 - w.re := by linarith [Complex.re_le_norm w]
  have hid : (2 * ‖1 + (q : ℂ) * w‖) ^ 2 - ((1 + q) * ‖1 + w‖) ^ 2 =
      (1 - q) * ((1 + 3*q) * (1 - ‖w‖ ^ 2) + 2*(1 - q)*(1 - w.re)) := by
    simp [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  have hpos : 0 ≤ (1 - q) * ((1 + 3*q) * (1 - ‖w‖ ^ 2) + 2*(1 - q)*(1 - w.re)) := by
    have : 0 ≤ 1 - q := sub_nonneg.mpr hq'
    positivity
  have hineq : (1 + q) * ‖1 + w‖ ≤ 2 * ‖1 + (q : ℂ) * w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith
  have hden : 0 < 1 + q := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith [hineq]

/-- The additive smoothing inequality, used before truncating the Fourier series. -/
theorem log_disk_smoothing (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (w : ℂ) (hw : ‖w‖ < 1) :
    Real.log ‖1 + w‖ ≤ Real.log (2 / (1 + q)) + Real.log ‖1 + (q : ℂ) * w‖ := by
  have h1 : ‖1 + w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have h : w = -1 := by linear_combination he
    simp [h] at hw
  have h2 : ‖1 + (q : ℂ) * w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have h : (q : ℂ) * w = -1 := by linear_combination he
    have hh : ‖(q : ℂ) * w‖ = 1 := by simp [h]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (norm_nonneg w)]
  have hden : 0 < 2 / (1 + q) := by positivity
  rw [← Real.log_mul hden.ne' h2]
  apply Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1))
  exact disk_smoothing q hq hq' w hw.le

/-- A finite logarithmic Taylor polynomial gives a uniform upper bound after smoothing. -/
theorem log_disk_truncation (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (n : ℕ) (w : ℂ) (hw : ‖w‖ < 1) :
    Real.log ‖1 + w‖ ≤ Real.log (2 / (1 + q)) +
      (Complex.logTaylor (n + 1) ((q : ℂ) * w)).re + q ^ n / (1 - q) := by
  let z := (q : ℂ) * w
  have hz : ‖z‖ ≤ q := by
    dsimp [z]
    rw [norm_mul, Complex.norm_of_nonneg hq]
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hw.le)]
  have hzn : ‖z‖ < 1 := hz.trans_lt hq'
  have herr := Complex.norm_log_sub_logTaylor_le n hzn
  have hpow : ‖z‖ ^ (n+1) ≤ q ^ n := by
    calc ‖z‖ ^ (n+1) ≤ q ^ (n+1) := by gcongr
         _ ≤ q ^ n := by rw [pow_succ]; nlinarith [mul_nonneg (pow_nonneg hq n) (sub_nonneg.mpr hq'.le)]
  have hi : (1 - ‖z‖)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hprod : ‖z‖ ^ (n+1) * (1 - ‖z‖)⁻¹ ≤ q ^ n * (1-q)⁻¹ := by
    gcongr
  have hquot : ‖z‖ ^ (n+1) * (1 - ‖z‖)⁻¹ / (n+1) ≤ q ^ n / (1-q) := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1), div_eq_mul_inv]
    exact hprod.trans (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hre := Complex.re_le_norm (Complex.log (1+z) - Complex.logTaylor (n+1) z)
  rw [Complex.sub_re, Complex.log_re] at hre
  have hs := log_disk_smoothing q hq hq'.le w hw
  change Real.log ‖1+w‖ ≤ Real.log (2/(1+q)) + Real.log ‖1+z‖ at hs
  linarith

/-- Approximate the log modulus by a real part of a polynomial, with
arbitrarily small positive additive error uniform on the open unit disk. -/
theorem exists_uniform_log_majorant (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ n : ℕ, ∀ w : ℂ, ‖w‖ < 1 →
      Real.log ‖1 + w‖ ≤ ε + (Complex.logTaylor (n+1) ((q : ℂ) * w)).re := by
  let q := Real.exp (-(ε/2))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr : 2 / (1+q) ≤ q⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ hq).mp
    field_simp
    linarith
  have hl := Real.log_le_log (by positivity : 0 < 2/(1+q)) hr
  rw [Real.log_inv, show Real.log q = -(ε/2) from Real.log_exp _] at hl
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (by nlinarith [mul_pos hε (sub_pos.mpr hq')] :
      0 < ε / 2 * (1-q))).exists
  have hb : q ^ n / (1-q) ≤ ε / 2 := (div_le_iff₀ (sub_pos.mpr hq')).mpr (le_of_lt hn)
  refine ⟨q, hq, hq', n, ?_⟩
  intro w hw
  linarith [log_disk_truncation q hq.le hq' n w hw]

/-- The local exponent at an order-`m` root sums exactly over those Taylor
coefficients whose indices are multiples of `m`. The expression is negative
for even orders and is `log (1 + q^m) / m` for odd orders. -/
theorem hasSum_root_exponent (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (m : ℕ) (hm : 0 < m) :
    HasSum (fun j : ℕ => (-1 : ℝ) ^ (m*j+1) * q ^ (m*j) / (m*j : ℕ))
      (Real.log (1 - (-q)^m) / m) := by
  let x := (-q)^m
  have hx : |x| < 1 := by
    dsimp [x]
    rw [abs_pow, abs_neg, abs_of_nonneg hq]
    exact pow_lt_one₀ hq hq' hm.ne'
  have hposs : 0 < 1 - x := by linarith [le_abs_self x]
  have hseries : HasSum (fun j : ℕ => x^j / (j:ℝ)) (-Real.log (1-x)) := by
    apply Complex.hasSum_ofReal.mp
    have hc := Complex.hasSum_taylorSeries_neg_log (z := (x:ℂ)) (by simpa using hx)
    simpa [Complex.ofReal_log hposs.le] using hc
  have h := hseries.neg.div_const (m:ℝ)
  simp only [neg_neg] at h
  apply h.congr_fun
  intro j
  push_cast
  dsimp [x]
  rw [show -q = (-1)*q by ring]
  simp only [pow_succ, pow_mul, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

/-- All nontrivial roots have exponent at most `log 2 / 3`, uniformly in
the smoothing parameter. The parity distinction is essential at order two. -/
theorem root_exponent_le (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (m : ℕ) (hm : 2 ≤ m) :
    Real.log (1 - (-q)^m) / m ≤ Real.log 2 / 3 := by
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpql := pow_lt_one₀ hq hq' (show m ≠ 0 by omega)
  have hpqn := pow_nonneg hq m
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_pow]
    have hh : Real.log (1 - q^m) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    exact (div_nonpos_of_nonpos_of_nonneg hh hmpos.le).trans (by positivity)
  · rw [ho.neg_pow, sub_neg_eq_add]
    have hh : Real.log (1 + q^m) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
    have hm3 : 3 ≤ m := by obtain ⟨k, hk⟩ := ho; omega
    exact (div_le_div_of_nonneg_right hh hmpos.le).trans
      (div_le_div_of_nonneg_left hl (by norm_num) (by exact_mod_cast hm3))

end A168243
end

/-! ## LTSDevelopment.WeightedSmoothing -/
section


/-! # A finite set of majorants for the logarithm of the A168243 product -/

open Filter Topology

namespace A168243

/-- A radius-sensitive version of disk smoothing. -/
theorem disk_smoothing_radius (q : ℝ) (_hq : 0 ≤ q) (hq' : q ≤ 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    (1 + q * ‖w‖) * ‖1+w‖ ≤ (1 + ‖w‖) * ‖1 + (q:ℂ)*w‖ := by
  let s := ‖w‖
  have hs : 0 ≤ s := norm_nonneg _
  have hsq : w.re*w.re+w.im*w.im = s^2 := (Complex.normSq_eq_norm_sq w)
  have hA : ‖1+w‖^2 = 1+2*w.re+s^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← hsq]
    simp
    ring
  have hB : ‖1+(q:ℂ)*w‖^2 = 1+2*q*w.re+q^2*s^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← hsq]
    simp
    ring
  have hprod : 0 ≤ (s-w.re)*(1-q)*(1-q*s^2) := by
    have hu : 0 ≤ s-w.re := sub_nonneg.mpr (Complex.re_le_norm _)
    have hv : 0 ≤ 1-q := sub_nonneg.mpr hq'
    have hs' : s ≤ 1 := hw
    have hm : q*s^2 ≤ 1 := mul_le_one₀ hq' (sq_nonneg _) (by nlinarith)
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  change ((1+q*s)*‖1+w‖)^2 ≤ ((1+s)*‖1+(q:ℂ)*w‖)^2
  rw [mul_pow, mul_pow, hA, hB]
  nlinarith only [hprod]

private theorem norm_one_add_positive {w : ℂ} (hw : ‖w‖ < 1) : 0 < ‖1+w‖ := by
  rw [norm_pos_iff]
  intro he
  have h : w = -1 := by linear_combination he
  simp [h] at hw

/-- The increase in logarithmic modulus due to smoothing is linear in the radius. -/
theorem log_disk_smoothing_radius (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (w : ℂ) (hw : ‖w‖ < 1) :
    Real.log ‖1+w‖ ≤ (1-q)*‖w‖ + Real.log ‖1+(q:ℂ)*w‖ := by
  have hqw : ‖(q:ℂ)*w‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hq]
    exact mul_le_of_le_one_left (norm_nonneg w) hq'
  have h1 : 0 < 1+q*‖w‖ := by positivity
  have h2 : 0 < 1+‖w‖ := by positivity
  have hw1 := norm_one_add_positive hw
  have hwq := norm_one_add_positive (hqw.trans_lt hw)
  have h := Real.log_le_log (mul_pos h1 hw1) (disk_smoothing_radius q hq hq' w hw.le)
  rw [Real.log_mul h1.ne' hw1.ne', Real.log_mul h2.ne' hwq.ne'] at h
  have hr : (1+‖w‖) / (1+q*‖w‖) - 1 ≤ (1-q)*‖w‖ := by
    rw [sub_le_iff_le_add, div_le_iff₀ h1]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq') (norm_nonneg w))
      (mul_nonneg hq (norm_nonneg w))]
  have hl := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at hl
  linarith

/-- A uniform finite logarithmic Taylor majorant with error proportional to
the radius. This makes the error summable over the factors of the product. -/
theorem exists_weighted_majorant (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ n : ℕ, q^n / (1-q) ≤ ε/2 ∧ ∀ w : ℂ, ‖w‖ < 1 →
      Real.log ‖1+w‖ ≤ ε*‖w‖ + (Complex.logTaylor (n+1) ((q:ℂ)*w)).re := by
  let q := max 0 (1-ε/2)
  have hq : 0 ≤ q := le_max_left .. 
  have hq' : q < 1 := max_lt_iff.mpr ⟨zero_lt_one, by linarith⟩
  have hqe : 1-q ≤ ε/2 := by dsimp [q]; linarith [le_max_right (0:ℝ) (1-ε/2)]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (by nlinarith [mul_pos hε (sub_pos.mpr hq')] :
      0 < ε/2*(1-q))).exists
  have htail' : q^n / (1-q) ≤ ε/2 := (div_le_iff₀ (sub_pos.mpr hq')).mpr hn.le
  refine ⟨q, hq, hq', n, htail', ?_⟩
  intro w hw
  let z := (q:ℂ)*w
  have hz : ‖z‖ = q*‖w‖ := by dsimp only [z]; rw [norm_mul, Complex.norm_of_nonneg hq]
  have hzq : ‖z‖ ≤ q := by rw [hz]; exact mul_le_of_le_one_right hq hw.le
  have hzw : ‖z‖ ≤ ‖w‖ := by rw [hz]; exact mul_le_of_le_one_left (norm_nonneg _) hq'.le
  have hterm : ‖z‖^(n+1) ≤ q^n * ‖w‖ := by
    rw [pow_succ]
    gcongr
  have hinv : (1-‖z‖)⁻¹ ≤ (1-q)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have herr := Complex.norm_log_sub_logTaylor_le n (hzq.trans_lt hq')
  have hprod : ‖z‖^(n+1) * (1-‖z‖)⁻¹ ≤ (q^n * ‖w‖) * (1-q)⁻¹ :=
    mul_le_mul hterm hinv (inv_nonneg.mpr (by linarith)) (by positivity)
  have htail : ‖z‖ ^ (n+1) * (1-‖z‖)⁻¹ / (n+1) ≤ (ε/2)*‖w‖ := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    calc _ ≤ (q^n * ‖w‖)*(1-q)⁻¹ := hprod
         _ = (q^n/(1-q))*‖w‖ := by ring
         _ ≤ (ε/2)*‖w‖ := mul_le_mul_of_nonneg_right htail' (norm_nonneg _)
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hre := Complex.re_le_norm (Complex.log (1+z) - Complex.logTaylor (n+1) z)
  rw [Complex.sub_re, Complex.log_re] at hre
  have h := log_disk_smoothing_radius q hq hq'.le w hw
  change Real.log ‖1+w‖ ≤ (1-q)*‖w‖ + Real.log ‖1+z‖ at h
  linarith [mul_le_mul_of_nonneg_right hqe (norm_nonneg w)]

end A168243
end

/-! ## LTSDevelopment.TruncatedExponents -/
section


/-! # Exponents of the finite product at roots of unity -/

namespace A168243

/-- The coefficient of degree `k` in the smoothed logarithm. -/
noncomputable def smoothingCoeff (q : ℝ) (k : ℕ) : ℝ := (-1)^(k+1)*q^k/k

private theorem alternating_partial_bounds (n : ℕ) (f : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hd : Antitone f) :
    0 ≤ ∑ j ∈ Finset.range n, (-1)^j * f j ∧
      ∑ j ∈ Finset.range n, (-1)^j * f j ≤ f 0 := by
  induction n generalizing f with
  | zero => simp [hn]
  | succ n ih =>
    have h := ih (fun j => f (j+1)) (fun j => hn _) (fun i j hij => hd (by omega))
    have he : (∑ j ∈ Finset.range n, (-1:ℝ)^(j+1) * f (j+1)) =
        -∑ j ∈ Finset.range n, (-1:ℝ)^j * f (j+1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      ring
    rw [Finset.sum_range_succ', he]
    simp only [pow_zero, one_mul]
    dsimp at h
    constructor <;> linarith [hd (Nat.zero_le 1)]

/-- The partial resonant exponent is uniformly at most one third at all
secondary roots, even for a very short logarithmic smoothing polynomial. -/
theorem secondary_truncated_exponent_le (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    ∑ j ∈ Finset.range n, smoothingCoeff q (m*(j+1)) ≤ 1/3 := by
  have hmpos : 0 < m := by omega
  rcases Nat.even_or_odd m with he | ho
  · apply le_trans (b := 0) _ (by norm_num)
    apply Finset.sum_nonpos
    intro j hj
    unfold smoothingCoeff
    rw [pow_succ, pow_mul, he.neg_one_pow, one_pow, one_mul, neg_one_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hq _)) (by positivity)
  · let f : ℕ → ℝ := fun j => q^(m*(j+1))/(m*(j+1):ℕ)
    have fn (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
    have fd : Antitone f := by
      intro i j hij
      have hij' : m*(i+1) ≤ m*(j+1) := by gcongr
      exact div_le_div₀ (pow_nonneg hq _) (pow_le_pow_of_le_one hq hq' hij')
        (by exact_mod_cast Nat.mul_pos hmpos (Nat.succ_pos i)) (by exact_mod_cast hij')
    have hseries : (∑ j ∈ Finset.range n, smoothingCoeff q (m*(j+1))) =
        ∑ j ∈ Finset.range n, (-1)^j * f j := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold smoothingCoeff f
      rw [pow_succ, pow_mul, ho.neg_one_pow, pow_succ]
      ring
    rw [hseries]
    apply (alternating_partial_bounds n f fn fd).2.trans
    change q^(m*(0+1))/(m*(0+1):ℕ) ≤ 1/3
    simp only [Nat.zero_add, Nat.mul_one]
    have hm3 : 3 ≤ m := by obtain ⟨k,hk⟩ := ho; omega
    exact div_le_div₀ (by norm_num) (pow_le_one₀ hq hq') (by norm_num) (by exact_mod_cast hm3)

end A168243
end

/-! ## LTSDevelopment.ProductMajorant -/
section


/-! # Bounding the A168243 Euler product by finitely many poles -/

open Filter Topology

namespace A168243

private theorem polynomial_real_part (q : ℝ) (n : ℕ) (w : ℂ) :
    (Complex.logTaylor (n+1) ((q:ℂ)*w)).re =
      ∑ l ∈ Finset.range n, smoothingCoeff q (l+1) * (w^(l+1)).re := by
  rw [Complex.logTaylor, Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, add_zero, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have he : (-1:ℂ)^(l+1+1)*((q:ℂ)*w)^(l+1)/(l+1:ℕ) =
      (smoothingCoeff q (l+1) : ℂ) * w^(l+1) := by
    unfold smoothingCoeff
    push_cast
    rw [mul_pow]
    ring
  rw [he, Complex.re_ofReal_mul]

/-- At the unit root the finite exponent differs from log(1+q) by at most
the same geometric truncation bound used to select the smoothing polynomial. -/
theorem primary_truncated_exponent_le (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    ∑ l ∈ Finset.range n, smoothingCoeff q (l+1) ≤ Real.log 2 + q^n/(1-q) := by
  have hpoly := polynomial_real_part q n 1
  simp only [mul_one, one_pow, Complex.one_re] at hpoly
  rw [← hpoly]
  have hqnorm : ‖(q:ℂ)‖ = q := Complex.norm_of_nonneg hq
  have h := Complex.norm_log_sub_logTaylor_le n (show ‖(q:ℂ)‖ < 1 by rw [hqnorm]; exact hq')
  rw [hqnorm] at h
  have htail : q^(n+1) * (1-q)⁻¹ / (n+1) ≤ q^n/(1-q) := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1), div_eq_mul_inv]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq'.le (by omega))
      (inv_nonneg.mpr (sub_nonneg.mpr hq'.le))
  have hre := Complex.re_le_norm (Complex.logTaylor (n+1) q - Complex.log (1+(q:ℂ)))
  rw [norm_sub_rev, Complex.sub_re, Complex.log_re, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith : 0 ≤ 1+q)] at hre
  rw [Complex.ofReal_add, Complex.ofReal_one] at hre
  have hlog := Real.log_le_log (by linarith : 0 < 1+q) (by linarith : 1+q ≤ 2)
  linarith

private theorem monomial_series (z : ℂ) (hz : ‖z‖ < 1) (l : ℕ) :
    HasSum (fun j : ℕ => ((z^(j+1))^(l+1)).re / (j+1:ℕ))
      (-Real.log ‖1-z^(l+1)‖) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' (z := z^(l+1))
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by omega)))
  simp only [Complex.neg_re, Complex.log_re] at h
  apply h.congr_fun
  intro j
  rw [← Nat.cast_add_one, Complex.div_natCast_re, ← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem log_polynomial_series (q : ℝ) (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => (Complex.logTaylor (n+1) ((q:ℂ)*z^(j+1))).re / (j+1:ℕ))
      (∑ l ∈ Finset.range n, smoothingCoeff q (l+1) * (-Real.log ‖1-z^(l+1)‖)) := by
  have h := hasSum_sum (s := Finset.range n)
    (fun l _ => (monomial_series z hz l).mul_left (smoothingCoeff q (l+1)))
  apply h.congr_fun
  intro j
  rw [polynomial_real_part, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The real part of the logarithm of the product is bounded by the potential of
finitely many roots of unity. The only residual loss is the outer radial factor. -/
theorem finite_pole_majorant (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ n : ℕ, q^n / (1-q) ≤ ε/2 ∧ ∀ z : ℂ, ‖z‖ < 1 →
      Real.log ‖∏' j : ℕ+, (1+z^j.val)^((j.val:ℂ)⁻¹)‖ ≤
        ε * (-Real.log (1-‖z‖)) +
        ∑ l ∈ Finset.range n, smoothingCoeff q (l+1) * (-Real.log ‖1-z^(l+1)‖) := by
  obtain ⟨q,hq,hq',n,htail,hw⟩ := exists_weighted_majorant ε hε
  refine ⟨q,hq,hq',n,htail,fun z hz => ?_⟩
  have hLog := summable_logarithm_factors hz
  have hLog' : Summable (fun j : ℕ => Complex.log (1+z^(j+1)) / (j+1:ℕ)) :=
    (summable_pnat_iff_summable_succ (f := fun j : ℕ => Complex.log (1+z^j)/(j:ℂ))).mp hLog
  have hL := Complex.hasSum_re hLog'.hasSum
  simp only [Complex.div_natCast_re, Complex.log_re] at hL
  have hr : HasSum (fun j : ℕ => ‖z‖^(j+1)/(j+1:ℕ)) (-Real.log (1-‖z‖)) := by
    apply Complex.hasSum_ofReal.mp
    have h := Complex.hasSum_taylorSeries_neg_log' (z := (‖z‖:ℂ)) (by simpa using hz)
    simpa [Complex.ofReal_log (show 0 ≤ 1-‖z‖ by linarith)] using h
  have hR := (hr.mul_left ε).add (log_polynomial_series q n z hz)
  have hpoint := hL.summable.tsum_le_tsum (fun j => by
    have hh := div_le_div_of_nonneg_right
      (hw (z^(j+1)) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by omega)))
      (Nat.cast_nonneg (α := ℝ) (j+1))
    simpa only [norm_pow, add_div, mul_div_assoc] using hh) hR.summable
  rw [hL.tsum_eq, hR.tsum_eq] at hpoint
  rw [(hasProd_euler_product hz).tprod_eq, ← logarithm_lambert_series hz,
    tsum_pnat_eq_tsum_succ (f := fun j : ℕ => Complex.log (1+z^j)/(j:ℂ)),
    Complex.norm_exp, Real.log_exp]
  exact hpoint

/-- A pole majorant for the analytic function whose Taylor coefficients are the
OEIS recurrence. Both the primary and all secondary exponents are controlled
for the same finite polynomial and the same smoothing radius. -/
theorem productValue_finite_pole_majorant (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ n : ℕ,
      (∑ l ∈ Finset.range n, smoothingCoeff q (l+1)) ≤ Real.log 2 + ε/2 ∧
      (∀ m : ℕ, 2 ≤ m → ∀ k : ℕ,
        (∑ j ∈ Finset.range k, smoothingCoeff q (m*(j+1))) ≤ 1/3) ∧
      ∀ z : ℂ, ‖z‖ < 1 → Real.log ‖SeriesArc.productValue z‖ ≤
        ε * (-Real.log (1-‖z‖)) +
        ∑ l ∈ Finset.range n, smoothingCoeff q (l+1) * (-Real.log ‖1-z^(l+1)‖) := by
  obtain ⟨q,hq,hq',n,ht,h⟩ := finite_pole_majorant ε hε
  refine ⟨q,hq,hq',n,(primary_truncated_exponent_le q hq hq' n).trans (by linarith),
    (fun m hm k => secondary_truncated_exponent_le q hq hq'.le m hm k), ?_⟩
  intro z hz
  rw [SeriesArc.productValue_eq_tprod hz]
  exact h z hz

end A168243


end

/-! ## CircleGeometry -/
section


open Filter
open scoped Topology

namespace A168243

/-- A radial approach never makes the angular distance to a point on the circle collapse. -/
theorem circle_gap {r θ : ℝ} (hr : 1/2 ≤ r) (hθ : |θ| ≤ Real.pi) :
    |θ| / Real.pi ≤ ‖1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖ := by
  have hs : ‖1-(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖^2 = 1+r^2-2*r*Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp [Complex.normSq_eq_norm_sq, sq_abs, Complex.mul_re]
    ring
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
  have hπ := Real.pi_pos
  have hc : θ^2 / Real.pi^2 ≤ 1-Real.cos θ := by
    have ha : 0 ≤ θ^2 / Real.pi^2 := by positivity
    rw [div_mul_eq_mul_div, show 2 * θ^2 / Real.pi^2 = 2*(θ^2 / Real.pi^2) by ring] at hcos
    linarith only [hcos, ha]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hs, div_pow, sq_abs]
  nlinarith [sq_nonneg (r-1), mul_nonneg (show 0 ≤ 2*r-1 by linarith) (sub_nonneg.mpr (Real.cos_le_one θ))]

/-- At a root on the unit circle the normalized distance to a zero of 1−z^m
tends to its multiplicity-free slope m. -/
theorem root_gap_limit {ζ : ℂ} (hζ : ‖ζ‖ = 1) {m : ℕ} (hroot : ζ^m = 1) :
    Tendsto (fun z : ℂ => ‖1-z^m‖ / ‖z-ζ‖) (𝓝[≠] ζ) (𝓝 (m:ℝ)) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp ((hasDerivAt_id ζ).pow m)).norm
  simpa [slope_def_field, norm_div, norm_mul, norm_pow, hζ, hroot, norm_sub_rev (1:ℂ),
    Complex.norm_natCast] using h

/-- Every other factor stays uniformly away from zero near a nonroot. -/
theorem nonroot_gap {ζ : ℂ} {m : ℕ} (h : ζ^m ≠ 1) :
    ∀ᶠ z in 𝓝 ζ, ‖1-ζ^m‖/2 < ‖1-z^m‖ := by
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hc : Continuous (fun z : ℂ => ‖1-z^m‖) := by fun_prop
  exact hc.continuousAt.tendsto (lt_mem_nhds (by linarith))

end A168243
end

/-! ## LTSDevelopment.LocalPotential -/
section


/-! # Local singularities of a finite logarithmic potential -/

open Filter Topology

namespace A168243

/-- The finite potential in the global smoothing inequality. -/
noncomputable def polePotential (q : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  ∑ l ∈ Finset.range n, smoothingCoeff q (l+1) * (-Real.log ‖1-z^(l+1)‖)

/-- The weight attached to the roots of the individual factors that coincide at ζ. -/
noncomputable def localPoleWeight (q : ℝ) (n : ℕ) (ζ : ℂ) : ℝ :=
  ∑ l ∈ Finset.range n, if ζ^(l+1) = 1 then smoothingCoeff q (l+1) else 0

private theorem sum_multiples (m n : ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.range n, if m ∣ l+1 then f (l+1) else 0) =
      ∑ j ∈ Finset.range (n/m), f (m*(j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : m ∣ n+1
    · have hd := Nat.succ_div_of_dvd h
      rw [if_pos h, hd, Finset.sum_range_succ]
      have hm := Nat.div_mul_cancel h
      rw [hd, Nat.mul_comm] at hm
      rw [hm]
    · rw [if_neg h, Nat.succ_div_of_not_dvd h, add_zero]

theorem localPoleWeight_eq (q : ℝ) (n : ℕ) (ζ : ℂ) :
    localPoleWeight q n ζ = ∑ j ∈ Finset.range (n/orderOf ζ),
      smoothingCoeff q (orderOf ζ * (j+1)) := by
  unfold localPoleWeight
  simp only [← orderOf_dvd_iff_pow_eq_one]
  exact sum_multiples _ _ _

/-- The surviving exponent of any point other than the primary root is ≤1/3,
including boundary points where none of the finite factors vanish. -/
theorem localPoleWeight_secondary {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (n : ℕ) {ζ : ℂ} (hζ : ζ ≠ 1) : localPoleWeight q n ζ ≤ 1/3 := by
  rw [localPoleWeight_eq]
  by_cases h : orderOf ζ = 0
  · simp [h]
  · have h1 : orderOf ζ ≠ 1 := fun he => hζ (orderOf_eq_one_iff.mp he)
    exact secondary_truncated_exponent_le q hq hq' _ (by omega) _

theorem localPoleWeight_one {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    localPoleWeight q n 1 ≤ Real.log 2 + q^n/(1-q) := by
  simpa [localPoleWeight] using primary_truncated_exponent_le q hq hq' n

private theorem single_pole_regular {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun z : ℂ => (if ζ^k = 1 then Real.log ‖z-ζ‖ else 0) - Real.log ‖1-z^k‖)
      (𝓝[≠] ζ) (𝓝 (if ζ^k = 1 then -Real.log k else -Real.log ‖1-ζ^k‖)) := by
  by_cases he : ζ^k = 1
  · simp only [if_pos he]
    have hr := root_gap_limit hζ he
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    apply (hr.log hk'.ne').neg.congr'
    filter_upwards [hr.eventually_const_lt hk'] with z hz
    have hn : ‖1-z^k‖ ≠ 0 := by intro h; simp_all
    have hd : ‖z-ζ‖ ≠ 0 := by intro h; simp_all
    rw [Real.log_div hn hd]
    ring
  · simp only [if_neg he, zero_sub]
    have hc : Continuous (fun z : ℂ => ‖1-z^k‖) := by fun_prop
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    exact ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).log hn.ne').neg

/-- The only unbounded local contribution is the common logarithmic singularity.
The remainder has a finite limit even for tangential approach to the boundary. -/
theorem finite_potential_regular (q : ℝ) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ B : ℝ, Tendsto (fun z => polePotential q n z + localPoleWeight q n ζ * Real.log ‖z-ζ‖)
      (𝓝[≠] ζ) (𝓝 B) := by
  classical
  let v (i : ℕ) := if ζ^(i+1) = 1 then -Real.log (i+1:ℕ) else -Real.log ‖1-ζ^(i+1)‖
  refine ⟨∑ i ∈ Finset.range n, smoothingCoeff q (i+1) * v i, ?_⟩
  have ht := tendsto_finsetSum (Finset.range n) (fun i _ =>
    (single_pole_regular hζ (i+1) (by omega)).const_mul (smoothingCoeff q (i+1)))
  apply ht.congr'
  filter_upwards [] with z
  unfold polePotential localPoleWeight
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : ζ^(i+1) = 1 <;> simp [h] <;> ring

/-- Uniform local upper bound for applying the finite product majorant. -/
theorem finite_potential_local_bound (q : ℝ) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] ζ,
      polePotential q n z ≤ B - localPoleWeight q n ζ * Real.log ‖z-ζ‖ := by
  obtain ⟨b,h⟩ := finite_potential_regular q n hζ
  refine ⟨b+1, ?_⟩
  filter_upwards [h.eventually_lt_const (lt_add_one b)] with z hz
  linarith

/-- Local power bound on the actual coefficient-generating function, with a
uniform exponent for all secondary boundary points. -/
theorem productValue_local_power (ε : ℝ) (hε : 0 < ε) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, ‖z‖ < 1 → ‖z-ζ‖ < d →
      ‖SeriesArc.productValue z‖ ≤ C * (1-‖z‖)^(-ε) *
        ‖z-ζ‖^(-(if ζ = 1 then Real.log 2 + ε/2 else (1/3:ℝ))) := by
  classical
  obtain ⟨q,hq,hq',n,ht,h⟩ := finite_pole_majorant ε hε
  let s : ℝ := if ζ = 1 then Real.log 2 + ε/2 else 1/3
  have hs : localPoleWeight q n ζ ≤ s := by
    by_cases he : ζ = 1
    · subst ζ
      simpa [s] using (localPoleWeight_one hq hq' n).trans (by linarith : Real.log 2 + q^n/(1-q) ≤ Real.log 2 + ε/2)
    · simpa [s,he] using localPoleWeight_secondary hq hq'.le n he
  obtain ⟨b,hb⟩ := finite_potential_local_bound q n hζ
  obtain ⟨d, hd, hloc⟩ := Metric.mem_nhdsWithin_iff.mp hb
  refine ⟨Real.exp b, Real.exp_pos _, min 1 d, lt_min zero_lt_one hd, ?_⟩
  intro z hz hzd
  have he : z ≠ ζ := by intro H; rw [H,hζ] at hz; exact (lt_irrefl _ hz)
  have hz0 : 0 < ‖z-ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hbd : polePotential q n z ≤ b - localPoleWeight q n ζ * Real.log ‖z-ζ‖ :=
    hloc ⟨(show z ∈ Metric.ball ζ d by simpa [Metric.mem_ball, dist_eq_norm] using (lt_min_iff.mp hzd).2),
      (by simpa using he)⟩
  have hLog := h z hz
  rw [← SeriesArc.productValue_eq_tprod hz] at hLog
  change Real.log ‖SeriesArc.productValue z‖ ≤ ε * (-Real.log (1-‖z‖)) + polePotential q n z at hLog
  have hsgn := Real.log_nonpos hz0.le (lt_min_iff.mp hzd).1.le
  have hpow := mul_le_mul_of_nonpos_right hs hsgn
  have hbound : Real.log ‖SeriesArc.productValue z‖ ≤ b + Real.log (1-‖z‖)*(-ε) + Real.log ‖z-ζ‖*(-s) := by
    linarith
  have hf : 0 < ‖SeriesArc.productValue z‖ := by
    rw [SeriesArc.productValue_eq_exp_logarithm hz, Complex.norm_exp]
    exact Real.exp_pos _
  have hh := Real.exp_le_exp.mpr hbound
  rw [Real.exp_log hf, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos (sub_pos.mpr hz),
    ← Real.rpow_def_of_pos hz0] at hh
  exact hh

end A168243

end

/-! ## LTSDevelopment.AngularPotential -/
section


/-! # Local angular bounds for the coefficient-generating function -/

open Filter Topology

namespace A168243

private theorem angle_eq_zero_iff {a : ℝ} (ha : |a| ≤ Real.pi) :
    Complex.exp ((a:ℂ)*Complex.I) = 1 ↔ a = 0 := by
  constructor
  · intro he
    have h := circle_gap (r := 1) (by norm_num) ha
    simp [he] at h
    have hz : |a| ≤ 0 * Real.pi := (div_le_iff₀ Real.pi_pos).mp h
    exact abs_eq_zero.mp (le_antisymm (by simpa using hz) (abs_nonneg _))
  · rintro rfl
    simp

private theorem angular_distance {a θ r : ℝ} (h0 : 1/2 ≤ r) (h1 : r ≤ 1)
    (hθ : |θ-a| ≤ Real.pi) :
    |θ-a|/Real.pi ≤ ‖(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I) - Complex.exp ((a:ℂ)*Complex.I)‖ ∧
      ‖(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I) - Complex.exp ((a:ℂ)*Complex.I)‖ ≤ |θ-a| + (1-r) := by
  let u := Complex.exp (((θ-a:ℝ):ℂ)*Complex.I)
  let v := Complex.exp ((a:ℂ)*Complex.I)
  have huv : v*u = Complex.exp ((θ:ℂ)*Complex.I) := by
    dsimp [u,v]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  change _ ≤ ‖(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I) - v‖ ∧ _
  rw [← huv, show (r:ℂ)*(v*u)-v = v*((r:ℂ)*u-1) by ring, norm_mul, hv, one_mul, norm_sub_rev]
  refine ⟨circle_gap h0 hθ, ?_⟩
  have he : ‖1-u‖ ≤ |θ-a| := by
    rw [norm_sub_rev]
    simpa only [u, mul_comm (((θ-a:ℝ):ℂ)) Complex.I, Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ-a))
  rw [show 1-(r:ℂ)*u = (1-u)+(1-(r:ℂ))*u by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, hu, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr h1)]
  simpa only [Complex.ofReal_one] using add_le_add_left he (1-r)

/-- For each center on the extraction interval, a single constant and angular
radius work uniformly for all radii sufficiently close to one. -/
theorem productValue_local_angular (ε : ℝ) (hε : 0 < ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-Real.pi) Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), ∀ θ : ℝ,
      |θ-a| < δ → θ ≠ a →
      ‖SeriesArc.productValue ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖ ≤
        C * (1-r)^(-ε) * |θ-a|^(-(if a = 0 then Real.log 2+ε/2 else (1/3:ℝ))) := by
  let v := Complex.exp ((a:ℂ)*Complex.I)
  have hvc : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv : v = 1 ↔ a = 0 := angle_eq_zero_iff (abs_le.mpr ha)
  let s := if a = 0 then Real.log 2+ε/2 else (1/3:ℝ)
  have hs : 0 ≤ s := by dsimp [s]; split <;> positivity
  obtain ⟨C,hC,d,hd,h⟩ := productValue_local_power ε hε hvc
  have hδ : 0 < min (d/2) Real.pi := lt_min (by linarith) Real.pi_pos
  refine ⟨min (d/2) Real.pi, hδ, C * Real.pi^s, mul_pos hC (Real.rpow_pos_of_pos Real.pi_pos _), ?_⟩
  have hr1 : ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), r < 1 := self_mem_nhdsWithin
  have hr0 : ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), 1/2 < r := nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
  have hrd : ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), 1-d/2 < r := nhdsWithin_le_nhds (lt_mem_nhds (by linarith))
  filter_upwards [hr1,hr0,hrd] with r hr1 hr0 hrd
  intro θ hθ hne
  let z := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
  have hz : ‖z‖ = r := by simp only [z, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_of_nonneg (by linarith : 0 ≤ r)]
  have hgap := angular_distance hr0.le hr1.le (lt_min_iff.mp hθ).2.le
  change |θ-a|/Real.pi ≤ ‖z-v‖ ∧ ‖z-v‖ ≤ |θ-a| + (1-r) at hgap
  have hl := h z (by rw [hz]; exact hr1) (by linarith [hgap.2,(lt_min_iff.mp hθ).1])
  simp only [hz, hv] at hl
  change ‖SeriesArc.productValue z‖ ≤ C*(1-r)^(-ε)*‖z-v‖^(-s) at hl
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hpos Real.pi_pos) hgap.1 (neg_nonpos.mpr hs)
  rw [Real.div_rpow hpos.le Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, div_inv_eq_mul] at hpow
  apply hl.trans
  calc C*(1-r)^(-ε)*‖z-v‖^(-s) ≤ C*(1-r)^(-ε)*(|θ-a|^(-s)*Real.pi^s) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le (Real.rpow_nonneg (sub_nonneg.mpr hr1.le) _))
       _ = _ := by dsimp only [s]; ring

end A168243

end

/-! ## ProductMinorL2 -/
section


/-! The Euler product has uniformly controlled L² mass off a shrinking arc. -/
open Filter Topology Set

noncomputable section
namespace A168243

theorem productValue_minor_L2 (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Real.sqrt (AngularMass.minorMass δ (fun θ : ℝ =>
        ‖SeriesArc.productValue ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖^2)) ≤
      M * (1-r)^(-ε) * δ^(1/2-(Real.log 2+ε/2)) := by
  let F (r θ : ℝ) := SeriesArc.productValue ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))
  have hr' : ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 := self_mem_nhdsWithin
  have hr0 : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r := nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
  apply AngularMass.local_poles_L2 (F := F) (scale := fun r => (1-r)^(-ε))
      (Q := 1/3) (by linarith [Real.log_two_gt_d9]) (by norm_num)
  · filter_upwards [hr'] with r hr
    exact Real.rpow_nonneg (by linarith) _
  · filter_upwards [hr',hr0] with r hr hpos
    apply continuous_iff_continuousAt.mpr
    intro θ
    apply ContinuousAt.comp (g := SeriesArc.productValue)
    · apply AnalyticAt.continuousAt (𝕜 := ℂ) (SeriesArc.analyticAt_productValue ?_)
      simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_of_nonneg hpos.le] using hr
    · fun_prop
  · exact productValue_local_angular ε hε

end A168243

end
end

/-! ## LTSDevelopment.IndexedMinorMass -/
section


/-! # Product mass on the minor arcs of the Cauchy extraction circle -/

open Filter Topology

namespace A168243

/-- A uniform bound for the mass of the entire Euler product on the actual
extraction circles, with arbitrary ε loss in the circle radius. -/
theorem productValue_minor_L2_index (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Real.sqrt (AngularMass.minorMass δ (fun θ : ℝ =>
        ‖SeriesArc.productValue (SeriesArc.circlePoint n θ)‖^2)) ≤
        M * (n:ℝ)^ε * δ^(1/2-(Real.log 2+ε/2)) := by
  obtain ⟨C,hC,h⟩ := productValue_minor_L2 ε hε
  refine ⟨C*(2:ℝ)^ε, by positivity, ?_⟩
  filter_upwards [extraction_radius_tendsto.eventually h, eventually_gt_atTop 0] with n hn hpos
  intro δ hδ hδ'
  apply (hn δ hδ hδ').trans
  calc C * (1-Real.exp (-1/(n:ℝ)))^(-ε) * δ^(1/2-(Real.log 2+ε/2)) ≤
      C * ((2:ℝ)^ε*(n:ℝ)^ε) * δ^(1/2-(Real.log 2+ε/2)) := by
        gcongr
        exact extraction_radius_loss hε.le hpos
       _ = _ := by ring

end A168243

end

/-! ## LTSDevelopment.ProductDerivativeGrowth -/
section


open Filter A168243.AngularMass A168243.ArcErrors
open scoped Real Topology

noncomputable section
namespace A168243.SeriesArc

/-- Upper bound for the mass of the true angular derivative on the two outer arcs. -/
theorem product_derivative_minor_growth :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      minorMass (width n) (fun θ => ‖deriv (fun t => productValue (circlePoint n t)) θ‖) ≤
        D * (n : ℝ) ^ (1/2 + 3/1000 : ℝ) * (width n) ^ (1/2 - Real.log 2 - 1/1000) := by
  obtain ⟨K,hK,hdiv⟩ := divisorSeries_circle_energy (ε := 1/1000) (by norm_num) (by norm_num)
  obtain ⟨M,hM,hprod⟩ := productValue_minor_L2_index (2 / 1000) (by norm_num)
  refine ⟨2 * Real.sqrt K * M, by positivity, ?_⟩
  filter_upwards [hprod, eventually_ge_atTop (1 : ℕ)] with n hF hn
  have hn0 : 0 < n := hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by positivity
  have hw : 0 < width n := Real.rpow_pos_of_pos hn' _
  have hw1 : width n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hC := derivative_minorMass_schwarz n hn0 hw.le (hw1.trans (by linarith [Real.two_le_pi]))
  have hB := Real.sqrt_le_sqrt (hdiv n hn0)
  rw [Real.sqrt_mul hK.le, Real.sqrt_eq_rpow ((n : ℝ)^_), ← Real.rpow_mul hn'.le] at hB
  have hF' := hF (width n) hw hw1
  calc
    _ ≤ _ := hC
    _ ≤ 2 * (Real.sqrt K * (n : ℝ)^((1+2*(1/1000:ℝ))*(1/2))) *
        (M * (n : ℝ)^(2/1000 : ℝ) * (width n)^(1/2-(Real.log 2+(2/1000)/2))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) hF'
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [show (1/2-(Real.log 2+(2/1000)/2)) = 1/2-Real.log 2-1/1000 by ring]
      rw [show (1/2+3/1000:ℝ) = (1+2*(1/1000:ℝ))*(1/2)+2/1000 by norm_num,
        Real.rpow_add hn']
      ring

end A168243.SeriesArc

end
end

/-! ## ModelArc -/
section


noncomputable section
open MeasureTheory Filter
open scoped Topology Interval
namespace A168243.SeriesArc

/-- The comparison function restricted to the circle of radius r. -/
def angularModel (r ρ : ℝ) (θ : ℝ) : ℂ :=
  (1 - (r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I)) ^ (-(ρ:ℂ))

theorem angularModel_hasDerivAt {r ρ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    let z := (r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I)
    HasDerivAt (angularModel r ρ) ((ρ:ℂ) * (1-z)^((-(ρ+1):ℝ):ℂ) * (z*Complex.I)) θ := by
  let z := (r:ℂ) * Complex.exp ((θ:ℂ)*Complex.I)
  have hnorm : ‖z‖ = r := by
    rw [show z = _ from rfl, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]
  have hu : 1-z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    apply Or.inl
    simpa using sub_pos.mpr ((Complex.re_le_norm z).trans_lt (hnorm ▸ hr1))
  have hz : HasDerivAt (fun y : ℂ => (r:ℂ)*Complex.exp (y*Complex.I)) (z*Complex.I) (θ:ℂ) := by
    simpa only [z, id_eq, one_mul, mul_assoc] using!
      ((((hasDerivAt_id (θ:ℂ)).mul_const Complex.I).cexp).const_mul (r:ℂ))
  have h := ((hz.const_sub (1:ℂ)).cpow_const (c := -(ρ:ℂ)) hu).comp_ofReal
  apply h.congr_deriv
  dsimp only [z]
  push_cast
  ring

/-- Uniform estimate for the differentiated model off the central angle. -/
theorem angularModel_deriv_bound {r ρ θ : ℝ} (hr : 1/2 ≤ r) (hr1 : r < 1)
    (hρ : 0 < ρ) (hθ : θ ≠ 0) (hθπ : |θ| ≤ Real.pi) :
    ‖deriv (angularModel r ρ) θ‖ ≤ (ρ * Real.pi^(ρ+1)) * |θ|^(-(ρ+1)) := by
  let z := (r:ℂ) * Complex.exp ((θ:ℂ)*Complex.I)
  have hr0 : 0 ≤ r := by linarith
  have hnorm : ‖z‖ = r := by
    simp only [z,norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr0]
  have hgap : |θ| / Real.pi ≤ ‖1-z‖ := circle_gap hr hθπ
  have hθpos := abs_pos.mpr hθ
  have h := Real.rpow_le_rpow_of_nonpos (div_pos hθpos Real.pi_pos) hgap (show -(ρ+1) ≤ 0 by linarith)
  have hpower : (|θ| / Real.pi)^(-(ρ+1)) = |θ|^(-(ρ+1)) * Real.pi^(ρ+1) := by
    rw [Real.div_rpow hθpos.le Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le (ρ+1), div_inv_eq_mul]
  rw [hpower] at h
  rw [(angularModel_hasDerivAt hr0 hr1 θ).deriv]
  simp only [norm_mul, Complex.norm_cpow_real, Complex.norm_of_nonneg hρ.le, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg hr0]
  change ρ * ‖1-z‖^(-(ρ+1)) * r ≤ _
  calc
    _ ≤ ρ * (|θ|^(-(ρ+1)) * Real.pi^(ρ+1)) * 1 := by gcongr
    _ = _ := by ring

theorem angularModel_deriv_continuous {r ρ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Continuous (deriv (angularModel r ρ)) := by
  let z (θ : ℝ) := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
  have hz : Continuous z := by unfold z; fun_prop
  have hsl (θ : ℝ) : 1-z θ ∈ Complex.slitPlane := by
    have hnorm : ‖z θ‖ = r := by
      simp only [z, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]
    apply Complex.mem_slitPlane_iff.mpr
    apply Or.inl
    simpa using sub_pos.mpr ((Complex.re_le_norm _).trans_lt (hnorm ▸ hr1))
  have heq : deriv (angularModel r ρ) = fun θ => (ρ:ℂ) * (1-z θ)^((-(ρ+1):ℝ):ℂ) * (z θ*Complex.I) :=
    funext fun θ => (angularModel_hasDerivAt hr hr1 θ).deriv
  rw [heq]
  exact (continuous_const.mul ((continuous_const.sub hz).cpow continuous_const hsl)).mul
    (hz.mul continuous_const)

/-- Integrating the differentiated comparison function on the two outer arcs costs δ^(-ρ). -/
theorem angularModel_deriv_mass {r ρ δ : ℝ} (hr : 1/2 ≤ r) (hr1 : r < 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    AngularMass.minorMass δ (fun θ => ‖deriv (angularModel r ρ) θ‖) ≤
      (2 * Real.pi^(ρ+1)) * δ^(-ρ) := by
  let d (θ : ℝ) := ‖deriv (angularModel r ρ) θ‖
  let g (θ : ℝ) := |θ|^(-(ρ+1))
  let K := ρ * Real.pi^(ρ+1)
  have hK : 0 ≤ K := mul_nonneg hρ.le (Real.rpow_nonneg Real.pi_pos.le _)
  have hd : Continuous d := (angularModel_deriv_continuous (r:=r) (ρ:=ρ) (by linarith) hr1).norm
  have hone (l u : ℝ) (hlu : l ≤ u) (hp : ∀ x ∈ Set.Icc l u, δ ≤ |x| ∧ |x| ≤ Real.pi) :
      (∫ x in l..u, d x) ≤ K * ∫ x in l..u, g x := by
    have hg : IntervalIntegrable g volume l u := by
      apply ContinuousOn.intervalIntegrable
      refine continuous_abs.continuousOn.rpow_const ?_
      intro x hx
      rw [Set.uIcc_of_le hlu] at hx
      exact Or.inl (hδ.trans_le (hp x hx).1).ne'
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlu (hd.intervalIntegrable ..) (hg.const_mul K)
    intro x hx
    exact angularModel_deriv_bound hr hr1 hρ (abs_pos.mp (hδ.trans_le (hp x hx).1)) (hp x hx).2
  have hL := hone (-Real.pi) (-δ) (by linarith) (fun x hx => by
    rw [abs_of_nonpos (by linarith [hx.2] : x ≤ 0)]; constructor <;> linarith [hx.1,hx.2])
  have hR := hone δ Real.pi hδπ (fun x hx => by
    rw [abs_of_nonneg (hδ.le.trans hx.1)]; exact hx)
  have hraw := AngularMass.origin_mass_bound (p:=ρ+1) (by linarith) hδ hδπ
  change (∫ x in -Real.pi..-δ, g x) + (∫ x in δ..Real.pi, g x) ≤ _ at hraw
  change (∫ x in -Real.pi..-δ, d x) + (∫ x in δ..Real.pi, d x) ≤ _
  calc
    _ ≤ K * ((∫ x in -Real.pi..-δ, g x) + (∫ x in δ..Real.pi, g x)) := by
      rw [mul_add]; exact add_le_add hL hR
    _ ≤ _ := (mul_le_mul_of_nonneg_left hraw hK).trans_eq (by
      dsimp only [K]
      rw [show 1-(ρ+1) = -ρ by ring, show ρ+1-1 = ρ by ring]
      field_simp)

/-- The term for any complex amplitude on the exact Cauchy circle used for c(n). -/
theorem angularModel_deriv_mass_at (A : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (hn : 2 ≤ n) :
    AngularMass.minorMass (ArcErrors.width n)
        (fun θ => ‖A * deriv (angularModel (Real.exp (-1/(n:ℝ))) ρ) θ‖) ≤
      (‖A‖ * (2*Real.pi^(ρ+1))) * (ArcErrors.width n)^(-ρ) := by
  let r := Real.exp (-1/(n:ℝ))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hr : 1/2 ≤ r := by
    have hq : (-1:ℝ)/n ≥ -1/2 := (le_div_iff₀ hnp).2 (by linarith)
    linarith only [hq, Real.add_one_le_exp (-1/(n:ℝ))]
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hnp)
  have hw : 0 < ArcErrors.width n := Real.rpow_pos_of_pos hnp _
  have hw1 : ArcErrors.width n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have H := angularModel_deriv_mass hr hr1 hρ hw (hw1.trans (by linarith only [Real.two_le_pi]))
  have H' := mul_le_mul_of_nonneg_left H (norm_nonneg A)
  simpa only [AngularMass.minorMass, norm_mul, intervalIntegral.integral_const_mul, mul_add,
    mul_assoc] using H'

end A168243.SeriesArc

end
end

/-! ## LTSDevelopment.MinorMagnitude -/
section


/-! Bounds for each of the two terms in the Cauchy integration by parts. -/
noncomputable section
open MeasureTheory A168243.ArcErrors

namespace A168243.SeriesArc

private theorem phase_norm (n : ℕ) (θ : ℝ) : ‖angularPhase n θ‖ = 1 := by
  simp [angularPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem normalized_bound (X : ℂ) (n : ℕ) (B : ℝ) (h : ‖X‖ ≤ B) :
    |(Real.exp 1/(2*Real.pi)) * (X / (-(n:ℂ)*Complex.I)).re| ≤
      (Real.exp 1/(2*Real.pi)/n)*B := by
  let K := Real.exp 1/(2*Real.pi)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  change |K * _| ≤ K / n * B
  rw [abs_mul, abs_of_nonneg hk]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hk).trans
  simp only [norm_div, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_I, mul_one]
  calc K * (‖X‖/n) ≤ K*(B/n) := by gcongr
       _ = _ := by ring

theorem boundaryPart_abs_le (n : ℕ) (_hn : 2 ≤ n) :
    |boundaryPart n| ≤ (Real.exp 1 / (2*Real.pi) / n) *
      (‖angularDifference n (-width n)‖+‖angularDifference n (width n)‖) := by
  unfold boundaryPart
  apply normalized_bound
  exact (norm_sub_le _ _).trans (by simp only [norm_mul, phase_norm, one_mul, le_refl])

theorem derivativePart_abs_le (n : ℕ) (hn : 2 ≤ n) :
    |derivativePart n| ≤ (Real.exp 1 / (2*Real.pi) / n) *
      (AngularMass.minorMass (width n) (fun θ => ‖deriv (fun t => productValue (circlePoint n t)) θ‖) +
       AngularMass.minorMass (width n) (fun θ => ‖(amplitude:ℂ) *
          deriv (angularModel (Real.exp (-1/(n:ℝ))) (Real.log 2)) θ‖)) := by
  let r := Real.exp (-1/(n:ℝ))
  let F (t : ℝ) := productValue (circlePoint n t)
  let G := angularModel r (Real.log 2)
  let A := (amplitude:ℂ)
  let d := width n
  let w (t : ℝ) := angularPhase n t * deriv (angularDifference n) t
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hnr1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hnr)
  have hdπ : d ≤ Real.pi := (Real.rpow_le_one_of_one_le_of_nonpos hnr1 (by norm_num : -(3/4:ℝ) ≤ 0)).trans
      (by linarith only [Real.two_le_pi])
  have heq (t : ℝ) : deriv (angularDifference n) t = deriv F t - A * deriv G t := by
    have hf := (angularProduct_hasDerivAt n hn0 t).differentiableAt.hasDerivAt
    have hg := (angularModel_hasDerivAt (ρ := Real.log 2) hr hr1 t).differentiableAt.hasDerivAt
    exact (hf.sub (hg.const_mul A)).deriv
  have hg : Continuous (fun t => A * deriv G t) :=
    continuous_const.mul (angularModel_deriv_continuous (ρ:=Real.log 2) hr hr1)
  have hf : Continuous (deriv F) := by
    have he : deriv F = fun t => deriv (angularDifference n) t + A * deriv G t :=
      funext fun t => sub_eq_iff_eq_add.mp (heq t).symm
    rw [he]
    exact ((contDiff_angularDifference n hn0).continuous_deriv (by norm_num)).add hg
  have hlocal (l u : ℝ) (hu : l ≤ u) :
      ‖∫ t in l..u, w t‖ ≤ (∫ t in l..u, ‖deriv F t‖) + ∫ t in l..u, ‖A * deriv G t‖ := by
    apply (intervalIntegral.norm_integral_le_integral_norm hu).trans
    rw [← intervalIntegral.integral_add (hf.norm.intervalIntegrable ..) (hg.norm.intervalIntegrable ..)]
    have hphase : Continuous (angularPhase n) := by unfold angularPhase; fun_prop
    have hw : Continuous w := hphase.mul ((contDiff_angularDifference n hn0).continuous_deriv (by norm_num))
    apply intervalIntegral.integral_mono_on hu (hw.norm.intervalIntegrable ..) ((hf.norm.add hg.norm).intervalIntegrable ..)
    intro t _
    change ‖angularPhase n t * deriv (angularDifference n) t‖ ≤ _
    rw [norm_mul, phase_norm, one_mul, heq]
    exact norm_sub_le _ _
  unfold derivativePart
  dsimp only
  rw [neg_mul, abs_neg]
  apply normalized_bound
  have hL := hlocal (-Real.pi) (-d) (neg_le_neg hdπ)
  have hR := hlocal d Real.pi hdπ
  apply (norm_add_le _ _).trans
  change _ ≤ AngularMass.minorMass d (fun t => ‖deriv F t‖) + AngularMass.minorMass d (fun t => ‖A * deriv G t‖)
  unfold AngularMass.minorMass
  linarith only [hL,hR]

end A168243.SeriesArc
end
end

/-! ## LTSDevelopment.OuterEstimate -/
section


/-! Comparing the endpoint and differentiated outer-arc terms on their
respective power scales. -/

open Filter Asymptotics A168243.ArcErrors A168243.AngularMass
open scoped Topology Real
noncomputable section

namespace A168243.SeriesArc

private theorem model_mass_scale {n : ℕ} (hn : 1 ≤ n) :
    (width n)^(-(Real.log 2)) ≤
      (n : ℝ) ^ (1/2+3/1000 : ℝ) * (width n)^(1/2-(Real.log 2)-1/1000) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := zero_lt_one.trans_le h
  dsimp only [width,scale]
  rw [← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le h
  linarith

private theorem outer_estimate_aux
    (endpoint : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖angularDifference n (-width n)‖ + ‖angularDifference n (width n)‖ ≤ C * (width n)^(-(Real.log 2)))
    (hBoundary : ∀ n : ℕ, 2 ≤ n → |boundaryPart n| ≤ (Real.exp 1 / (2*Real.pi) / n) *
        (‖angularDifference n (-width n)‖ + ‖angularDifference n (width n)‖))
    (hDeriv : ∀ n : ℕ, 2 ≤ n → |derivativePart n| ≤ (Real.exp 1 / (2*Real.pi) / n) *
        (minorMass (width n) (fun θ => ‖deriv (fun t => productValue (circlePoint n t)) θ‖) +
         minorMass (width n) (fun θ => ‖(amplitude : ℂ) *
           deriv (angularModel (Real.exp (-1/(n:ℝ))) (Real.log 2)) θ‖))) :
    OMA.R_oeis_a168243_R1.H2 := by
  obtain ⟨C,hC,hE⟩ := endpoint
  obtain ⟨D,hD,hF⟩ := product_derivative_minor_growth
  let K := Real.exp 1 / (2*Real.pi)
  let M := ‖(amplitude : ℂ)‖ * (2 * Real.pi ^ ((Real.log 2) + 1))
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨boundaryPart, derivativePart, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact outer_parts n hn
  · apply IsBigO.of_bound (K*C)
    filter_upwards [hE,eventually_ge_atTop (2 : ℕ)] with n hE' hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hw : 0 < width n := Real.rpow_pos_of_pos hn' _
    have hpow := Real.rpow_nonneg hw.le (-(Real.log 2))
    rw [Real.norm_eq_abs, scale, Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
    calc
      |boundaryPart n| ≤ _ := hBoundary n hn
      _ ≤ (K/(n:ℝ)) * (C * (width n)^(-(Real.log 2))) :=
        mul_le_mul_of_nonneg_left hE' (div_nonneg hK.le hn'.le)
      _ = _ := by ring
  · apply IsBigO.of_bound (K*(D+M))
    filter_upwards [hF,eventually_ge_atTop (2 : ℕ)] with n hF' hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hw : 0 < width n := Real.rpow_pos_of_pos hn' _
    have hmod := angularModel_deriv_mass_at (amplitude : ℂ) (Real.log_pos (by norm_num : 1<(2:ℝ))) n hn
    have hm := hmod.trans (mul_le_mul_of_nonneg_left (model_mass_scale (n:=n) (by omega)) hM)
    have hsum := add_le_add hF' hm
    have hpow : (n:ℝ)^(-1/2+3/1000 : ℝ) = (n:ℝ)⁻¹ * (n:ℝ)^(1/2+3/1000 : ℝ) := by
      rw [show (-1/2+3/1000:ℝ) = -1 + (1/2+3/1000) by ring, Real.rpow_add hn', Real.rpow_neg_one]
    rw [Real.norm_eq_abs, scale, Real.norm_of_nonneg (by positivity)]
    calc
      |derivativePart n| ≤ _ := hDeriv n hn
      _ ≤ (K / (n:ℝ)) * _ := mul_le_mul_of_nonneg_left hsum (div_nonneg hK.le hn'.le)
      _ = _ := by rw [hpow]; ring

/-- Unconditional bound for the two complementary arcs in the A168243 coefficient formula. -/
theorem outer_estimate : OMA.R_oeis_a168243_R1.H2 :=
  outer_estimate_aux endpoint_estimate boundaryPart_abs_le derivativePart_abs_le

end A168243.SeriesArc

end
end

/-! ## Main -/
section


/-- Kotešovec's logarithmic asymptotic for the coefficients in OEIS A168243. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a168243.main :=
  OMA.R_oeis_a168243_R1.main A168243.SeriesArc.central_bound A168243.SeriesArc.outer_estimate
end
