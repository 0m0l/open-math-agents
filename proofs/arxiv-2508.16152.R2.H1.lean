import OMAReductions.R_arxiv_2508_16152_R2

-- Credit: @longvvy

/-!
# Proof of `arxiv-2508.16152.R2.H1`: Weak magnetic field ground-state minimization by the square

For `1 < a`, `0 < B ≤ 1`, and `a^2 + a⁻¹^2 < 2 + B^2 / (8 * π^2)`, we prove
`lowestEigenvalue 1 B ≤ lowestEigenvalue a B`.

Proof architecture (completely elementary — no Fourier series or spectral theorem):
1. **1D endpoint Poincaré via FTC + Cauchy-Schwarz (`l2_le_32_of_zero_endpoints`)**:
   Any smooth `g : ℝ → ℂ` with `g a = g b = 0` on `[a, b]` of length `b - a ≤ 1/2` satisfies
   `32 * ∫_a^b ‖g‖^2 ≤ ∫_a^b ‖g'‖^2`.
2. **Symmetry-enforced 2D Dirichlet lower bound (`grad_ge_32_of_inv_odd_or_rot_anti`)**:
   - If `v(-x, -y) = -v(x, y)` (inversion-odd), splitting into `x`-odd and `x`-even (`y`-odd) parts
     gives `32 * mass v ≤ ∫ (‖∂_x v‖^2 + ‖∂_y v‖^2)`.
   - If `v(-y, x) = -v(x, y)` and `v(-x, -y) = v(x, y)` (quarter-turn antisymmetric), the `x`-odd
     part vanishes on `x = 0` while the `x`-even part vanishes on both diagonals `y = ±x`; slicing
     the regions `|x| < |y|` vertically and `|y| < |x|` horizontally (each segment of length
     `1/2 - |·| ≤ 1/2`) yields `32 * mass v ≤ ∫ (‖∂_x v‖^2 + ‖∂_y v‖^2)`.
   - Pointwise magnetic perturbation (`‖z + w‖^2 ≥ (9/10)‖z‖^2 - 9‖w‖^2`) with `|A|^2 ≤ B^2/8 ≤ 1/8`
     immediately gives `Q(1, B, v) ≥ 27 * mass v` for both subspaces.
3. **Inversion & Quarter-Turn Orthogonal Decomposition**:
   - Any admissible `u` splits into inversion-even `u_ev` and inversion-odd `u_od` with
     `Q(a, B, u) = Q(a, B, u_ev) + Q(a, B, u_od)`. Since `a^2 + a⁻¹^2 < 2 + 1/(8π^2)`,
     `a⁻¹^2 * 27 > 2π^2 + 1/8 ≥ λ₁(1, B)`, settling `u_od`.
   - On `u_ev`, splitting into `R`-symmetric `u_+` and `R`-antisymmetric `u_-` (`R u(x,y) = u(-y,x)`)
     gives `E_x(u_±) = E_y(u_±) = Q_± / 2` and `E_x(u_ev) - E_y(u_ev) = 4 Re Ẽ_x(u_+, u_-)` where
     `Ẽ_x(f, g) = ⟨magneticX B f, magneticX B g⟩ - π^2 ⟨f, g⟩` is positive semidefinite
     (by `magneticX_integral_ge`) and `⟨u_+, u_-⟩ = 0`.
   - Cauchy-Schwarz for `Ẽ_x` yields `(E_x(u_ev) - E_y(u_ev))^2 ≤ 4 (Q_+ - 2π^2 m_+)(Q_- - 2π^2 m_-)`,
     and the resulting quadratic discriminant inequality closes with massive margin (`27 ≫ 2π^2 + 1/8`).
-/

open MeasureTheory Set Filter
open scoped ContDiff Real

namespace OMA.P_arxiv_2508_16152_R2_H1

open OMA.S_arxiv_2508_16152 OMA.R_arxiv_2508_16152_R2

/-! ### Part 1: Elementary 1D FTC + Cauchy-Schwarz Poincaré inequality -/

private lemma integral_sq_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, (f s) ^ 2 := by
  have hi1 : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable
  have hi2 : IntervalIntegrable (fun s => (f s) ^ 2) volume a b := (hf.pow 2).continuousOn.intervalIntegrable
  have hquad : ∀ t : ℝ, 0 ≤ (b - a) * t ^ 2 - 2 * (∫ s in a..b, f s) * t + ∫ s in a..b, (f s) ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ s in a..b, (t - f s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
    have hexp : (fun s => (t - f s) ^ 2) = fun s => t ^ 2 - 2 * t * f s + (f s) ^ 2 := by
      ext s; ring
    rw [hexp] at hnn
    have hsub : IntervalIntegrable (fun s => t ^ 2 - 2 * t * f s) volume a b :=
      intervalIntegrable_const.sub (hi1.const_mul (2 * t))
    rw [intervalIntegral.integral_add hsub hi2,
      intervalIntegral.integral_sub intervalIntegrable_const (hi1.const_mul (2 * t)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have h0 := hquad ((∫ s in a..b, f s) / (b - a))
    have hmul : 0 ≤ (b - a) * ((b - a) * ((∫ s in a..b, f s) / (b - a)) ^ 2 -
        2 * (∫ s in a..b, f s) * ((∫ s in a..b, f s) / (b - a)) +
        ∫ s in a..b, (f s) ^ 2) := mul_nonneg hpos.le h0
    have hne : b - a ≠ 0 := hpos.ne'
    have hsimp : (b - a) * ((b - a) * ((∫ s in a..b, f s) / (b - a)) ^ 2 -
        2 * (∫ s in a..b, f s) * ((∫ s in a..b, f s) / (b - a)) +
        ∫ s in a..b, (f s) ^ 2) =
        (b - a) * (∫ s in a..b, (f s) ^ 2) - (∫ s in a..b, f s) ^ 2 := by
      field_simp [hne]; ring
    linarith

private lemma l2_le_deriv_left {a m : ℝ} (ham : a ≤ m) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hga : g a = 0) :
    ∫ t in a..m, ‖g t‖ ^ 2 ≤ ((m - a) ^ 2 / 2) * ∫ s in a..m, ‖deriv g s‖ ^ 2 := by
  have hg_cont : Continuous g := hg.continuous
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hnorm_dg : Continuous (fun s => ‖deriv g s‖) := continuous_norm.comp hdg_cont
  have hpt : ∀ t ∈ Icc a m, ‖g t‖ ^ 2 ≤ (t - a) * ∫ s in a..m, ‖deriv g s‖ ^ 2 := by
    intro t ⟨hat, htm⟩
    have hftc : ∫ s in a..t, deriv g s = g t - g a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro s _
        exact (hg.differentiable (by simp)).differentiableAt.hasDerivAt
      · exact hdg_cont.continuousOn.intervalIntegrable
    rw [hga, sub_zero] at hftc
    have hnorm : ‖g t‖ ≤ ∫ s in a..t, ‖deriv g s‖ := by
      rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hat
    have hsq1 : ‖g t‖ ^ 2 ≤ (∫ s in a..t, ‖deriv g s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := integral_sq_le_mul_integral_sq hat hnorm_dg
    have hmono : ∫ s in a..t, ‖deriv g s‖ ^ 2 ≤ ∫ s in a..m, ‖deriv g s‖ ^ 2 := by
      have h1 : IntervalIntegrable (fun s => ‖deriv g s‖ ^ 2) volume a t :=
        (hnorm_dg.pow 2).continuousOn.intervalIntegrable
      have h2 : IntervalIntegrable (fun s => ‖deriv g s‖ ^ 2) volume t m :=
        (hnorm_dg.pow 2).continuousOn.intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hnn : 0 ≤ ∫ s in t..m, ‖deriv g s‖ ^ 2 :=
        intervalIntegral.integral_nonneg htm fun s _ => sq_nonneg _
      linarith
    have hta : 0 ≤ t - a := sub_nonneg.mpr hat
    nlinarith
  have hiL : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a m :=
    ((continuous_norm.comp hg_cont).pow 2).continuousOn.intervalIntegrable
  have hiR : IntervalIntegrable (fun t => (t - a) * ∫ s in a..m, ‖deriv g s‖ ^ 2) volume a m :=
    ((continuous_id.sub continuous_const).mul continuous_const).continuousOn.intervalIntegrable
  have hint := intervalIntegral.integral_mono_on ham hiL hiR hpt
  rw [intervalIntegral.integral_mul_const] at hint
  have hlin : ∫ t in a..m, (t - a) = (m - a) ^ 2 / 2 := by
    have hderiv : ∀ x ∈ uIcc a m, HasDerivAt (fun t : ℝ => (t - a) ^ 2 / 2) (x - a) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
      have h2 : HasDerivAt (fun t : ℝ => (t - a) ^ 2 / 2) (((2 : ℕ) : ℝ) * (x - a) ^ (2 - 1) * 1 / 2) x :=
        (h1.pow 2).div_const 2
      simpa [show ((2 : ℕ) : ℝ) * (x - a) ^ (2 - 1) * 1 / 2 = x - a by norm_num] using h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.sub continuous_const).continuousOn.intervalIntegrable
    simpa using hftc
  rw [hlin] at hint
  exact hint

private lemma l2_le_deriv_right {m b : ℝ} (hmb : m ≤ b) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgb : g b = 0) :
    ∫ t in m..b, ‖g t‖ ^ 2 ≤ ((b - m) ^ 2 / 2) * ∫ s in m..b, ‖deriv g s‖ ^ 2 := by
  let h : ℝ → ℂ := fun t => g (-t)
  have hh : ContDiff ℝ ∞ h := hg.comp contDiff_neg
  have hha : h (-b) = 0 := by simp [h, hgb]
  have hbound := l2_le_deriv_left (neg_le_neg hmb) hh hha
  have hdh : ∀ s, deriv h s = -deriv g (-s) := fun s => by
    have h1 : HasDerivAt g (deriv g (-s)) (-s) :=
      (hg.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id s).neg
    change deriv (g ∘ Neg.neg) s = -deriv g (-s)
    simpa [neg_one_smul] using (h1.scomp s h2).deriv
  have hL : ∫ t in (-b)..(-m), ‖h t‖ ^ 2 = ∫ t in m..b, ‖g t‖ ^ 2 := by
    simpa [h] using intervalIntegral.integral_comp_neg (fun t => ‖g t‖ ^ 2) (a := -b) (b := -m)
  have hR : ∫ s in (-b)..(-m), ‖deriv h s‖ ^ 2 = ∫ s in m..b, ‖deriv g s‖ ^ 2 := by
    have hfn : (fun s => ‖deriv h s‖ ^ 2) = fun s => ‖deriv g (-s)‖ ^ 2 := by
      ext s; rw [hdh s, norm_neg]
    rw [hfn]
    simpa using intervalIntegral.integral_comp_neg (fun s => ‖deriv g s‖ ^ 2) (a := -b) (b := -m)
  rw [hL, hR] at hbound
  have hlen : (-m - -b) ^ 2 / 2 = (b - m) ^ 2 / 2 := by ring
  rwa [hlen] at hbound

private lemma l2_le_32_of_zero_endpoints {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1 / 2)
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hga : g a = 0) (hgb : g b = 0) :
    32 * ∫ t in a..b, ‖g t‖ ^ 2 ≤ ∫ s in a..b, ‖deriv g s‖ ^ 2 := by
  let m := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hL := l2_le_deriv_left ham hg hga
  have hR := l2_le_deriv_right hmb hg hgb
  have hcont_g : Continuous (fun t => ‖g t‖ ^ 2) := (continuous_norm.comp hg.continuous).pow 2
  have hcont_dg : Continuous (fun s => ‖deriv g s‖ ^ 2) :=
    (continuous_norm.comp (hg.continuous_deriv (by simp))).pow 2
  have hcomb : ∫ t in a..b, ‖g t‖ ^ 2 ≤ ((b - a) ^ 2 / 8) * ∫ s in a..b, ‖deriv g s‖ ^ 2 := by
    have hg_add := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := a) (b := m) (c := b)
      hcont_g.continuousOn.intervalIntegrable hcont_g.continuousOn.intervalIntegrable
    have hdg_add := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := a) (b := m) (c := b)
      hcont_dg.continuousOn.intervalIntegrable hcont_dg.continuousOn.intervalIntegrable
    have hm1 : (m - a) ^ 2 / 2 = (b - a) ^ 2 / 8 := by dsimp [m]; ring
    have hm2 : (b - m) ^ 2 / 2 = (b - a) ^ 2 / 8 := by dsimp [m]; ring
    rw [hm1] at hL; rw [hm2] at hR
    rw [← hg_add, ← hdg_add, mul_add]
    exact add_le_add hL hR
  have hnn : 0 ≤ ∫ s in a..b, ‖deriv g s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsq : (b - a) ^ 2 / 8 ≤ 1 / 32 := by nlinarith
  nlinarith

/-! ### Part 2: Unit-square symmetries, support closures, and magnetic derivatives -/

private def rotCLE : Plane ≃L[ℝ] Plane :=
  { toFun := fun p => (-p.2, p.1)
    invFun := fun p => (p.2, -p.1)
    left_inv := fun ⟨_, _⟩ => by simp
    right_inv := fun ⟨_, _⟩ => by simp
    map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext <;> simp [add_comm]
    map_smul' := fun _ ⟨_, _⟩ => by ext <;> simp
    continuous_toFun := continuous_snd.neg.prodMk continuous_fst
    continuous_invFun := continuous_snd.prodMk continuous_fst.neg }

private def invCLE : Plane ≃L[ℝ] Plane :=
  { toFun := fun p => (-p.1, -p.2)
    invFun := fun p => (-p.1, -p.2)
    left_inv := fun ⟨_, _⟩ => by simp
    right_inv := fun ⟨_, _⟩ => by simp
    map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext <;> simp [add_comm]
    map_smul' := fun _ ⟨_, _⟩ => by ext <;> simp
    continuous_toFun := continuous_fst.neg.prodMk continuous_snd.neg
    continuous_invFun := continuous_fst.neg.prodMk continuous_snd.neg }

private def negXCLE : Plane ≃L[ℝ] Plane :=
  { toFun := fun p => (-p.1, p.2)
    invFun := fun p => (-p.1, p.2)
    left_inv := fun ⟨_, _⟩ => by simp
    right_inv := fun ⟨_, _⟩ => by simp
    map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext <;> simp [add_comm]
    map_smul' := fun _ ⟨_, _⟩ => by ext <;> simp
    continuous_toFun := continuous_fst.neg.prodMk continuous_snd
    continuous_invFun := continuous_fst.neg.prodMk continuous_snd }

private lemma setIntegral_unitSquare_inv {f : Plane → ℝ} (hf : Continuous f) :
    ∫ p in unitSquare, f (-p.1, -p.2) = ∫ p in unitSquare, f p := by
  have h1 := setIntegral_unitSquare_rot hf
  have h2 := setIntegral_unitSquare_rot (hf.comp rotCLE.continuous)
  have heq : (fun p : Plane => (f ∘ rotCLE) (-p.2, p.1)) = fun p : Plane => f (-p.1, -p.2) := by
    ext ⟨x, y⟩; simp [rotCLE]
  rw [heq] at h2
  exact h2.trans h1

private lemma setIntegral_unitSquare_negX {f : Plane → ℝ} (hf : Continuous f) :
    ∫ p in unitSquare, f (-p.1, p.2) = ∫ p in unitSquare, f p := by
  have hint1 : IntegrableOn (fun p : Plane => f (-p.1, p.2)) unitSquare volume :=
    integrableOn_unitSquare_of_continuous (hf.comp negXCLE.continuous)
  have hint2 : IntegrableOn f unitSquare volume := integrableOn_unitSquare_of_continuous hf
  have hvol : (volume : Measure Plane) = volume.prod volume := rfl
  rw [unitSquare, hvol, MeasureTheory.setIntegral_prod _ hint1, MeasureTheory.setIntegral_prod _ hint2]
  have hs1 : Integrable (Function.uncurry fun x y : ℝ => f (-x, y))
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint1
  have hs2 : Integrable (Function.uncurry fun x y : ℝ => f (x, y))
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint2
  rw [MeasureTheory.integral_integral_swap hs1, MeasureTheory.integral_integral_swap hs2]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
  rw [integral_Ioo_eq_intervalIntegral, integral_Ioo_eq_intervalIntegral]
  have h := intervalIntegral.integral_comp_neg (fun x => f (x, y)) (a := -(1 : ℝ) / 2) (b := 1 / 2)
  have ha : -(1 / 2 : ℝ) = -(1 : ℝ) / 2 := by ring
  have hb : -(-(1 : ℝ) / 2) = 1 / 2 := by ring
  rwa [ha, hb] at h

private lemma norm_add_sq_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (starRingEnd ℂ z * w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_add_sq_ge_nine_tenths (z w : ℂ) :
    (9 / 10 : ℝ) * ‖z‖ ^ 2 - 9 * ‖w‖ ^ 2 ≤ ‖z + w‖ ^ 2 := by
  have htri1 : ‖z‖ - ‖w‖ ≤ ‖z + w‖ := by
    have := norm_add_le (z + w) (-w); simp at this; linarith
  have htri2 : ‖w‖ - ‖z‖ ≤ ‖z + w‖ := by
    have := norm_add_le (z + w) (-z); simp at this; linarith
  have h1 : (‖z‖ - ‖w‖) ^ 2 ≤ ‖z + w‖ ^ 2 := by
    by_cases h : 0 ≤ ‖z‖ - ‖w‖
    · exact pow_le_pow_left₀ h htri1 2
    · have : (‖w‖ - ‖z‖) ^ 2 ≤ ‖z + w‖ ^ 2 := pow_le_pow_left₀ (by linarith) htri2 2
      linarith
  have h2 : 0 ≤ (‖z‖ - 10 * ‖w‖) ^ 2 / 10 := by positivity
  nlinarith

private lemma zero_of_tsupport_unitSquare {u : Plane → ℂ} (hu_supp : tsupport u ⊆ unitSquare)
    {p : Plane} (hp : p ∉ unitSquare) : u p = 0 := by
  by_contra hne
  exact hp (hu_supp (subset_tsupport u hne))

private lemma tsupport_add_subset_unitSquare {u v : Plane → ℂ}
    (hu : tsupport u ⊆ unitSquare) (hv : tsupport v ⊆ unitSquare) :
    tsupport (fun p => u p + v p) ⊆ unitSquare :=
  (tsupport_add (f := u) (g := v)).trans (union_subset hu hv)

private lemma tsupport_sub_subset_unitSquare {u v : Plane → ℂ}
    (hu : tsupport u ⊆ unitSquare) (hv : tsupport v ⊆ unitSquare) :
    tsupport (fun p => u p - v p) ⊆ unitSquare := by
  have hneg : tsupport (fun p => -v p) ⊆ unitSquare := by
    change tsupport (-v) ⊆ unitSquare
    rwa [tsupport_neg]
  have hEq : (fun p => u p - v p) = fun p => u p + (-v p) := by ext p; ring
  rw [hEq]
  exact tsupport_add_subset_unitSquare hu hneg

private lemma tsupport_const_mul_subset {c : ℂ} {u : Plane → ℂ} (hu : tsupport u ⊆ unitSquare) :
    tsupport (fun p => c * u p) ⊆ unitSquare :=
  (tsupport_smul_subset_right (fun _ : Plane => c) u).trans hu

private lemma hasCompactSupport_of_tsupport_unitSquare {u : Plane → ℂ}
    (hu : tsupport u ⊆ unitSquare) : HasCompactSupport u := by
  have hsub : unitSquare ⊆ Icc (-(1 : ℝ) / 2) (1 / 2) ×ˢ Icc (-(1 : ℝ) / 2) (1 / 2) :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport u) (hu.trans hsub)

private lemma tsupport_comp_rot {u : Plane → ℂ} (hu : tsupport u ⊆ unitSquare) :
    tsupport (fun p : Plane => u (-p.2, p.1)) ⊆ unitSquare := by
  have hts : tsupport (fun p : Plane => u (rotCLE p)) = rotCLE ⁻¹' tsupport u :=
    tsupport_comp_eq_preimage u rotCLE.toHomeomorph
  change tsupport (fun p : Plane => u (rotCLE p)) ⊆ unitSquare
  rw [hts]; intro ⟨x, y⟩ hp
  have h := hu hp
  simp only [rotCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, unitSquare, mem_prod, mem_Ioo] at h ⊢
  exact ⟨h.2, ⟨by linarith, by linarith⟩⟩

private lemma tsupport_comp_inv {u : Plane → ℂ} (hu : tsupport u ⊆ unitSquare) :
    tsupport (fun p : Plane => u (-p.1, -p.2)) ⊆ unitSquare := by
  have hts : tsupport (fun p : Plane => u (invCLE p)) = invCLE ⁻¹' tsupport u :=
    tsupport_comp_eq_preimage u invCLE.toHomeomorph
  change tsupport (fun p : Plane => u (invCLE p)) ⊆ unitSquare
  rw [hts]; intro ⟨x, y⟩ hp
  have h := hu hp
  simp only [invCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, unitSquare, mem_prod, mem_Ioo] at h ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma tsupport_comp_negX {u : Plane → ℂ} (hu : tsupport u ⊆ unitSquare) :
    tsupport (fun p : Plane => u (-p.1, p.2)) ⊆ unitSquare := by
  have hts : tsupport (fun p : Plane => u (negXCLE p)) = negXCLE ⁻¹' tsupport u :=
    tsupport_comp_eq_preimage u negXCLE.toHomeomorph
  change tsupport (fun p : Plane => u (negXCLE p)) ⊆ unitSquare
  rw [hts]; intro ⟨x, y⟩ hp
  have h := hu hp
  simp only [negXCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, unitSquare, mem_prod, mem_Ioo] at h ⊢
  exact ⟨⟨by linarith, by linarith⟩, h.2⟩

private lemma contDiff_dx {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : Plane => fderiv ℝ u p (1, 0)) :=
  (ContinuousLinearMap.apply ℝ ℂ ((1, 0) : Plane)).continuous.comp (hu.continuous_fderiv (by simp))

private lemma contDiff_dy {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : Plane => fderiv ℝ u p (0, 1)) :=
  (ContinuousLinearMap.apply ℝ ℂ ((0, 1) : Plane)).continuous.comp (hu.continuous_fderiv (by simp))

private lemma deriv_slice_x {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    deriv (fun t : ℝ => u (t, y)) x = fderiv ℝ u (x, y) (1, 0) := by
  have h1 : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (h1.comp_hasDerivAt x h2).deriv

private lemma deriv_slice_y {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    deriv (fun t : ℝ => u (x, t)) y = fderiv ℝ u (x, y) (0, 1) := by
  have h1 : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (h1.comp_hasDerivAt y h2).deriv

private lemma fderiv_comp_negX {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (p : Plane) :
    fderiv ℝ (fun q => u (-q.1, q.2)) p (1, 0) = -fderiv ℝ u (-p.1, p.2) (1, 0) ∧
    fderiv ℝ (fun q => u (-q.1, q.2)) p (0, 1) = fderiv ℝ u (-p.1, p.2) (0, 1) := by
  have h1 : HasFDerivAt u (fderiv ℝ u (negXCLE p)) (negXCLE p) :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun q => u (negXCLE q))
      ((fderiv ℝ u (negXCLE p)).comp negXCLE.toContinuousLinearMap) p :=
    h1.comp p negXCLE.hasFDerivAt
  have hf := h2.fderiv
  constructor
  · have h10 : negXCLE.toContinuousLinearMap (1, 0) = -((1, 0) : Plane) := by ext <;> simp [negXCLE]
    change fderiv ℝ (fun q => u (negXCLE q)) p (1, 0) = _
    rw [hf, ContinuousLinearMap.comp_apply, h10, map_neg]; rfl
  · have h01 : negXCLE.toContinuousLinearMap (0, 1) = (0, 1) := by ext <;> simp [negXCLE]
    change fderiv ℝ (fun q => u (negXCLE q)) p (0, 1) = _
    rw [hf, ContinuousLinearMap.comp_apply, h01]; rfl

private lemma fderiv_comp_inv {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (p : Plane) :
    fderiv ℝ (fun q => u (-q.1, -q.2)) p (1, 0) = -fderiv ℝ u (-p.1, -p.2) (1, 0) ∧
    fderiv ℝ (fun q => u (-q.1, -q.2)) p (0, 1) = -fderiv ℝ u (-p.1, -p.2) (0, 1) := by
  have h1 : HasFDerivAt u (fderiv ℝ u (invCLE p)) (invCLE p) :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun q => u (invCLE q))
      ((fderiv ℝ u (invCLE p)).comp invCLE.toContinuousLinearMap) p :=
    h1.comp p invCLE.hasFDerivAt
  have hf := h2.fderiv
  constructor
  · have h10 : invCLE.toContinuousLinearMap (1, 0) = -((1, 0) : Plane) := by ext <;> simp [invCLE]
    change fderiv ℝ (fun q => u (invCLE q)) p (1, 0) = _
    rw [hf, ContinuousLinearMap.comp_apply, h10, map_neg]; rfl
  · have h01 : invCLE.toContinuousLinearMap (0, 1) = -((0, 1) : Plane) := by ext <;> simp [invCLE]
    change fderiv ℝ (fun q => u (invCLE q)) p (0, 1) = _
    rw [hf, ContinuousLinearMap.comp_apply, h01, map_neg]; rfl

private lemma fderiv_comp_rot {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (p : Plane) :
    fderiv ℝ (fun q => u (-q.2, q.1)) p (1, 0) = fderiv ℝ u (-p.2, p.1) (0, 1) ∧
    fderiv ℝ (fun q => u (-q.2, q.1)) p (0, 1) = -fderiv ℝ u (-p.2, p.1) (1, 0) := by
  have h1 : HasFDerivAt u (fderiv ℝ u (rotCLE p)) (rotCLE p) :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun q => u (rotCLE q))
      ((fderiv ℝ u (rotCLE p)).comp rotCLE.toContinuousLinearMap) p :=
    h1.comp p rotCLE.hasFDerivAt
  have hf := h2.fderiv
  constructor
  · have h10 : rotCLE.toContinuousLinearMap (1, 0) = (0, 1) := by ext <;> simp [rotCLE]
    change fderiv ℝ (fun q => u (rotCLE q)) p (1, 0) = _
    rw [hf, ContinuousLinearMap.comp_apply, h10]; rfl
  · have h01 : rotCLE.toContinuousLinearMap (0, 1) = -((1, 0) : Plane) := by ext <;> simp [rotCLE]
    change fderiv ℝ (fun q => u (rotCLE q)) p (0, 1) = _
    rw [hf, ContinuousLinearMap.comp_apply, h01, map_neg]; rfl

private lemma magnetic_comp_inv (B : ℝ) {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (p : Plane) :
    magneticX B (fun q => u (-q.1, -q.2)) p = -magneticX B u (-p.1, -p.2) ∧
    magneticY B (fun q => u (-q.1, -q.2)) p = -magneticY B u (-p.1, -p.2) := by
  have hfd := fderiv_comp_inv hu p
  constructor
  · simp only [magneticX, hfd.1]; push_cast; ring
  · simp only [magneticY, hfd.2]; push_cast; ring

private lemma magnetic_comp_rot (B : ℝ) {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (p : Plane) :
    magneticX B (fun q => u (-q.2, q.1)) p = magneticY B u (-p.2, p.1) ∧
    magneticY B (fun q => u (-q.2, q.1)) p = -magneticX B u (-p.2, p.1) := by
  have hfd := fderiv_comp_rot hu p
  constructor
  · simp only [magneticX, magneticY, hfd.1]; push_cast; ring
  · simp only [magneticX, magneticY, hfd.2]; push_cast; ring

private lemma magneticX_add (B : ℝ) {u v : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (p : Plane) :
    magneticX B (fun q => u q + v q) p = magneticX B u p + magneticX B v p := by
  have h1 := (hu.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have h2 := (hv.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have hfd : fderiv ℝ (fun q => u q + v q) p = fderiv ℝ u p + fderiv ℝ v p := (h1.add h2).fderiv
  simp only [magneticX, hfd, add_apply]; ring

private lemma magneticY_add (B : ℝ) {u v : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (p : Plane) :
    magneticY B (fun q => u q + v q) p = magneticY B u p + magneticY B v p := by
  have h1 := (hu.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have h2 := (hv.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have hfd : fderiv ℝ (fun q => u q + v q) p = fderiv ℝ u p + fderiv ℝ v p := (h1.add h2).fderiv
  simp only [magneticY, hfd, add_apply]; ring

private lemma magneticX_smul (B : ℝ) (c : ℝ) {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (p : Plane) :
    magneticX B (fun q => (c : ℂ) * u q) p = (c : ℂ) * magneticX B u p := by
  have h1 := (hu.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have hfd : fderiv ℝ (fun q => (c : ℂ) * u q) p = (c : ℂ) • fderiv ℝ u p :=
    (h1.const_smul (c : ℂ)).fderiv
  simp only [magneticX, hfd, smul_apply, smul_eq_mul]; ring

private lemma magneticY_smul (B : ℝ) (c : ℝ) {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (p : Plane) :
    magneticY B (fun q => (c : ℂ) * u q) p = (c : ℂ) * magneticY B u p := by
  have h1 := (hu.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
  have hfd : fderiv ℝ (fun q => (c : ℂ) * u q) p = (c : ℂ) • fderiv ℝ u p :=
    (h1.const_smul (c : ℂ)).fderiv
  simp only [magneticY, hfd, smul_apply, smul_eq_mul]; ring

/-! ### Part 3: 2D Dirichlet lower bound `32 * mass` and magnetic `27 * mass` -/

private lemma grad_x_ge_32_of_zero_x0 {w : Plane → ℂ}
    (hw_cd : ContDiff ℝ ∞ w) (hw_supp : tsupport w ⊆ unitSquare)
    (hw0 : ∀ y : ℝ, w (0, y) = 0) :
    32 * mass w ≤ ∫ p in unitSquare, ‖fderiv ℝ w p (1, 0)‖ ^ 2 := by
  have hint_w : IntegrableOn (fun p : Plane => ‖w p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp hw_cd.continuous).pow 2)
  have hint_dx : IntegrableOn (fun p : Plane => ‖fderiv ℝ w p (1, 0)‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp (contDiff_dx hw_cd)).pow 2)
  unfold mass
  have hvol : (volume : Measure Plane) = volume.prod volume := rfl
  rw [unitSquare, hvol, MeasureTheory.setIntegral_prod _ hint_w, MeasureTheory.setIntegral_prod _ hint_dx]
  have hs_w : Integrable (Function.uncurry fun x y : ℝ => ‖w (x, y)‖ ^ 2)
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint_w
  have hs_dx : Integrable (Function.uncurry fun x y : ℝ => ‖fderiv ℝ w (x, y) (1, 0)‖ ^ 2)
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint_dx
  rw [MeasureTheory.integral_integral_swap hs_w, MeasureTheory.integral_integral_swap hs_dx,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (hs_w.integral_prod_right.const_mul 32)
    hs_dx.integral_prod_right measurableSet_Ioo fun y _ => ?_
  rw [integral_Ioo_eq_intervalIntegral, integral_Ioo_eq_intervalIntegral]
  let g : ℝ → ℂ := fun x => w (x, y)
  have hg_cd : ContDiff ℝ ∞ g := hw_cd.comp (contDiff_id.prodMk contDiff_const)
  have hgL : g (-(1 : ℝ) / 2) = 0 := zero_of_tsupport_unitSquare hw_supp (by simp [unitSquare])
  have hg0 : g 0 = 0 := hw0 y
  have hgR : g (1 / 2) = 0 := zero_of_tsupport_unitSquare hw_supp (by simp [unitSquare])
  have h1 := l2_le_32_of_zero_endpoints (by norm_num : -(1 : ℝ) / 2 ≤ 0) (by norm_num) hg_cd hgL hg0
  have h2 := l2_le_32_of_zero_endpoints (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hg_cd hg0 hgR
  have hc_g : Continuous (fun x => ‖g x‖ ^ 2) := (continuous_norm.comp hg_cd.continuous).pow 2
  have hc_dg : Continuous (fun x => ‖deriv g x‖ ^ 2) :=
    (continuous_norm.comp (hg_cd.continuous_deriv (by simp))).pow 2
  have hsum : 32 * ∫ x in (-(1 : ℝ) / 2)..(1 / 2), ‖g x‖ ^ 2 ≤
      ∫ x in (-(1 : ℝ) / 2)..(1 / 2), ‖deriv g x‖ ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        hc_g.continuousOn.intervalIntegrable hc_g.continuousOn.intervalIntegrable,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        hc_dg.continuousOn.intervalIntegrable hc_dg.continuousOn.intervalIntegrable]
    linarith
  have hdg_eq : (fun x => ‖deriv g x‖ ^ 2) = fun x => ‖fderiv ℝ w (x, y) (1, 0)‖ ^ 2 := by
    ext x; rw [deriv_slice_x hw_cd x y]
  rwa [hdg_eq] at hsum

private lemma grad_y_ge_32_of_zero_y0 {w : Plane → ℂ}
    (hw_cd : ContDiff ℝ ∞ w) (hw_supp : tsupport w ⊆ unitSquare)
    (hw0 : ∀ x : ℝ, w (x, 0) = 0) :
    32 * mass w ≤ ∫ p in unitSquare, ‖fderiv ℝ w p (0, 1)‖ ^ 2 := by
  have hint_w : IntegrableOn (fun p : Plane => ‖w p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp hw_cd.continuous).pow 2)
  have hint_dy : IntegrableOn (fun p : Plane => ‖fderiv ℝ w p (0, 1)‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp (contDiff_dy hw_cd)).pow 2)
  unfold mass
  have hvol : (volume : Measure Plane) = volume.prod volume := rfl
  rw [unitSquare, hvol, MeasureTheory.setIntegral_prod _ hint_w, MeasureTheory.setIntegral_prod _ hint_dy,
    ← MeasureTheory.integral_const_mul]
  have hs_w : Integrable (Function.uncurry fun x y : ℝ => ‖w (x, y)‖ ^ 2)
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint_w
  have hs_dy : Integrable (Function.uncurry fun x y : ℝ => ‖fderiv ℝ w (x, y) (0, 1)‖ ^ 2)
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint_dy
  refine setIntegral_mono_on (hs_w.integral_prod_left.const_mul 32)
    hs_dy.integral_prod_left measurableSet_Ioo fun x _ => ?_
  rw [integral_Ioo_eq_intervalIntegral, integral_Ioo_eq_intervalIntegral]
  let g : ℝ → ℂ := fun y => w (x, y)
  have hg_cd : ContDiff ℝ ∞ g := hw_cd.comp (contDiff_const.prodMk contDiff_id)
  have hgL : g (-(1 : ℝ) / 2) = 0 := zero_of_tsupport_unitSquare hw_supp (by simp [unitSquare])
  have hg0 : g 0 = 0 := hw0 x
  have hgR : g (1 / 2) = 0 := zero_of_tsupport_unitSquare hw_supp (by simp [unitSquare])
  have h1 := l2_le_32_of_zero_endpoints (by norm_num : -(1 : ℝ) / 2 ≤ 0) (by norm_num) hg_cd hgL hg0
  have h2 := l2_le_32_of_zero_endpoints (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hg_cd hg0 hgR
  have hc_g : Continuous (fun y => ‖g y‖ ^ 2) := (continuous_norm.comp hg_cd.continuous).pow 2
  have hc_dg : Continuous (fun y => ‖deriv g y‖ ^ 2) :=
    (continuous_norm.comp (hg_cd.continuous_deriv (by simp))).pow 2
  have hsum : 32 * ∫ y in (-(1 : ℝ) / 2)..(1 / 2), ‖g y‖ ^ 2 ≤
      ∫ y in (-(1 : ℝ) / 2)..(1 / 2), ‖deriv g y‖ ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        hc_g.continuousOn.intervalIntegrable hc_g.continuousOn.intervalIntegrable,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        hc_dg.continuousOn.intervalIntegrable hc_dg.continuousOn.intervalIntegrable]
    linarith
  have hdg_eq : (fun y => ‖deriv g y‖ ^ 2) = fun y => ‖fderiv ℝ w (x, y) (0, 1)‖ ^ 2 := by
    ext y; rw [deriv_slice_y hw_cd x y]
  rwa [hdg_eq] at hsum

private lemma grad_ge_32_of_zero_diags {w : Plane → ℂ}
    (hw_cd : ContDiff ℝ ∞ w) (hw_supp : tsupport w ⊆ unitSquare)
    (hdiag1 : ∀ x : ℝ, w (x, x) = 0) (hdiag2 : ∀ x : ℝ, w (x, -x) = 0) :
    32 * mass w ≤
      (∫ p in unitSquare, ‖fderiv ℝ w p (1, 0)‖ ^ 2) +
      (∫ p in unitSquare, ‖fderiv ℝ w p (0, 1)‖ ^ 2) := by
  let A : Set Plane := {p | |p.1| < |p.2|}
  let Bset : Set Plane := {p | |p.2| < |p.1|}
  have hmeasA : MeasurableSet A :=
    measurableSet_lt (continuous_abs.comp continuous_fst).measurable
      (continuous_abs.comp continuous_snd).measurable
  have hmeasB : MeasurableSet Bset :=
    measurableSet_lt (continuous_abs.comp continuous_snd).measurable
      (continuous_abs.comp continuous_fst).measurable
  have hint_w : IntegrableOn (fun p : Plane => ‖w p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp hw_cd.continuous).pow 2)
  have hint_dx : IntegrableOn (fun p : Plane => ‖fderiv ℝ w p (1, 0)‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp (contDiff_dx hw_cd)).pow 2)
  have hint_dy : IntegrableOn (fun p : Plane => ‖fderiv ℝ w p (0, 1)‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp (contDiff_dy hw_cd)).pow 2)
  have hint_A : IntegrableOn (A.indicator fun p : Plane => ‖w p‖ ^ 2) unitSquare volume :=
    hint_w.indicator hmeasA
  have hint_B : IntegrableOn (Bset.indicator fun p : Plane => ‖w p‖ ^ 2) unitSquare volume :=
    hint_w.indicator hmeasB
  have hvol : (volume : Measure Plane) = volume.prod volume := rfl
  have hpartA : 32 * ∫ p in unitSquare, A.indicator (fun q => ‖w q‖ ^ 2) p ≤
      ∫ p in unitSquare, ‖fderiv ℝ w p (0, 1)‖ ^ 2 := by
    rw [unitSquare, hvol, MeasureTheory.setIntegral_prod _ hint_A,
      MeasureTheory.setIntegral_prod _ hint_dy, ← MeasureTheory.integral_const_mul]
    have hsA : Integrable (Function.uncurry fun x y : ℝ => A.indicator (fun q => ‖w q‖ ^ 2) (x, y))
        ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
          (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
      rw [Measure.prod_restrict]; exact hint_A
    have hs_dy : Integrable (Function.uncurry fun x y : ℝ => ‖fderiv ℝ w (x, y) (0, 1)‖ ^ 2)
        ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
          (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
      rw [Measure.prod_restrict]; exact hint_dy
    refine setIntegral_mono_on (hsA.integral_prod_left.const_mul 32)
      hs_dy.integral_prod_left measurableSet_Ioo fun x hx => ?_
    have hx_abs : |x| < 1 / 2 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hneg_le : -(1 : ℝ) / 2 ≤ -|x| := by linarith
    have hpos_le : |x| ≤ 1 / 2 := by linarith
    have hmid_le : -|x| ≤ |x| := by linarith [abs_nonneg x]
    let g : ℝ → ℂ := fun y => w (x, y)
    have hg_cd : ContDiff ℝ ∞ g := hw_cd.comp (contDiff_const.prodMk contDiff_id)
    have hgL : g (-(1 : ℝ) / 2) = 0 := zero_of_tsupport_unitSquare hw_supp (by simp [unitSquare])
    have hgR : g (1 / 2) = 0 := zero_of_tsupport_unitSquare hw_supp (by simp [unitSquare])
    have hgm : g (-|x|) = 0 := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]; exact hdiag2 x
      · rw [abs_of_neg h, neg_neg]; exact hdiag1 x
    have hgp : g |x| = 0 := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]; exact hdiag1 x
      · rw [abs_of_neg h]; exact hdiag2 x
    have h1 := l2_le_32_of_zero_endpoints hneg_le (by linarith [abs_nonneg x]) hg_cd hgL hgm
    have h2 := l2_le_32_of_zero_endpoints hpos_le (by linarith [abs_nonneg x]) hg_cd hgp hgR
    have hc_g : Continuous (fun y => ‖g y‖ ^ 2) := (continuous_norm.comp hg_cd.continuous).pow 2
    have hc_dg : Continuous (fun y => ‖deriv g y‖ ^ 2) :=
      (continuous_norm.comp (hg_cd.continuous_deriv (by simp))).pow 2
    have hsplit_A : ∫ y in Ioo (-(1 : ℝ) / 2) (1 / 2), A.indicator (fun q => ‖w q‖ ^ 2) (x, y) =
        (∫ y in (-(1 : ℝ) / 2)..(-|x|), ‖g y‖ ^ 2) + (∫ y in |x|..(1 / 2), ‖g y‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le hneg_le, intervalIntegral.integral_of_le hpos_le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hdisj : Disjoint (Ioo (-(1 : ℝ) / 2) (-|x|)) (Ioo |x| (1 / 2)) := by
        rw [Set.disjoint_left]; intro y hy1 hy2; linarith [hy1.2, hy2.1, abs_nonneg x]
      rw [← setIntegral_union hdisj measurableSet_Ioo
        ((hc_g.continuousOn.integrableOn_compact (isCompact_Icc (a := -(1 : ℝ) / 2) (b := -|x|))).mono_set Ioo_subset_Icc_self)
        ((hc_g.continuousOn.integrableOn_compact (isCompact_Icc (a := |x|) (b := 1 / 2))).mono_set Ioo_subset_Icc_self)]
      have hset : Ioo (-(1 : ℝ) / 2) (-|x|) ∪ Ioo |x| (1 / 2) =
          Ioo (-(1 : ℝ) / 2) (1 / 2) ∩ {y : ℝ | |x| < |y|} := by
        ext y; simp only [mem_union, mem_Ioo, mem_inter_iff, Set.mem_ofPred_eq, lt_abs]
        constructor
        · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · exact ⟨⟨h1', by linarith [abs_nonneg x]⟩, Or.inr (by linarith)⟩
          · exact ⟨⟨by linarith [abs_nonneg x], h2'⟩, Or.inl h1'⟩
        · rintro ⟨⟨h1', h2'⟩, h3' | h3'⟩
          · exact Or.inr ⟨h3', h2'⟩
          · exact Or.inl ⟨h1', by linarith⟩
      rw [hset, ← setIntegral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
      refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
      simp only [Set.indicator, Set.mem_ofPred_eq, A, g]
    have hsplit_dy :
        (∫ y in (-(1 : ℝ) / 2)..(-|x|), ‖deriv g y‖ ^ 2) + (∫ y in |x|..(1 / 2), ‖deriv g y‖ ^ 2) ≤
        ∫ y in Ioo (-(1 : ℝ) / 2) (1 / 2), ‖fderiv ℝ w (x, y) (0, 1)‖ ^ 2 := by
      rw [integral_Ioo_eq_intervalIntegral]
      have hdg_eq : (fun y => ‖fderiv ℝ w (x, y) (0, 1)‖ ^ 2) = fun y => ‖deriv g y‖ ^ 2 := by
        ext y; rw [deriv_slice_y hw_cd x y]
      rw [hdg_eq]
      have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -(1 : ℝ) / 2) (b := -|x|) (c := |x|)
        hc_dg.continuousOn.intervalIntegrable hc_dg.continuousOn.intervalIntegrable
      have h123 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -(1 : ℝ) / 2) (b := |x|) (c := 1 / 2)
        hc_dg.continuousOn.intervalIntegrable hc_dg.continuousOn.intervalIntegrable
      have hmid_nn : 0 ≤ ∫ y in (-|x|)..|x|, ‖deriv g y‖ ^ 2 :=
        intervalIntegral.integral_nonneg hmid_le fun y _ => sq_nonneg _
      linarith
    rw [hsplit_A]; linarith
  have hpartB : 32 * ∫ p in unitSquare, Bset.indicator (fun q => ‖w q‖ ^ 2) p ≤
      ∫ p in unitSquare, ‖fderiv ℝ w p (1, 0)‖ ^ 2 := by
    rw [unitSquare, hvol, MeasureTheory.setIntegral_prod _ hint_B,
      MeasureTheory.setIntegral_prod _ hint_dx]
    have hsB : Integrable (Function.uncurry fun x y : ℝ => Bset.indicator (fun q => ‖w q‖ ^ 2) (x, y))
        ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
          (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
      rw [Measure.prod_restrict]; exact hint_B
    have hs_dx : Integrable (Function.uncurry fun x y : ℝ => ‖fderiv ℝ w (x, y) (1, 0)‖ ^ 2)
        ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
          (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
      rw [Measure.prod_restrict]; exact hint_dx
    rw [MeasureTheory.integral_integral_swap hsB, MeasureTheory.integral_integral_swap hs_dx,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (hsB.integral_prod_right.const_mul 32)
      hs_dx.integral_prod_right measurableSet_Ioo fun y hy => ?_
    have hy_abs : |y| < 1 / 2 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    have hneg_le : -(1 : ℝ) / 2 ≤ -|y| := by linarith
    have hpos_le : |y| ≤ 1 / 2 := by linarith
    have hmid_le : -|y| ≤ |y| := by linarith [abs_nonneg y]
    let g : ℝ → ℂ := fun x => w (x, y)
    have hg_cd : ContDiff ℝ ∞ g := hw_cd.comp (contDiff_id.prodMk contDiff_const)
    have hgL : g (-(1 : ℝ) / 2) = 0 := zero_of_tsupport_unitSquare hw_supp (by simp [unitSquare])
    have hgR : g (1 / 2) = 0 := zero_of_tsupport_unitSquare hw_supp (by simp [unitSquare])
    have hgm : g (-|y|) = 0 := by
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h]; simpa using hdiag2 (-y)
      · rw [abs_of_neg h, neg_neg]; exact hdiag1 y
    have hgp : g |y| = 0 := by
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h]; exact hdiag1 y
      · rw [abs_of_neg h]; simpa using hdiag2 (-y)
    have h1 := l2_le_32_of_zero_endpoints hneg_le (by linarith [abs_nonneg y]) hg_cd hgL hgm
    have h2 := l2_le_32_of_zero_endpoints hpos_le (by linarith [abs_nonneg y]) hg_cd hgp hgR
    have hc_g : Continuous (fun x => ‖g x‖ ^ 2) := (continuous_norm.comp hg_cd.continuous).pow 2
    have hc_dg : Continuous (fun x => ‖deriv g x‖ ^ 2) :=
      (continuous_norm.comp (hg_cd.continuous_deriv (by simp))).pow 2
    have hsplit_B : ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), Bset.indicator (fun q => ‖w q‖ ^ 2) (x, y) =
        (∫ x in (-(1 : ℝ) / 2)..(-|y|), ‖g x‖ ^ 2) + (∫ x in |y|..(1 / 2), ‖g x‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le hneg_le, intervalIntegral.integral_of_le hpos_le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hdisj : Disjoint (Ioo (-(1 : ℝ) / 2) (-|y|)) (Ioo |y| (1 / 2)) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1, abs_nonneg y]
      rw [← setIntegral_union hdisj measurableSet_Ioo
        ((hc_g.continuousOn.integrableOn_compact (isCompact_Icc (a := -(1 : ℝ) / 2) (b := -|y|))).mono_set Ioo_subset_Icc_self)
        ((hc_g.continuousOn.integrableOn_compact (isCompact_Icc (a := |y|) (b := 1 / 2))).mono_set Ioo_subset_Icc_self)]
      have hset : Ioo (-(1 : ℝ) / 2) (-|y|) ∪ Ioo |y| (1 / 2) =
          Ioo (-(1 : ℝ) / 2) (1 / 2) ∩ {x : ℝ | |y| < |x|} := by
        ext x; simp only [mem_union, mem_Ioo, mem_inter_iff, Set.mem_ofPred_eq, lt_abs]
        constructor
        · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · exact ⟨⟨h1', by linarith [abs_nonneg y]⟩, Or.inr (by linarith)⟩
          · exact ⟨⟨by linarith [abs_nonneg y], h2'⟩, Or.inl h1'⟩
        · rintro ⟨⟨h1', h2'⟩, h3' | h3'⟩
          · exact Or.inr ⟨h3', h2'⟩
          · exact Or.inl ⟨h1', by linarith⟩
      rw [hset, ← setIntegral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
      simp only [Set.indicator, Set.mem_ofPred_eq, Bset, g]
    have hsplit_dx :
        (∫ x in (-(1 : ℝ) / 2)..(-|y|), ‖deriv g x‖ ^ 2) + (∫ x in |y|..(1 / 2), ‖deriv g x‖ ^ 2) ≤
        ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), ‖fderiv ℝ w (x, y) (1, 0)‖ ^ 2 := by
      rw [integral_Ioo_eq_intervalIntegral]
      have hdg_eq : (fun x => ‖fderiv ℝ w (x, y) (1, 0)‖ ^ 2) = fun x => ‖deriv g x‖ ^ 2 := by
        ext x; rw [deriv_slice_x hw_cd x y]
      rw [hdg_eq]
      have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -(1 : ℝ) / 2) (b := -|y|) (c := |y|)
        hc_dg.continuousOn.intervalIntegrable hc_dg.continuousOn.intervalIntegrable
      have h123 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -(1 : ℝ) / 2) (b := |y|) (c := 1 / 2)
        hc_dg.continuousOn.intervalIntegrable hc_dg.continuousOn.intervalIntegrable
      have hmid_nn : 0 ≤ ∫ x in (-|y|)..|y|, ‖deriv g x‖ ^ 2 :=
        intervalIntegral.integral_nonneg hmid_le fun x _ => sq_nonneg _
      linarith
    rw [hsplit_B]; linarith
  have hsum_mass :
      (∫ p in unitSquare, A.indicator (fun q => ‖w q‖ ^ 2) p) +
      (∫ p in unitSquare, Bset.indicator (fun q => ‖w q‖ ^ 2) p) = mass w := by
    rw [← MeasureTheory.integral_add hint_A hint_B]
    unfold mass
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ => ?_
    rcases lt_trichotomy |p.1| |p.2| with h | h | h
    · have hnot : ¬ |p.2| < |p.1| := not_lt.mpr h.le
      simp [Set.indicator, A, Bset, h, hnot]
    · have hw0 : w p = 0 := by
        rcases abs_eq_abs.mp h with h1 | h1
        · rcases p with ⟨x, y⟩; simp at h1; subst h1; exact hdiag1 x
        · rcases p with ⟨x, y⟩; simp at h1; rw [show y = -x by linarith]; exact hdiag2 x
      have hna : ¬ |p.1| < |p.2| := not_lt.mpr h.ge
      have hnb : ¬ |p.2| < |p.1| := not_lt.mpr h.le
      simp [Set.indicator, A, Bset, hna, hnb, hw0]
    · have hnot : ¬ |p.1| < |p.2| := not_lt.mpr h.le
      simp [Set.indicator, A, Bset, h, hnot]
  linarith

private lemma ortho_of_neg_symm {T : Plane → Plane}
    (hTint : ∀ {f : Plane → ℝ}, Continuous f → ∫ p in unitSquare, f (T p) = ∫ p in unitSquare, f p)
    {f₁ f₂ : Plane → ℂ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hsign : ∀ p : Plane, (starRingEnd ℂ (f₁ (T p)) * f₂ (T p)).re = -(starRingEnd ℂ (f₁ p) * f₂ p).re) :
    ∫ p in unitSquare, ‖f₁ p + f₂ p‖ ^ 2 =
      (∫ p in unitSquare, ‖f₁ p‖ ^ 2) + (∫ p in unitSquare, ‖f₂ p‖ ^ 2) := by
  have hcross_cont : Continuous fun p : Plane => (starRingEnd ℂ (f₁ p) * f₂ p).re :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp hf₁).mul hf₂)
  have hcross0 : ∫ p in unitSquare, (starRingEnd ℂ (f₁ p) * f₂ p).re = 0 := by
    have hsym := hTint hcross_cont
    have hneg : (fun p : Plane => (starRingEnd ℂ (f₁ (T p)) * f₂ (T p)).re) =
        fun p : Plane => -((starRingEnd ℂ (f₁ p) * f₂ p).re) := funext hsign
    rw [hneg, integral_neg] at hsym
    linarith
  have hexp : (fun p : Plane => ‖f₁ p + f₂ p‖ ^ 2) =
      fun p : Plane => (‖f₁ p‖ ^ 2 + ‖f₂ p‖ ^ 2) + 2 * (starRingEnd ℂ (f₁ p) * f₂ p).re := by
    ext p; exact norm_add_sq_complex (f₁ p) (f₂ p)
  rw [hexp]
  have hi1 : IntegrableOn (fun p : Plane => ‖f₁ p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp hf₁).pow 2)
  have hi2 : IntegrableOn (fun p : Plane => ‖f₂ p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp hf₂).pow 2)
  have hic : IntegrableOn (fun p : Plane => 2 * (starRingEnd ℂ (f₁ p) * f₂ p).re) unitSquare volume :=
    integrableOn_unitSquare_of_continuous (continuous_const.mul hcross_cont)
  have hi12 : IntegrableOn (fun p : Plane => ‖f₁ p‖ ^ 2 + ‖f₂ p‖ ^ 2) unitSquare volume := hi1.add hi2
  rw [MeasureTheory.integral_add hi12 hic, MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_const_mul, hcross0, mul_zero, add_zero]

private lemma grad_ge_32_of_inv_odd_or_rot_anti {v : Plane → ℂ}
    (hv_cd : ContDiff ℝ ∞ v) (hv_supp : tsupport v ⊆ unitSquare)
    (hsym : (∀ p : Plane, v (-p.1, -p.2) = -v p) ∨
      ((∀ p : Plane, v (-p.2, p.1) = -v p) ∧ (∀ p : Plane, v (-p.1, -p.2) = v p))) :
    32 * mass v ≤
      (∫ p in unitSquare, ‖fderiv ℝ v p (1, 0)‖ ^ 2) +
      (∫ p in unitSquare, ‖fderiv ℝ v p (0, 1)‖ ^ 2) := by
  let v₁ : Plane → ℂ := fun p => ((1 / 2 : ℝ) : ℂ) * (v p - v (-p.1, p.2))
  let v₂ : Plane → ℂ := fun p => ((1 / 2 : ℝ) : ℂ) * (v p + v (-p.1, p.2))
  have hvneg_cd : ContDiff ℝ ∞ (fun p : Plane => v (-p.1, p.2)) := hv_cd.comp negXCLE.contDiff
  have hv₁_cd : ContDiff ℝ ∞ v₁ := contDiff_const.mul (hv_cd.sub hvneg_cd)
  have hv₂_cd : ContDiff ℝ ∞ v₂ := contDiff_const.mul (hv_cd.add hvneg_cd)
  have hvneg_supp : tsupport (fun p : Plane => v (-p.1, p.2)) ⊆ unitSquare := tsupport_comp_negX hv_supp
  have hv₁_supp : tsupport v₁ ⊆ unitSquare :=
    tsupport_const_mul_subset (tsupport_sub_subset_unitSquare hv_supp hvneg_supp)
  have hv₂_supp : tsupport v₂ ⊆ unitSquare :=
    tsupport_const_mul_subset (tsupport_add_subset_unitSquare hv_supp hvneg_supp)
  have hv_eq : ∀ p, v p = v₁ p + v₂ p := fun p => by dsimp [v₁, v₂]; push_cast; ring
  have hv₁_odd : ∀ p : Plane, v₁ (-p.1, p.2) = -v₁ p := fun ⟨x, y⟩ => by
    simp only [v₁, neg_neg]; ring
  have hv₂_even : ∀ p : Plane, v₂ (-p.1, p.2) = v₂ p := fun ⟨x, y⟩ => by
    simp only [v₂, neg_neg]; ring
  have hdx_eq : ∀ p : Plane, fderiv ℝ v p (1, 0) = fderiv ℝ v₁ p (1, 0) + fderiv ℝ v₂ p (1, 0) := fun p => by
    have h1 := (hv₁_cd.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
    have h2 := (hv₂_cd.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
    have hadd : v₁ + v₂ = v := funext fun q => (hv_eq q).symm
    have hf := (h1.add h2).fderiv
    rw [hadd] at hf
    rw [hf, add_apply]
  have hdy_eq : ∀ p : Plane, fderiv ℝ v p (0, 1) = fderiv ℝ v₁ p (0, 1) + fderiv ℝ v₂ p (0, 1) := fun p => by
    have h1 := (hv₁_cd.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
    have h2 := (hv₂_cd.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)
    have hadd : v₁ + v₂ = v := funext fun q => (hv_eq q).symm
    have hf := (h1.add h2).fderiv
    rw [hadd] at hf
    rw [hf, add_apply]
  -- Orthogonality under negX
  have hmass_split : mass v = mass v₁ + mass v₂ := by
    unfold mass
    have hfn : (fun p : Plane => ‖v p‖ ^ 2) = fun p => ‖v₁ p + v₂ p‖ ^ 2 := by
      ext p; rw [hv_eq p]
    rw [hfn]
    exact ortho_of_neg_symm setIntegral_unitSquare_negX hv₁_cd.continuous hv₂_cd.continuous fun p => by
      rw [hv₁_odd p, hv₂_even p, map_neg, neg_mul, Complex.neg_re]
  have hdx_split : (∫ p in unitSquare, ‖fderiv ℝ v p (1, 0)‖ ^ 2) =
      (∫ p in unitSquare, ‖fderiv ℝ v₁ p (1, 0)‖ ^ 2) +
      (∫ p in unitSquare, ‖fderiv ℝ v₂ p (1, 0)‖ ^ 2) := by
    have hfn : (fun p : Plane => ‖fderiv ℝ v p (1, 0)‖ ^ 2) =
        fun p => ‖fderiv ℝ v₁ p (1, 0) + fderiv ℝ v₂ p (1, 0)‖ ^ 2 := by
      ext p; rw [hdx_eq p]
    rw [hfn]
    refine ortho_of_neg_symm setIntegral_unitSquare_negX (contDiff_dx hv₁_cd) (contDiff_dx hv₂_cd) fun p => ?_
    have h1 : fderiv ℝ v₁ (-p.1, p.2) (1, 0) = fderiv ℝ v₁ p (1, 0) := by
      have ha := (fderiv_comp_negX hv₁_cd p).1
      have hb : (fun q : Plane => v₁ (-q.1, q.2)) = fun q => -v₁ q := funext hv₁_odd
      rw [hb] at ha
      have hneg := ((hv₁_cd.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)).neg.fderiv
      change fderiv ℝ (-v₁) p (1, 0) = _ at ha
      rw [hneg, neg_apply] at ha
      exact neg_inj.mp ha.symm
    have h2 : fderiv ℝ v₂ (-p.1, p.2) (1, 0) = -fderiv ℝ v₂ p (1, 0) := by
      have ha := (fderiv_comp_negX hv₂_cd p).1
      have hb : (fun q : Plane => v₂ (-q.1, q.2)) = v₂ := funext hv₂_even
      rw [hb] at ha
      rw [ha, neg_neg]
    rw [h1, h2, mul_neg, Complex.neg_re]
  have hdy_split : (∫ p in unitSquare, ‖fderiv ℝ v p (0, 1)‖ ^ 2) =
      (∫ p in unitSquare, ‖fderiv ℝ v₁ p (0, 1)‖ ^ 2) +
      (∫ p in unitSquare, ‖fderiv ℝ v₂ p (0, 1)‖ ^ 2) := by
    have hfn : (fun p : Plane => ‖fderiv ℝ v p (0, 1)‖ ^ 2) =
        fun p => ‖fderiv ℝ v₁ p (0, 1) + fderiv ℝ v₂ p (0, 1)‖ ^ 2 := by
      ext p; rw [hdy_eq p]
    rw [hfn]
    refine ortho_of_neg_symm setIntegral_unitSquare_negX (contDiff_dy hv₁_cd) (contDiff_dy hv₂_cd) fun p => ?_
    have h1 : fderiv ℝ v₁ (-p.1, p.2) (0, 1) = -fderiv ℝ v₁ p (0, 1) := by
      have ha := (fderiv_comp_negX hv₁_cd p).2
      have hb : (fun q : Plane => v₁ (-q.1, q.2)) = fun q => -v₁ q := funext hv₁_odd
      rw [hb] at ha
      have hneg := ((hv₁_cd.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p)).neg.fderiv
      change fderiv ℝ (-v₁) p (0, 1) = _ at ha
      rw [hneg, neg_apply] at ha
      exact ha.symm
    have h2 : fderiv ℝ v₂ (-p.1, p.2) (0, 1) = fderiv ℝ v₂ p (0, 1) := by
      have ha := (fderiv_comp_negX hv₂_cd p).2
      have hb : (fun q : Plane => v₂ (-q.1, q.2)) = v₂ := funext hv₂_even
      rw [hb] at ha
      exact ha.symm
    rw [h1, h2, map_neg, neg_mul, Complex.neg_re]
  -- Lower bound for v₁ (vanishes on x = 0)
  have hb1 : 32 * mass v₁ ≤
      (∫ p in unitSquare, ‖fderiv ℝ v₁ p (1, 0)‖ ^ 2) +
      (∫ p in unitSquare, ‖fderiv ℝ v₁ p (0, 1)‖ ^ 2) := by
    have hx := grad_x_ge_32_of_zero_x0 hv₁_cd hv₁_supp fun y => by simp [v₁]
    have hy : 0 ≤ ∫ p in unitSquare, ‖fderiv ℝ v₁ p (0, 1)‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => sq_nonneg _
    linarith
  -- Lower bound for v₂
  have hb2 : 32 * mass v₂ ≤
      (∫ p in unitSquare, ‖fderiv ℝ v₂ p (1, 0)‖ ^ 2) +
      (∫ p in unitSquare, ‖fderiv ℝ v₂ p (0, 1)‖ ^ 2) := by
    rcases hsym with hodd | ⟨hrot, hev⟩
    · have hy := grad_y_ge_32_of_zero_y0 hv₂_cd hv₂_supp fun x => by
        have h1 := hodd (x, 0)
        simp only [neg_zero] at h1
        dsimp [v₂]; rw [h1]; ring
      have hx : 0 ≤ ∫ p in unitSquare, ‖fderiv ℝ v₂ p (1, 0)‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => sq_nonneg _
      linarith
    · refine grad_ge_32_of_zero_diags hv₂_cd hv₂_supp (fun x => ?_) (fun x => ?_)
      · have h1 := hrot (x, x)
        dsimp [v₂]; rw [h1]; ring
      · have h1 := hrot (-x, -x)
        simp only [neg_neg] at h1
        have h2 := hev (x, x)
        dsimp [v₂]; rw [h1, h2]; ring
  rw [hmass_split, hdx_split, hdy_split]; linarith

private lemma q_one_ge_27 {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) {v : Plane → ℂ}
    (hv_cd : ContDiff ℝ ∞ v) (hv_supp : tsupport v ⊆ unitSquare)
    (hsym : (∀ p : Plane, v (-p.1, -p.2) = -v p) ∨
      ((∀ p : Plane, v (-p.2, p.1) = -v p) ∧ (∀ p : Plane, v (-p.1, -p.2) = v p))) :
    27 * mass v ≤ quadraticForm 1 B v := by
  have hgrad := grad_ge_32_of_inv_odd_or_rot_anti hv_cd hv_supp hsym
  have hpt : ∀ p ∈ unitSquare,
      (9 / 10 : ℝ) * (‖fderiv ℝ v p (1, 0)‖ ^ 2 + ‖fderiv ℝ v p (0, 1)‖ ^ 2) -
        (9 / 8 : ℝ) * ‖v p‖ ^ 2 ≤
      (1 : ℝ)⁻¹ ^ 2 * ‖magneticX B v p‖ ^ 2 + (1 : ℝ) ^ 2 * ‖magneticY B v p‖ ^ 2 := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    have h1 := norm_add_sq_ge_nine_tenths (fderiv ℝ v (x, y) (1, 0))
      (Complex.I * ((B * y / 2 : ℝ) : ℂ) * v (x, y))
    have h2 := norm_add_sq_ge_nine_tenths (fderiv ℝ v (x, y) (0, 1))
      (-(Complex.I * ((B * x / 2 : ℝ) : ℂ) * v (x, y)))
    have hX : ‖magneticX B v (x, y)‖ ^ 2 ≥
        (9 / 10 : ℝ) * ‖fderiv ℝ v (x, y) (1, 0)‖ ^ 2 - 9 * (B * y / 2) ^ 2 * ‖v (x, y)‖ ^ 2 := by
      have hn : ‖Complex.I * ((B * y / 2 : ℝ) : ℂ) * v (x, y)‖ ^ 2 = (B * y / 2) ^ 2 * ‖v (x, y)‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      rw [hn] at h1; change _ ≤ ‖magneticX B v (x, y)‖ ^ 2 at h1; linarith
    have hY : ‖magneticY B v (x, y)‖ ^ 2 ≥
        (9 / 10 : ℝ) * ‖fderiv ℝ v (x, y) (0, 1)‖ ^ 2 - 9 * (B * x / 2) ^ 2 * ‖v (x, y)‖ ^ 2 := by
      have hn : ‖-(Complex.I * ((B * x / 2 : ℝ) : ℂ) * v (x, y))‖ ^ 2 = (B * x / 2) ^ 2 * ‖v (x, y)‖ ^ 2 := by
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hn] at h2
      have hmy : fderiv ℝ v (x, y) (0, 1) + -(Complex.I * ((B * x / 2 : ℝ) : ℂ) * v (x, y)) =
          magneticY B v (x, y) := by simp [magneticY, sub_eq_add_neg]
      rw [hmy] at h2; linarith
    have hx2 : x ^ 2 ≤ 1 / 4 := by
      have hx' : |x| ≤ 1 / 2 := (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩).le
      have hsq : |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx' 2
      rw [sq_abs] at hsq; linarith
    have hy2 : y ^ 2 ≤ 1 / 4 := by
      have hy' : |y| ≤ 1 / 2 := (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩).le
      have hsq : |y| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy' 2
      rw [sq_abs] at hsq; linarith
    have hB2 : B ^ 2 ≤ 1 := by nlinarith
    have hA : (B * y / 2) ^ 2 + (B * x / 2) ^ 2 ≤ 1 / 8 := by
      have hEq : (B * y / 2) ^ 2 + (B * x / 2) ^ 2 = B ^ 2 * (x ^ 2 + y ^ 2) / 4 := by ring
      rw [hEq]; nlinarith [sq_nonneg B]
    have hv2 : 0 ≤ ‖v (x, y)‖ ^ 2 := sq_nonneg _
    simp only [inv_one, one_pow, one_mul]
    nlinarith
  have hi_dx : IntegrableOn (fun p : Plane => ‖fderiv ℝ v p (1, 0)‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp (contDiff_dx hv_cd)).pow 2)
  have hi_dy : IntegrableOn (fun p : Plane => ‖fderiv ℝ v p (0, 1)‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp (contDiff_dy hv_cd)).pow 2)
  have hi_v : IntegrableOn (fun p : Plane => ‖v p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp hv_cd.continuous).pow 2)
  have hi_dxy : IntegrableOn (fun p : Plane => ‖fderiv ℝ v p (1, 0)‖ ^ 2 + ‖fderiv ℝ v p (0, 1)‖ ^ 2)
      unitSquare volume := hi_dx.add hi_dy
  have hi_L1 : IntegrableOn
      (fun p : Plane => (9 / 10 : ℝ) * (‖fderiv ℝ v p (1, 0)‖ ^ 2 + ‖fderiv ℝ v p (0, 1)‖ ^ 2))
      unitSquare volume := hi_dxy.const_mul (9 / 10)
  have hi_L2 : IntegrableOn (fun p : Plane => (9 / 8 : ℝ) * ‖v p‖ ^ 2) unitSquare volume :=
    hi_v.const_mul (9 / 8)
  have hi_L : IntegrableOn
      (fun p : Plane => (9 / 10 : ℝ) * (‖fderiv ℝ v p (1, 0)‖ ^ 2 + ‖fderiv ℝ v p (0, 1)‖ ^ 2) -
        (9 / 8 : ℝ) * ‖v p‖ ^ 2) unitSquare volume := hi_L1.sub hi_L2
  have hi_R : IntegrableOn
      (fun p : Plane => (1 : ℝ)⁻¹ ^ 2 * ‖magneticX B v p‖ ^ 2 + (1 : ℝ) ^ 2 * ‖magneticY B v p‖ ^ 2)
      unitSquare volume :=
    ((integrableOn_unitSquare_of_continuous ((continuous_norm.comp (continuous_magneticX B hv_cd)).pow 2)).const_mul _).add
      ((integrableOn_unitSquare_of_continuous ((continuous_norm.comp (continuous_magneticY B hv_cd)).pow 2)).const_mul _)
  have hint := setIntegral_mono_on hi_L hi_R (measurableSet_Ioo.prod measurableSet_Ioo) hpt
  rw [MeasureTheory.integral_sub hi_L1 hi_L2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_add hi_dx hi_dy,
    MeasureTheory.integral_const_mul] at hint
  have hmass_nn : 0 ≤ mass v :=
    setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => sq_nonneg _
  change _ ≤ quadraticForm 1 B v at hint
  unfold mass at hgrad hmass_nn ⊢
  linarith

/-! ### Part 4: Magnetic-energy splitting, shifted Cauchy-Schwarz, and proof of `H1` -/

private lemma quadraticForm_eq_add (a B : ℝ) {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) :
    quadraticForm a B u =
      a⁻¹ ^ 2 * (∫ p in unitSquare, ‖magneticX B u p‖ ^ 2) +
      a ^ 2 * (∫ p in unitSquare, ‖magneticY B u p‖ ^ 2) := by
  unfold quadraticForm
  have hiX : IntegrableOn (fun p : Plane => ‖magneticX B u p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp (continuous_magneticX B hu)).pow 2)
  have hiY : IntegrableOn (fun p : Plane => ‖magneticY B u p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous ((continuous_norm.comp (continuous_magneticY B hu)).pow 2)
  have hiX' : IntegrableOn (fun p : Plane => a⁻¹ ^ 2 * ‖magneticX B u p‖ ^ 2) unitSquare volume :=
    hiX.const_mul _
  have hiY' : IntegrableOn (fun p : Plane => a ^ 2 * ‖magneticY B u p‖ ^ 2) unitSquare volume :=
    hiY.const_mul _
  rw [MeasureTheory.integral_add hiX' hiY',
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

private lemma lowestEigenvalue_mul_mass_le (B : ℝ) {v : Plane → ℂ}
    (hv_cd : ContDiff ℝ ∞ v) (hv_supp : tsupport v ⊆ unitSquare) :
    lowestEigenvalue 1 B * mass v ≤ quadraticForm 1 B v := by
  have hnn : 0 ≤ mass v :=
    setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hnn with hm0 | hpos
  · rw [← hm0, mul_zero]
    exact setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => by positivity
  · have hmem : quadraticForm 1 B v / mass v ∈
        {r | ∃ w : Plane → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ unitSquare ∧
          0 < mass w ∧ r = quadraticForm 1 B w / mass w} :=
      ⟨v, hv_cd, hasCompactSupport_of_tsupport_unitSquare hv_supp, hv_supp, hpos, rfl⟩
    have hle : lowestEigenvalue 1 B ≤ quadraticForm 1 B v / mass v :=
      csInf_le (lowestEigenvalue_bddBelow 1 B) hmem
    exact (le_div_iff₀ hpos).mp hle

private lemma shifted_cs_magneticX (B : ℝ) {f g : Plane → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : tsupport f ⊆ unitSquare)
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : tsupport g ⊆ unitSquare)
    (hortho : ∫ p in unitSquare, (starRingEnd ℂ (f p) * g p).re = 0) :
    (∫ p in unitSquare, (starRingEnd ℂ (magneticX B f p) * magneticX B g p).re) ^ 2 ≤
      ((∫ p in unitSquare, ‖magneticX B f p‖ ^ 2) - Real.pi ^ 2 * mass f) *
      ((∫ p in unitSquare, ‖magneticX B g p‖ ^ 2) - Real.pi ^ 2 * mass g) := by
  let A := (∫ p in unitSquare, ‖magneticX B f p‖ ^ 2) - Real.pi ^ 2 * mass f
  let D := (∫ p in unitSquare, ‖magneticX B g p‖ ^ 2) - Real.pi ^ 2 * mass g
  let C := ∫ p in unitSquare, (starRingEnd ℂ (magneticX B f p) * magneticX B g p).re
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * C * t + D * t ^ 2 := by
    intro t
    let w : Plane → ℂ := fun p => f p + (t : ℂ) * g p
    have hw_cd : ContDiff ℝ ∞ w := hf_cd.add (contDiff_const.mul hg_cd)
    have hw_supp : tsupport w ⊆ unitSquare :=
      tsupport_add_subset_unitSquare hf_supp (tsupport_const_mul_subset hg_supp)
    have hpoinc := magneticX_integral_ge B hw_cd (hasCompactSupport_of_tsupport_unitSquare hw_supp) hw_supp
    have hmw : mass w = mass f + t ^ 2 * mass g := by
      unfold mass
      have hpt : (fun p : Plane => ‖w p‖ ^ 2) =
          fun p => (‖f p‖ ^ 2 + t ^ 2 * ‖g p‖ ^ 2) + 2 * t * (starRingEnd ℂ (f p) * g p).re := by
        ext p; dsimp [w]
        rw [norm_add_sq_complex, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hre : (starRingEnd ℂ (f p) * ((t : ℂ) * g p)).re = t * (starRingEnd ℂ (f p) * g p).re := by
          have : starRingEnd ℂ (f p) * ((t : ℂ) * g p) = (t : ℂ) * (starRingEnd ℂ (f p) * g p) := by ring
          rw [this, Complex.re_ofReal_mul]
        rw [hre]; ring
      rw [hpt]
      have hif : IntegrableOn (fun p : Plane => ‖f p‖ ^ 2) unitSquare volume :=
        integrableOn_unitSquare_of_continuous ((continuous_norm.comp hf_cd.continuous).pow 2)
      have hig : IntegrableOn (fun p : Plane => ‖g p‖ ^ 2) unitSquare volume :=
        integrableOn_unitSquare_of_continuous ((continuous_norm.comp hg_cd.continuous).pow 2)
      have hic : IntegrableOn (fun p : Plane => (starRingEnd ℂ (f p) * g p).re) unitSquare volume :=
        integrableOn_unitSquare_of_continuous
          (Complex.continuous_re.comp ((Complex.continuous_conj.comp hf_cd.continuous).mul hg_cd.continuous))
      have h12 : IntegrableOn (fun p : Plane => ‖f p‖ ^ 2 + t ^ 2 * ‖g p‖ ^ 2) unitSquare volume :=
        hif.add (hig.const_mul (t ^ 2))
      have hic' : IntegrableOn (fun p : Plane => (2 * t) * (starRingEnd ℂ (f p) * g p).re) unitSquare volume :=
        hic.const_mul (2 * t)
      rw [MeasureTheory.integral_add h12 hic',
        MeasureTheory.integral_add hif (hig.const_mul (t ^ 2)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hortho, mul_zero, add_zero]
    have hXw : ∫ p in unitSquare, ‖magneticX B w p‖ ^ 2 =
        (∫ p in unitSquare, ‖magneticX B f p‖ ^ 2) + 2 * C * t +
        t ^ 2 * (∫ p in unitSquare, ‖magneticX B g p‖ ^ 2) := by
      have hpt : (fun p : Plane => ‖magneticX B w p‖ ^ 2) =
          fun p => (‖magneticX B f p‖ ^ 2 + t ^ 2 * ‖magneticX B g p‖ ^ 2) +
            2 * t * (starRingEnd ℂ (magneticX B f p) * magneticX B g p).re := by
        ext p
        have hm : magneticX B w p = magneticX B f p + (t : ℂ) * magneticX B g p := by
          dsimp [w]
          rw [magneticX_add B hf_cd (contDiff_const.mul hg_cd) p, magneticX_smul B t hg_cd p]
        rw [hm, norm_add_sq_complex, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hre : (starRingEnd ℂ (magneticX B f p) * ((t : ℂ) * magneticX B g p)).re =
            t * (starRingEnd ℂ (magneticX B f p) * magneticX B g p).re := by
          have : starRingEnd ℂ (magneticX B f p) * ((t : ℂ) * magneticX B g p) =
              (t : ℂ) * (starRingEnd ℂ (magneticX B f p) * magneticX B g p) := by ring
          rw [this, Complex.re_ofReal_mul]
        rw [hre]; ring
      rw [hpt]
      have hif : IntegrableOn (fun p : Plane => ‖magneticX B f p‖ ^ 2) unitSquare volume :=
        integrableOn_unitSquare_of_continuous
          ((continuous_norm.comp (continuous_magneticX B hf_cd)).pow 2)
      have hig : IntegrableOn (fun p : Plane => ‖magneticX B g p‖ ^ 2) unitSquare volume :=
        integrableOn_unitSquare_of_continuous
          ((continuous_norm.comp (continuous_magneticX B hg_cd)).pow 2)
      have hic : IntegrableOn (fun p : Plane => (starRingEnd ℂ (magneticX B f p) * magneticX B g p).re)
          unitSquare volume :=
        integrableOn_unitSquare_of_continuous
          (Complex.continuous_re.comp
            ((Complex.continuous_conj.comp (continuous_magneticX B hf_cd)).mul
              (continuous_magneticX B hg_cd)))
      have h12 : IntegrableOn (fun p : Plane => ‖magneticX B f p‖ ^ 2 + t ^ 2 * ‖magneticX B g p‖ ^ 2)
          unitSquare volume := hif.add (hig.const_mul (t ^ 2))
      have hic' : IntegrableOn (fun p : Plane => (2 * t) * (starRingEnd ℂ (magneticX B f p) * magneticX B g p).re)
          unitSquare volume := hic.const_mul (2 * t)
      rw [MeasureTheory.integral_add h12 hic',
        MeasureTheory.integral_add hif (hig.const_mul (t ^ 2)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      dsimp [C]; ring
    rw [hmw, hXw] at hpoinc
    dsimp [A, D, C] at hpoinc ⊢; linarith
  have hD_nn : 0 ≤ D := by
    have := magneticX_integral_ge B hg_cd (hasCompactSupport_of_tsupport_unitSquare hg_supp) hg_supp
    dsimp [D]; linarith
  rcases eq_or_lt_of_le hD_nn with hD0 | hDpos
  · have hC0 : C = 0 := by
      by_contra hne
      have h1 := hquad (-((A + 1) / (2 * C)))
      rw [← hD0, zero_mul, add_zero] at h1
      have h2 : 2 * C * -((A + 1) / (2 * C)) = -(A + 1) := by field_simp [hne]
      linarith
    change C ^ 2 ≤ A * D
    rw [hC0, ← hD0]; norm_num
  · have h0 := hquad (-C / D)
    have hmul : 0 ≤ D * (A + 2 * C * (-C / D) + D * (-C / D) ^ 2) := mul_nonneg hDpos.le h0
    have hne : D ≠ 0 := hDpos.ne'
    have hsimp : D * (A + 2 * C * (-C / D) + D * (-C / D) ^ 2) = A * D - C ^ 2 := by
      field_simp [hne]; ring
    linarith

private lemma algebraic_quadratic_bound {a B Qp Qm mp mm C lam1 : ℝ}
    (ha : 1 < a) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hwin : a ^ 2 + a⁻¹ ^ 2 < 2 + B ^ 2 / (8 * Real.pi ^ 2))
    (hmp_nn : 0 ≤ mp) (hmm_nn : 0 ≤ mm)
    (hlam1_ge : 2 * Real.pi ^ 2 ≤ lam1) (hlam1_le : lam1 ≤ 2 * Real.pi ^ 2 + B ^ 2 / 8)
    (hQp_ge : lam1 * mp ≤ Qp) (hQm_ge : 27 * mm ≤ Qm)
    (hcs4 : (2 * C) ^ 2 ≤ (Qp - 2 * Real.pi ^ 2 * mp) * (Qm - 2 * Real.pi ^ 2 * mm)) :
    lam1 * (mp + mm) ≤ ((a ^ 2 + a⁻¹ ^ 2) / 2) * (Qp + Qm) - (a ^ 2 - a⁻¹ ^ 2) * (2 * C) := by
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2_ge9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [hpi_gt3]
  have hpi2_le10 : Real.pi ^ 2 ≤ 10 := by
    have h315 : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [hpi_gt3, h315]
  have hB2 : B ^ 2 ≤ 1 := by nlinarith [hB0, hB1]
  have ha_ne : a ≠ 0 := by linarith
  let Ap := Qp - 2 * Real.pi ^ 2 * mp
  let Am := Qm - 2 * Real.pi ^ 2 * mm
  let δ := lam1 - 2 * Real.pi ^ 2
  let c := (a ^ 2 + a⁻¹ ^ 2) / 2
  let s := (a ^ 2 - a⁻¹ ^ 2) / 2
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / 8 := by dsimp only [δ]; linarith [hlam1_le, hB2]
  have hAp_ge : δ * mp ≤ Ap := by dsimp only [Ap, δ]; linarith [hQp_ge]
  have hAp_nn : 0 ≤ Ap := le_trans (mul_nonneg hδ0 hmp_nn) hAp_ge
  have hAm_ge : 7 * mm ≤ Am := by
    dsimp only [Am]
    have : 2 * Real.pi ^ 2 * mm ≤ 20 * mm := mul_le_mul_of_nonneg_right (by linarith [hpi2_le10]) hmm_nn
    linarith [hQm_ge]
  have hAm_nn : 0 ≤ Am := le_trans (by linarith [hmm_nn]) hAm_ge
  have hcs_id : c ^ 2 - s ^ 2 = 1 := by
    dsimp only [c, s]; field_simp [ha_ne]; ring
  have hc_gt1 : 1 < c := by
    have hsq : 0 < (a - a⁻¹) ^ 2 := sq_pos_of_ne_zero (by
      intro h; have h1 : a ^ 2 = 1 := by field_simp [ha_ne] at h; linarith
      nlinarith [ha])
    have h2 : a ^ 2 + a⁻¹ ^ 2 = 2 + (a - a⁻¹) ^ 2 := by field_simp [ha_ne]; ring
    dsimp only [c]; linarith
  have hc_lt2 : c < 2 := by
    have hpi8 : (8 : ℝ) * Real.pi ^ 2 > 1 := by linarith [hpi2_ge9]
    have hfrac : B ^ 2 / (8 * Real.pi ^ 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [hB2, hpi8]
    dsimp only [c]; linarith [hwin]
  let L1 := c * Qp - lam1 * mp
  let L2 := c * Qm - lam1 * mm
  have hL1_nn : 0 ≤ L1 := by
    dsimp only [L1]
    have hlam1_nn : 0 ≤ lam1 := by linarith [hlam1_ge, hpi2_ge9]
    have h1 : lam1 * mp ≤ c * (lam1 * mp) := le_mul_of_one_le_left (mul_nonneg hlam1_nn hmp_nn) hc_gt1.le
    have h2 : c * (lam1 * mp) ≤ c * Qp := mul_le_mul_of_nonneg_left hQp_ge (by linarith [hc_gt1])
    linarith
  have hL2_nn : 0 ≤ L2 := by
    dsimp only [L2]
    have hlam1_le21 : lam1 ≤ 21 := by linarith [hlam1_le, hpi2_le10, hB2]
    have h1 : lam1 * mm ≤ 27 * mm := mul_le_mul_of_nonneg_right (by linarith) hmm_nn
    have hQm_nn : 0 ≤ Qm := le_trans (by linarith [hmm_nn]) hQm_ge
    have h2 : Qm ≤ c * Qm := le_mul_of_one_le_left hQm_nn hc_gt1.le
    linarith [hQm_ge]
  have hL1_eq : L1 = (c - 1) * (2 * Real.pi ^ 2 * mp) + c * Ap - δ * mp := by
    dsimp only [L1, Ap, δ]; ring
  have hL2_eq : L2 = (c - 1) * (2 * Real.pi ^ 2 * mm) + c * Am - δ * mm := by
    dsimp only [L2, Am, δ]; ring
  have hL2_lb : (c - (1 / 56 : ℝ)) * Am ≤ L2 := by
    have h1 : δ * mm ≤ (1 / 8 : ℝ) * mm := mul_le_mul_of_nonneg_right hδ_le hmm_nn
    have h2 : 0 ≤ (c - 1) * (2 * Real.pi ^ 2 * mm) :=
      mul_nonneg (by linarith [hc_gt1]) (mul_nonneg (by linarith [hpi2_ge9]) hmm_nn)
    rw [hL2_eq]; linarith [hAm_ge]
  have hdisc : (c ^ 2 - 1) * Ap * Am ≤ L1 * L2 := by
    let α := Ap - δ * mp
    have hα_nn : 0 ≤ α := sub_nonneg.mpr hAp_ge
    have hL1_α : (c - 1) * 18 * mp + c * α ≤ L1 := by
      have h18 : (c - 1) * (18 * mp) ≤ (c - 1) * (2 * Real.pi ^ 2 * mp) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hpi2_ge9]) hmp_nn) (by linarith [hc_gt1])
      have hcd : 0 ≤ (c - 1) * (δ * mp) := mul_nonneg (by linarith [hc_gt1]) (mul_nonneg hδ0 hmp_nn)
      have hAp_def : Ap = δ * mp + α := by dsimp only [α]; ring
      rw [hL1_eq, hAp_def]; linarith
    have hcoeff_mp : (c ^ 2 - 1) * δ ≤ (c - 1) * 18 * (c - 1 / 56) := by
      have hc2 : c ^ 2 - 1 = (c - 1) * (c + 1) := by ring
      have hsub : (c + 1) * δ ≤ 18 * (c - 1 / 56) := by
        have h3 : (c + 1) * δ ≤ 3 * (1 / 8 : ℝ) := mul_le_mul (by linarith [hc_lt2]) hδ_le hδ0 (by norm_num)
        linarith [hc_gt1]
      rw [hc2, mul_assoc]
      calc (c - 1) * ((c + 1) * δ) ≤ (c - 1) * (18 * (c - 1 / 56)) :=
            mul_le_mul_of_nonneg_left hsub (by linarith [hc_gt1])
        _ = (c - 1) * 18 * (c - 1 / 56) := by ring
    have hcoeff_α : c ^ 2 - 1 ≤ c * (c - 1 / 56) := by
      have h1 : c * (1 / 56 : ℝ) ≤ 1 := by linarith [hc_lt2]
      linarith [show c * (c - 1 / 56) = c ^ 2 - c * (1 / 56) by ring]
    have hprod1 : ((c - 1) * 18 * mp + c * α) * ((c - 1 / 56) * Am) ≤ L1 * L2 :=
      mul_le_mul hL1_α hL2_lb (mul_nonneg (by linarith [hc_gt1]) hAm_nn) hL1_nn
    have hprod2 : (c ^ 2 - 1) * (δ * mp + α) * Am ≤
        ((c - 1) * 18 * mp + c * α) * ((c - 1 / 56) * Am) := by
      have hlin : (c ^ 2 - 1) * (δ * mp + α) ≤ ((c - 1) * 18 * mp + c * α) * (c - 1 / 56) := by
        have h1 : (c ^ 2 - 1) * δ * mp ≤ (c - 1) * 18 * (c - 1 / 56) * mp :=
          mul_le_mul_of_nonneg_right hcoeff_mp hmp_nn
        have h2 : (c ^ 2 - 1) * α ≤ c * (c - 1 / 56) * α :=
          mul_le_mul_of_nonneg_right hcoeff_α hα_nn
        linarith
      calc (c ^ 2 - 1) * (δ * mp + α) * Am
          ≤ (((c - 1) * 18 * mp + c * α) * (c - 1 / 56)) * Am :=
            mul_le_mul_of_nonneg_right hlin hAm_nn
        _ = ((c - 1) * 18 * mp + c * α) * ((c - 1 / 56) * Am) := by ring
    have hAp_eq : δ * mp + α = Ap := by dsimp only [α]; ring
    rw [hAp_eq] at hprod2
    exact hprod2.trans hprod1
  have hs2 : s ^ 2 = c ^ 2 - 1 := by linarith [hcs_id]
  have hc2_nn : 0 ≤ c ^ 2 - 1 := by
    have : (1 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ zero_le_one hc_gt1.le 2
    linarith
  have hsq_bound : (s * (2 * C)) ^ 2 ≤ L1 * L2 := by
    calc (s * (2 * C)) ^ 2 = s ^ 2 * (2 * C) ^ 2 := mul_pow _ _ _
      _ = (c ^ 2 - 1) * (2 * C) ^ 2 := by rw [hs2]
      _ ≤ (c ^ 2 - 1) * (Ap * Am) := mul_le_mul_of_nonneg_left hcs4 hc2_nn
      _ = (c ^ 2 - 1) * Ap * Am := by ring
      _ ≤ L1 * L2 := hdisc
  have hsum_ge : 2 * s * (2 * C) ≤ L1 + L2 := by
    have h4 : (2 * s * (2 * C)) ^ 2 ≤ (L1 + L2) ^ 2 := by
      have hsq_d : 0 ≤ (L1 - L2) ^ 2 := sq_nonneg _
      linarith [show (L1 + L2) ^ 2 = (L1 - L2) ^ 2 + 4 * (L1 * L2) by ring,
        show (2 * s * (2 * C)) ^ 2 = 4 * (s * (2 * C)) ^ 2 by ring, hsq_bound]
    have hnn_sum : 0 ≤ L1 + L2 := add_nonneg hL1_nn hL2_nn
    nlinarith [h4, hnn_sum]
  have hdiff : ((a ^ 2 + a⁻¹ ^ 2) / 2) * (Qp + Qm) - (a ^ 2 - a⁻¹ ^ 2) * (2 * C) - lam1 * (mp + mm) =
      L1 + L2 - 2 * s * (2 * C) := by
    dsimp only [L1, L2, c, s]; ring
  linarith

private lemma algebraic_odd_bound {a B lam1 m Q1 Qa : ℝ}
    (ha : 1 < a) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hwin : a ^ 2 + a⁻¹ ^ 2 < 2 + B ^ 2 / (8 * Real.pi ^ 2))
    (hlam1_le : lam1 ≤ 2 * Real.pi ^ 2 + B ^ 2 / 8)
    (hm_nn : 0 ≤ m) (hq1 : 27 * m ≤ Q1) (hQa_ge : a⁻¹ ^ 2 * Q1 ≤ Qa) :
    lam1 * m ≤ Qa := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hB2 : B ^ 2 ≤ 1 := by nlinarith
  have hlam1_lt20 : lam1 ≤ 20 := by nlinarith
  have ha_ne : a ≠ 0 := by linarith
  have hfrac_lt : B ^ 2 / (8 * Real.pi ^ 2) < 1 / 70 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ha2_lt : a ^ 2 < 1.25 := by
    have hsum : a ^ 2 + a⁻¹ ^ 2 < 2.02 := by linarith
    have hpos : 0 < a ^ 2 := sq_pos_of_pos (by linarith)
    have hmul : a ^ 4 + 1 < 2.02 * a ^ 2 := by
      have hinv : a ^ 2 * a⁻¹ ^ 2 = 1 := by field_simp [ha_ne]
      nlinarith [mul_lt_mul_of_pos_left hsum hpos]
    nlinarith
  have ha_inv_ge : (4 / 5 : ℝ) ≤ a⁻¹ ^ 2 := by
    have hinv : a ^ 2 * a⁻¹ ^ 2 = 1 := by field_simp [ha_ne]
    have hpos : 0 < a ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  nlinarith

private lemma quadraticForm_ge_of_inv_even {a B : ℝ} (ha : 1 < a) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hwin : a ^ 2 + a⁻¹ ^ 2 < 2 + B ^ 2 / (8 * Real.pi ^ 2))
    {v : Plane → ℂ} (hv_cd : ContDiff ℝ ∞ v) (hv_supp : tsupport v ⊆ unitSquare)
    (hev : ∀ p : Plane, v (-p.1, -p.2) = v p) :
    lowestEigenvalue 1 B * mass v ≤ quadraticForm a B v := by
  let vp : Plane → ℂ := fun p => ((1 / 2 : ℝ) : ℂ) * (v p + v (-p.2, p.1))
  let vm : Plane → ℂ := fun p => ((1 / 2 : ℝ) : ℂ) * (v p - v (-p.2, p.1))
  have hvrot_cd : ContDiff ℝ ∞ (fun p : Plane => v (-p.2, p.1)) := hv_cd.comp rotCLE.contDiff
  have hvp_cd : ContDiff ℝ ∞ vp := contDiff_const.mul (hv_cd.add hvrot_cd)
  have hvm_cd : ContDiff ℝ ∞ vm := contDiff_const.mul (hv_cd.sub hvrot_cd)
  have hvrot_supp : tsupport (fun p : Plane => v (-p.2, p.1)) ⊆ unitSquare := tsupport_comp_rot hv_supp
  have hvp_supp : tsupport vp ⊆ unitSquare :=
    tsupport_const_mul_subset (tsupport_add_subset_unitSquare hv_supp hvrot_supp)
  have hvm_supp : tsupport vm ⊆ unitSquare :=
    tsupport_const_mul_subset (tsupport_sub_subset_unitSquare hv_supp hvrot_supp)
  have hv_eq : ∀ p, v p = vp p + vm p := fun p => by dsimp [vp, vm]; push_cast; ring
  have hvp_rot : ∀ p : Plane, vp (-p.2, p.1) = vp p := fun ⟨x, y⟩ => by
    dsimp [vp]; rw [hev (x, y)]; ring
  have hvm_rot : ∀ p : Plane, vm (-p.2, p.1) = -vm p := fun ⟨x, y⟩ => by
    dsimp [vm]; rw [hev (x, y)]; ring
  have hvm_ev : ∀ p : Plane, vm (-p.1, -p.2) = vm p := fun ⟨x, y⟩ => by
    have h1 := hvm_rot (-y, x)
    have h2 := hvm_rot (x, y)
    dsimp only at h1
    rw [h1, h2, neg_neg]
  -- Orthogonality of vp and vm in L^2
  have hortho_v : ∫ p in unitSquare, (starRingEnd ℂ (vp p) * vm p).re = 0 := by
    have hcont : Continuous fun p : Plane => (starRingEnd ℂ (vp p) * vm p).re :=
      Complex.continuous_re.comp ((Complex.continuous_conj.comp hvp_cd.continuous).mul hvm_cd.continuous)
    have hsym := setIntegral_unitSquare_rot hcont
    have hneg : (fun p : Plane => (starRingEnd ℂ (vp (-p.2, p.1)) * vm (-p.2, p.1)).re) =
        fun p : Plane => -((starRingEnd ℂ (vp p) * vm p).re) := by
      ext p; rw [hvp_rot p, hvm_rot p, mul_neg, Complex.neg_re]
    rw [hneg, integral_neg] at hsym
    linarith
  have hmass_split : mass v = mass vp + mass vm := by
    unfold mass
    have hfn : (fun p : Plane => ‖v p‖ ^ 2) = fun p => ‖vp p + vm p‖ ^ 2 := by
      ext p; rw [hv_eq p]
    rw [hfn]
    exact ortho_of_neg_symm setIntegral_unitSquare_rot hvp_cd.continuous hvm_cd.continuous fun p => by
      rw [hvp_rot p, hvm_rot p, mul_neg, Complex.neg_re]
  -- Symmetry of E_x and E_y for vp and vm
  have hEx_vp_eq : (∫ p in unitSquare, ‖magneticX B vp p‖ ^ 2) =
      ∫ p in unitSquare, ‖magneticY B vp p‖ ^ 2 := by
    have h1 : ∀ p, magneticX B vp p = magneticY B vp (-p.2, p.1) := fun p => by
      have ha := (magnetic_comp_rot B hvp_cd p).1
      have hb : (fun q : Plane => vp (-q.2, q.1)) = vp := funext hvp_rot
      rwa [hb] at ha
    simp_rw [h1]
    exact setIntegral_unitSquare_rot ((continuous_norm.comp (continuous_magneticY B hvp_cd)).pow 2)
  have hEx_vm_eq : (∫ p in unitSquare, ‖magneticX B vm p‖ ^ 2) =
      ∫ p in unitSquare, ‖magneticY B vm p‖ ^ 2 := by
    have h1 : ∀ p, magneticX B vm p = -magneticY B vm (-p.2, p.1) := fun p => by
      have ha := (magnetic_comp_rot B hvm_cd p).1
      have hb : (fun q : Plane => vm (-q.2, q.1)) = fun q => ((-1 : ℝ) : ℂ) * vm q := by
        ext q; rw [hvm_rot q]; simp
      rw [hb, magneticX_smul B (-1) hvm_cd p] at ha
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at ha
      rw [← ha, neg_neg]
    have h2 : (fun p : Plane => ‖magneticX B vm p‖ ^ 2) =
        fun p : Plane => ‖magneticY B vm (-p.2, p.1)‖ ^ 2 := by
      ext p; rw [h1 p, norm_neg]
    rw [h2]
    exact setIntegral_unitSquare_rot ((continuous_norm.comp (continuous_magneticY B hvm_cd)).pow 2)
  -- Cross term relation: Re⟨mY vp, mY vm⟩ = - Re⟨mX vp, mX vm⟩
  let C := ∫ p in unitSquare, (starRingEnd ℂ (magneticX B vp p) * magneticX B vm p).re
  have hcrossY : (∫ p in unitSquare, (starRingEnd ℂ (magneticY B vp p) * magneticY B vm p).re) = -C := by
    have hvp_m : ∀ p, magneticY B vp (-p.2, p.1) = magneticX B vp p := fun p => by
      have ha := (magnetic_comp_rot B hvp_cd p).1
      have hb : (fun q : Plane => vp (-q.2, q.1)) = vp := funext hvp_rot
      rw [hb] at ha; exact ha.symm
    have hvm_m : ∀ p, magneticY B vm (-p.2, p.1) = -magneticX B vm p := fun p => by
      have ha := (magnetic_comp_rot B hvm_cd p).1
      have hb : (fun q : Plane => vm (-q.2, q.1)) = fun q => ((-1 : ℝ) : ℂ) * vm q := by
        ext q; rw [hvm_rot q]; simp
      rw [hb, magneticX_smul B (-1) hvm_cd p] at ha
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at ha
      exact ha.symm
    have hcont : Continuous fun p : Plane => (starRingEnd ℂ (magneticY B vp p) * magneticY B vm p).re :=
      Complex.continuous_re.comp
        ((Complex.continuous_conj.comp (continuous_magneticY B hvp_cd)).mul
          (continuous_magneticY B hvm_cd))
    rw [← setIntegral_unitSquare_rot hcont]
    have hfn : (fun p : Plane => (starRingEnd ℂ (magneticY B vp (-p.2, p.1)) * magneticY B vm (-p.2, p.1)).re) =
        fun p => -((starRingEnd ℂ (magneticX B vp p) * magneticX B vm p).re) := by
      ext p; rw [hvp_m p, hvm_m p, mul_neg, Complex.neg_re]
    rw [hfn, integral_neg]
  -- Expand E_x(v) and E_y(v)
  have hEx_v : (∫ p in unitSquare, ‖magneticX B v p‖ ^ 2) =
      (∫ p in unitSquare, ‖magneticX B vp p‖ ^ 2) +
      (∫ p in unitSquare, ‖magneticX B vm p‖ ^ 2) + 2 * C := by
    have hfn : (fun p : Plane => ‖magneticX B v p‖ ^ 2) =
        fun p => (‖magneticX B vp p‖ ^ 2 + ‖magneticX B vm p‖ ^ 2) +
          2 * (starRingEnd ℂ (magneticX B vp p) * magneticX B vm p).re := by
      ext p
      have hadd : (fun q => vp q + vm q) = v := funext fun q => (hv_eq q).symm
      rw [← hadd, magneticX_add B hvp_cd hvm_cd p, norm_add_sq_complex]
    rw [hfn]
    have h1 : IntegrableOn (fun p : Plane => ‖magneticX B vp p‖ ^ 2) unitSquare volume :=
      integrableOn_unitSquare_of_continuous ((continuous_norm.comp (continuous_magneticX B hvp_cd)).pow 2)
    have h2 : IntegrableOn (fun p : Plane => ‖magneticX B vm p‖ ^ 2) unitSquare volume :=
      integrableOn_unitSquare_of_continuous ((continuous_norm.comp (continuous_magneticX B hvm_cd)).pow 2)
    have hc : IntegrableOn (fun p : Plane => (starRingEnd ℂ (magneticX B vp p) * magneticX B vm p).re)
        unitSquare volume :=
      integrableOn_unitSquare_of_continuous
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp (continuous_magneticX B hvp_cd)).mul
          (continuous_magneticX B hvm_cd)))
    have h12 : IntegrableOn (fun p : Plane => ‖magneticX B vp p‖ ^ 2 + ‖magneticX B vm p‖ ^ 2)
        unitSquare volume := h1.add h2
    have hc2 : IntegrableOn (fun p : Plane => 2 * (starRingEnd ℂ (magneticX B vp p) * magneticX B vm p).re)
        unitSquare volume := hc.const_mul 2
    rw [MeasureTheory.integral_add h12 hc2, MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_const_mul]
  have hEy_v : (∫ p in unitSquare, ‖magneticY B v p‖ ^ 2) =
      (∫ p in unitSquare, ‖magneticY B vp p‖ ^ 2) +
      (∫ p in unitSquare, ‖magneticY B vm p‖ ^ 2) - 2 * C := by
    have hfn : (fun p : Plane => ‖magneticY B v p‖ ^ 2) =
        fun p => (‖magneticY B vp p‖ ^ 2 + ‖magneticY B vm p‖ ^ 2) +
          2 * (starRingEnd ℂ (magneticY B vp p) * magneticY B vm p).re := by
      ext p
      have hadd : (fun q => vp q + vm q) = v := funext fun q => (hv_eq q).symm
      rw [← hadd, magneticY_add B hvp_cd hvm_cd p, norm_add_sq_complex]
    rw [hfn]
    have h1 : IntegrableOn (fun p : Plane => ‖magneticY B vp p‖ ^ 2) unitSquare volume :=
      integrableOn_unitSquare_of_continuous ((continuous_norm.comp (continuous_magneticY B hvp_cd)).pow 2)
    have h2 : IntegrableOn (fun p : Plane => ‖magneticY B vm p‖ ^ 2) unitSquare volume :=
      integrableOn_unitSquare_of_continuous ((continuous_norm.comp (continuous_magneticY B hvm_cd)).pow 2)
    have hc : IntegrableOn (fun p : Plane => (starRingEnd ℂ (magneticY B vp p) * magneticY B vm p).re)
        unitSquare volume :=
      integrableOn_unitSquare_of_continuous
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp (continuous_magneticY B hvp_cd)).mul
          (continuous_magneticY B hvm_cd)))
    have h12 : IntegrableOn (fun p : Plane => ‖magneticY B vp p‖ ^ 2 + ‖magneticY B vm p‖ ^ 2)
        unitSquare volume := h1.add h2
    have hc2 : IntegrableOn (fun p : Plane => 2 * (starRingEnd ℂ (magneticY B vp p) * magneticY B vm p).re)
        unitSquare volume := hc.const_mul 2
    rw [MeasureTheory.integral_add h12 hc2, MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_const_mul, hcrossY]; ring
  -- Now assemble the quadratic algebraic bound!
  let Qp := quadraticForm 1 B vp
  let Qm := quadraticForm 1 B vm
  let mp := mass vp
  let mm := mass vm
  have hQp_eq : Qp = 2 * ∫ p in unitSquare, ‖magneticX B vp p‖ ^ 2 := by
    dsimp [Qp]; rw [quadraticForm_eq_add 1 B hvp_cd, hEx_vp_eq]; simp; ring
  have hQm_eq : Qm = 2 * ∫ p in unitSquare, ‖magneticX B vm p‖ ^ 2 := by
    dsimp [Qm]; rw [quadraticForm_eq_add 1 B hvm_cd, hEx_vm_eq]; simp; ring
  have hQa : quadraticForm a B v =
      ((a ^ 2 + a⁻¹ ^ 2) / 2) * (Qp + Qm) - (a ^ 2 - a⁻¹ ^ 2) * (2 * C) := by
    rw [quadraticForm_eq_add a B hv_cd, hEx_v, hEy_v, ← hEx_vp_eq, ← hEx_vm_eq, hQp_eq, hQm_eq]
    ring
  -- Shifted Cauchy-Schwarz: 4 * C^2 ≤ (Qp - 2π^2 mp) * (Qm - 2π^2 mm)
  have hcs := shifted_cs_magneticX B hvp_cd hvp_supp hvm_cd hvm_supp hortho_v
  have hcs4 : (2 * C) ^ 2 ≤ (Qp - 2 * Real.pi ^ 2 * mp) * (Qm - 2 * Real.pi ^ 2 * mm) := by
    have h1 : (∫ p in unitSquare, ‖magneticX B vp p‖ ^ 2) - Real.pi ^ 2 * mp = (Qp - 2 * Real.pi ^ 2 * mp) / 2 := by
      linarith [hQp_eq]
    have h2 : (∫ p in unitSquare, ‖magneticX B vm p‖ ^ 2) - Real.pi ^ 2 * mm = (Qm - 2 * Real.pi ^ 2 * mm) / 2 := by
      linarith [hQm_eq]
    change C ^ 2 ≤ _ at hcs
    rw [h1, h2] at hcs
    linarith
  have hlam1_ge : 2 * Real.pi ^ 2 ≤ lowestEigenvalue 1 B := by
    have := pi_sq_bound_le_lowestEigenvalue 1 B; simp at this; linarith
  have hlam1_le : lowestEigenvalue 1 B ≤ 2 * Real.pi ^ 2 + B ^ 2 / 8 := lowestEigenvalue_one_le B
  have hQp_ge : lowestEigenvalue 1 B * mp ≤ Qp := lowestEigenvalue_mul_mass_le B hvp_cd hvp_supp
  have hQm_ge : 27 * mm ≤ Qm := q_one_ge_27 hB0.le hB1 hvm_cd hvm_supp (Or.inr ⟨hvm_rot, hvm_ev⟩)
  have hmp_nn : 0 ≤ mp :=
    setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => sq_nonneg _
  have hmm_nn : 0 ≤ mm :=
    setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => sq_nonneg _
  rw [hmass_split, hQa]
  exact algebraic_quadratic_bound ha hB0 hB1 hwin hmp_nn hmm_nn hlam1_ge hlam1_le hQp_ge hQm_ge hcs4

theorem main_H1 : OMA.R_arxiv_2508_16152_R2.H1 := by
  intro a B ha hB0 hB1 hwin
  apply le_csInf (admissible_nonempty a B)
  rintro r ⟨u, hu_cd, _hu_cs, hu_supp, hu_mass, rfl⟩
  rw [le_div_iff₀ hu_mass]
  -- Split u = u_ev + u_od under central inversion (-x, -y)
  let uev : Plane → ℂ := fun p => ((1 / 2 : ℝ) : ℂ) * (u p + u (-p.1, -p.2))
  let uod : Plane → ℂ := fun p => ((1 / 2 : ℝ) : ℂ) * (u p - u (-p.1, -p.2))
  have huinv_cd : ContDiff ℝ ∞ (fun p : Plane => u (-p.1, -p.2)) := hu_cd.comp invCLE.contDiff
  have huev_cd : ContDiff ℝ ∞ uev := contDiff_const.mul (hu_cd.add huinv_cd)
  have huod_cd : ContDiff ℝ ∞ uod := contDiff_const.mul (hu_cd.sub huinv_cd)
  have huinv_supp : tsupport (fun p : Plane => u (-p.1, -p.2)) ⊆ unitSquare := tsupport_comp_inv hu_supp
  have huev_supp : tsupport uev ⊆ unitSquare :=
    tsupport_const_mul_subset (tsupport_add_subset_unitSquare hu_supp huinv_supp)
  have huod_supp : tsupport uod ⊆ unitSquare :=
    tsupport_const_mul_subset (tsupport_sub_subset_unitSquare hu_supp huinv_supp)
  have hu_eq : ∀ p, u p = uev p + uod p := fun p => by dsimp [uev, uod]; push_cast; ring
  have huev_sym : ∀ p : Plane, uev (-p.1, -p.2) = uev p := fun ⟨x, y⟩ => by
    simp only [uev, neg_neg]; ring
  have huod_sym : ∀ p : Plane, uod (-p.1, -p.2) = -uod p := fun ⟨x, y⟩ => by
    simp only [uod, neg_neg]; ring
  -- Orthogonal splitting of mass, E_x, E_y under central inversion
  have hmass_split : mass u = mass uev + mass uod := by
    unfold mass
    have hfn : (fun p : Plane => ‖u p‖ ^ 2) = fun p => ‖uev p + uod p‖ ^ 2 := by
      ext p; rw [hu_eq p]
    rw [hfn]
    exact ortho_of_neg_symm setIntegral_unitSquare_inv huev_cd.continuous huod_cd.continuous fun p => by
      rw [huev_sym p, huod_sym p, mul_neg, Complex.neg_re]
  have hEx_split : (∫ p in unitSquare, ‖magneticX B u p‖ ^ 2) =
      (∫ p in unitSquare, ‖magneticX B uev p‖ ^ 2) +
      (∫ p in unitSquare, ‖magneticX B uod p‖ ^ 2) := by
    have hfn : (fun p : Plane => ‖magneticX B u p‖ ^ 2) =
        fun p => ‖magneticX B uev p + magneticX B uod p‖ ^ 2 := by
      ext p
      have hadd : (fun q => uev q + uod q) = u := funext fun q => (hu_eq q).symm
      rw [← hadd, magneticX_add B huev_cd huod_cd p]
    rw [hfn]
    refine ortho_of_neg_symm setIntegral_unitSquare_inv
      (continuous_magneticX B huev_cd) (continuous_magneticX B huod_cd) fun p => ?_
    have h1 : magneticX B uev (-p.1, -p.2) = -magneticX B uev p := by
      have ha := (magnetic_comp_inv B huev_cd p).1
      have hb : (fun q : Plane => uev (-q.1, -q.2)) = uev := funext huev_sym
      rw [hb] at ha; rw [ha, neg_neg]
    have h2 : magneticX B uod (-p.1, -p.2) = magneticX B uod p := by
      have ha := (magnetic_comp_inv B huod_cd p).1
      have hb : (fun q : Plane => uod (-q.1, -q.2)) = fun q => ((-1 : ℝ) : ℂ) * uod q := by
        ext q; rw [huod_sym q]; simp
      rw [hb, magneticX_smul B (-1) huod_cd p] at ha
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at ha
      exact neg_inj.mp ha.symm
    rw [h1, h2, map_neg, neg_mul, Complex.neg_re]
  have hEy_split : (∫ p in unitSquare, ‖magneticY B u p‖ ^ 2) =
      (∫ p in unitSquare, ‖magneticY B uev p‖ ^ 2) +
      (∫ p in unitSquare, ‖magneticY B uod p‖ ^ 2) := by
    have hfn : (fun p : Plane => ‖magneticY B u p‖ ^ 2) =
        fun p => ‖magneticY B uev p + magneticY B uod p‖ ^ 2 := by
      ext p
      have hadd : (fun q => uev q + uod q) = u := funext fun q => (hu_eq q).symm
      rw [← hadd, magneticY_add B huev_cd huod_cd p]
    rw [hfn]
    refine ortho_of_neg_symm setIntegral_unitSquare_inv
      (continuous_magneticY B huev_cd) (continuous_magneticY B huod_cd) fun p => ?_
    have h1 : magneticY B uev (-p.1, -p.2) = -magneticY B uev p := by
      have ha := (magnetic_comp_inv B huev_cd p).2
      have hb : (fun q : Plane => uev (-q.1, -q.2)) = uev := funext huev_sym
      rw [hb] at ha; rw [ha, neg_neg]
    have h2 : magneticY B uod (-p.1, -p.2) = magneticY B uod p := by
      have ha := (magnetic_comp_inv B huod_cd p).2
      have hb : (fun q : Plane => uod (-q.1, -q.2)) = fun q => ((-1 : ℝ) : ℂ) * uod q := by
        ext q; rw [huod_sym q]; simp
      rw [hb, magneticY_smul B (-1) huod_cd p] at ha
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at ha
      exact neg_inj.mp ha.symm
    rw [h1, h2, map_neg, neg_mul, Complex.neg_re]
  have hQ_split : quadraticForm a B u = quadraticForm a B uev + quadraticForm a B uod := by
    rw [quadraticForm_eq_add a B hu_cd, quadraticForm_eq_add a B huev_cd,
      quadraticForm_eq_add a B huod_cd, hEx_split, hEy_split]
    ring
  -- Bound on u_ev
  have hbound_ev := quadraticForm_ge_of_inv_even ha hB0 hB1 hwin huev_cd huev_supp huev_sym
  -- Bound on u_od: a⁻¹^2 * 27 ≥ λ₁(1, B)
  have hbound_od : lowestEigenvalue 1 B * mass uod ≤ quadraticForm a B uod := by
    have hq1 := q_one_ge_27 hB0.le hB1 huod_cd huod_supp (Or.inl huod_sym)
    have hQa_ge : a⁻¹ ^ 2 * quadraticForm 1 B uod ≤ quadraticForm a B uod := by
      rw [quadraticForm_eq_add a B huod_cd, quadraticForm_eq_add 1 B huod_cd]
      simp only [inv_one, one_pow, one_mul]
      have ha_inv_le : a⁻¹ ^ 2 ≤ a ^ 2 := by
        have h1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
        have h0 : 0 ≤ a⁻¹ := inv_nonneg.mpr (by linarith)
        nlinarith
      have hY_nn : 0 ≤ ∫ p in unitSquare, ‖magneticY B uod p‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => sq_nonneg _
      nlinarith
    have hlam1_le : lowestEigenvalue 1 B ≤ 2 * Real.pi ^ 2 + B ^ 2 / 8 := lowestEigenvalue_one_le B
    have hm_nn : 0 ≤ mass uod :=
      setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun _ _ => sq_nonneg _
    exact algebraic_odd_bound ha hB0 hB1 hwin hlam1_le hm_nn hq1 hQa_ge
  rw [hQ_split, hmass_split]; linarith

end OMA.P_arxiv_2508_16152_R2_H1

theorem OMA.solution : OMA.R_arxiv_2508_16152_R2.H1 :=
  OMA.P_arxiv_2508_16152_R2_H1.main_H1
