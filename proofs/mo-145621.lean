import OMAStatements.S_mo_145621
import Mathlib

-- Problem: Automorphisms of the affine quadric $z_1^2+\dots+z_n^2=1$
-- Upstream: formal-conjectures statements/mo-145621.lean:0 (declaration OMA.S_mo_145621.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
--
-- Outline. The answer is positive for every n.
-- Part 1 (sections P1 to PR): an elementary Oka-Grauert argument. If the automorphism g of the
-- quadric is homotopic to the identity on the real sphere, then g z = A(z) z with an entire
-- orthogonal matrix function A, so F(z) = A(z) z is entire and preserves the quadratic form.
-- Part 2 (sections PT1 to PT6): a homeomorphism of the sphere is homotopic to the identity or
-- to a reflection (suspension, winding number and an integral degree).
-- Part 3 (sections PT7, PU): assembly; the case n = 1 is done by hand.

section P0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-374847.lean#L2165-L2214 (via LTS Wiki)

open scoped Topology Complex

open Set Filter Metric MeasureTheory Complex

namespace OMA.P_mo_374847

def ORect (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}

def CRect (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

lemma ORect_eq_reProdIm (a b c d : ℝ) :
    ORect a b c d = Ioo a b ×ℂ Ioo c d := by
  ext z; simp [ORect, reProdIm, mem_Ioo, and_assoc]

lemma CRect_eq_reProdIm (a b c d : ℝ) :
    CRect a b c d = Icc a b ×ℂ Icc c d := by
  ext z; simp [CRect, reProdIm, mem_Icc, and_assoc]

lemma isOpen_ORect (a b c d : ℝ) : IsOpen (ORect a b c d) := by
  rw [ORect_eq_reProdIm]
  exact isOpen_Ioo.reProdIm isOpen_Ioo

lemma isCompact_CRect (a b c d : ℝ) : IsCompact (CRect a b c d) := by
  rw [CRect_eq_reProdIm]
  exact isCompact_Icc.reProdIm isCompact_Icc

lemma convex_CRect (a b c d : ℝ) : Convex ℝ (CRect a b c d) := by
  rintro z ⟨hz1, hz2, hz3, hz4⟩ w ⟨hw1, hw2, hw3, hw4⟩ α β hα hβ hαβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [add_re, smul_re, smul_eq_mul]
    have h1 : α * a ≤ α * z.re := mul_le_mul_of_nonneg_left hz1 hα
    have h2 : β * a ≤ β * w.re := mul_le_mul_of_nonneg_left hw1 hβ
    linarith [show α * a + β * a = a by rw [← add_mul, hαβ, one_mul]]
  · simp only [add_re, smul_re, smul_eq_mul]
    have h1 : α * z.re ≤ α * b := mul_le_mul_of_nonneg_left hz2 hα
    have h2 : β * w.re ≤ β * b := mul_le_mul_of_nonneg_left hw2 hβ
    linarith [show α * b + β * b = b by rw [← add_mul, hαβ, one_mul]]
  · simp only [add_im, smul_im, smul_eq_mul]
    have h1 : α * c ≤ α * z.im := mul_le_mul_of_nonneg_left hz3 hα
    have h2 : β * c ≤ β * w.im := mul_le_mul_of_nonneg_left hw3 hβ
    linarith [show α * c + β * c = c by rw [← add_mul, hαβ, one_mul]]
  · simp only [add_im, smul_im, smul_eq_mul]
    have h1 : α * z.im ≤ α * d := mul_le_mul_of_nonneg_left hz4 hα
    have h2 : β * w.im ≤ β * d := mul_le_mul_of_nonneg_left hw4 hβ
    linarith [show α * d + β * d = d by rw [← add_mul, hαβ, one_mul]]

lemma ORect_subset_CRect (a b c d : ℝ) : ORect a b c d ⊆ CRect a b c d := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

lemma CRect_mono {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    CRect a₁ b₁ c₁ d₁ ⊆ CRect a₂ b₂ c₂ d₂ := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨ha.trans h1, h2.trans hb, hc.trans h3, h4.trans hd⟩

lemma ORect_mono {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    ORect a₁ b₁ c₁ d₁ ⊆ ORect a₂ b₂ c₂ d₂ := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨lt_of_le_of_lt ha h1, lt_of_lt_of_le h2 hb, lt_of_le_of_lt hc h3, lt_of_lt_of_le h4 hd⟩

lemma CRect_subset_ORect {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₂ < a₁) (hb : b₁ < b₂) (hc : c₂ < c₁) (hd : d₁ < d₂) :
    CRect a₁ b₁ c₁ d₁ ⊆ ORect a₂ b₂ c₂ d₂ := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨lt_of_lt_of_le ha h1, lt_of_le_of_lt h2 hb, lt_of_lt_of_le hc h3, lt_of_le_of_lt h4 hd⟩

lemma log_I_mul_of_re_pos_im_neg {u : ℂ} (hre : 0 < u.re) (him : u.im < 0) :
    Complex.log (I * u) - Complex.log u = I * (Real.pi / 2) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hre
  have harg_lt : u.arg < 0 := Complex.arg_neg_iff.mpr him
  have harg_gt : -(Real.pi / 2) < u.arg := by
    by_contra hle
    push Not at hle
    have hcos_pos : 0 < Real.cos u.arg := by
      rw [Complex.cos_arg hu0]
      exact div_pos hre (norm_pos_iff.mpr hu0)
    have hneg_ge : Real.pi / 2 ≤ -u.arg := by linarith
    have hneg_le : -u.arg ≤ Real.pi := by linarith [Complex.neg_pi_lt_arg u]
    have hcos_nonpos : Real.cos u.arg ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hneg_ge (by linarith [Real.pi_pos])
    linarith
  have hexp : Complex.exp (Complex.log u + I * (Real.pi / 2)) = I * u := by
    rw [Complex.exp_add, Complex.exp_log hu0]
    have : Complex.exp (I * (Real.pi / 2)) = I := by
      rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    rw [this, mul_comm]
  have him_gt : -Real.pi < (Complex.log u + I * (Real.pi / 2)).im := by
    simp only [add_im, log_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re,
      div_ofNat_im, zero_mul, one_mul, zero_add]
    linarith [Real.pi_pos]
  have him_le : (Complex.log u + I * (Real.pi / 2)).im ≤ Real.pi := by
    simp only [add_im, log_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re,
      div_ofNat_im, zero_mul, one_mul, zero_add]
    linarith [Real.pi_pos]
  have hlog : Complex.log (I * u) = Complex.log u + I * (Real.pi / 2) := by
    rw [← hexp, Complex.log_exp him_gt him_le]
  rw [hlog]; ring

lemma integral_inv_horiz {a b y : ℝ} {z c : ℂ} (_hab : a ≤ b)
    (hslit : ∀ x ∈ uIcc a b, c * ((x : ℂ) + (y : ℂ) * I - z) ∈ slitPlane) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - z)⁻¹) =
      Complex.log (c * ((b : ℂ) + (y : ℂ) * I - z)) -
      Complex.log (c * ((a : ℂ) + (y : ℂ) * I - z)) := by
  have hc0 : c ≠ 0 := by
    intro hc
    have h := hslit a left_mem_uIcc
    simp [hc, Complex.zero_notMem_slitPlane] at h
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log (c * ((t : ℂ) + (y : ℂ) * I - z)))
        (((x : ℂ) + (y : ℂ) * I - z)⁻¹) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I - z) 1 x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).sub_const z
    have h2 : HasDerivAt (fun t : ℝ => c * ((t : ℂ) + (y : ℂ) * I - z)) c x := by
      simpa using h1.const_mul c
    have h4 : HasDerivAt (fun t : ℝ => Complex.log (c * ((t : ℂ) + (y : ℂ) * I - z)))
        ((c * ((x : ℂ) + (y : ℂ) * I - z))⁻¹ * c) x :=
      HasDerivAt.comp x (Complex.hasDerivAt_log (hslit x hx)) h2
    have hne : (x : ℂ) + (y : ℂ) * I - z ≠ 0 := by
      intro h0
      have h := hslit x hx
      rw [h0, mul_zero] at h
      exact Complex.zero_notMem_slitPlane h
    convert h4 using 1
    field_simp [hc0, hne]
  have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.inv₀ ?_ ?_
    · exact (Complex.continuous_ofReal.continuousOn.add continuousOn_const).sub continuousOn_const
    · intro x hx h0
      have h := hslit x hx
      rw [h0, mul_zero] at h
      exact Complex.zero_notMem_slitPlane h
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma integral_inv_vert {c₀ d₀ x : ℝ} {z c : ℂ} (_hcd : c₀ ≤ d₀)
    (hslit : ∀ y ∈ uIcc c₀ d₀, c * ((x : ℂ) + (y : ℂ) * I - z) ∈ slitPlane) :
    I * (∫ y : ℝ in c₀..d₀, ((x : ℂ) + (y : ℂ) * I - z)⁻¹) =
      Complex.log (c * ((x : ℂ) + (d₀ : ℂ) * I - z)) -
      Complex.log (c * ((x : ℂ) + (c₀ : ℂ) * I - z)) := by
  have hc0 : c ≠ 0 := by
    intro hc
    have h := hslit c₀ left_mem_uIcc
    simp [hc, Complex.zero_notMem_slitPlane] at h
  have hderiv : ∀ y ∈ uIcc c₀ d₀,
      HasDerivAt (fun t : ℝ => Complex.log (c * ((x : ℂ) + (t : ℂ) * I - z)))
        (I * ((x : ℂ) + (y : ℂ) * I - z)⁻¹) y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I - z) I y := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).sub_const z
    have h2 : HasDerivAt (fun t : ℝ => c * ((x : ℂ) + (t : ℂ) * I - z)) (c * I) y := by
      simpa using h1.const_mul c
    have h4 : HasDerivAt (fun t : ℝ => Complex.log (c * ((x : ℂ) + (t : ℂ) * I - z)))
        ((c * ((x : ℂ) + (y : ℂ) * I - z))⁻¹ * (c * I)) y :=
      HasDerivAt.comp y (Complex.hasDerivAt_log (hslit y hy)) h2
    have hne : (x : ℂ) + (y : ℂ) * I - z ≠ 0 := by
      intro h0
      have h := hslit y hy
      rw [h0, mul_zero] at h
      exact Complex.zero_notMem_slitPlane h
    convert h4 using 1
    field_simp [hc0, hne]
  have hint : IntervalIntegrable (fun y : ℝ => I * ((x : ℂ) + (y : ℂ) * I - z)⁻¹) volume c₀ d₀ := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ ?_)
    · exact (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).sub
        continuousOn_const
    · intro y hy h0
      have h := hslit y hy
      rw [h0, mul_zero] at h
      exact Complex.zero_notMem_slitPlane h
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma boundaryRect_inv_sub {a b c d : ℝ} {z : ℂ} (hz : z ∈ ORect a b c d) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹) -
    (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹) +
    I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹) -
    I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹) = 2 * Real.pi * I := by
  rcases hz with ⟨ha, hb, hc, hd⟩
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hbot := integral_inv_horiz (a := a) (b := b) (y := c) (z := z) (c := I) hab (fun x _ => by
    left; simp; linarith)
  have htop := integral_inv_horiz (a := a) (b := b) (y := d) (z := z) (c := -I) hab (fun x _ => by
    left; simp; linarith)
  have hright := integral_inv_vert (c₀ := c) (d₀ := d) (x := b) (z := z) (c := 1) hcd (fun y _ => by
    left; simp; linarith)
  have hleft := integral_inv_vert (c₀ := c) (d₀ := d) (x := a) (z := z) (c := -1) hcd (fun y _ => by
    left; simp; linarith)
  rw [hbot, htop, hright, hleft]
  set w1 : ℂ := (b : ℂ) + (d : ℂ) * I - z
  set w2 : ℂ := (a : ℂ) + (d : ℂ) * I - z
  set w3 : ℂ := (a : ℂ) + (c : ℂ) * I - z
  set w4 : ℂ := (b : ℂ) + (c : ℂ) * I - z
  have c4 : Complex.log (I * w4) - Complex.log (1 * w4) = I * (Real.pi / 2) := by
    rw [one_mul]
    exact log_I_mul_of_re_pos_im_neg (by simp [w4]; linarith) (by simp [w4]; linarith)
  have c1 : Complex.log (1 * w1) - Complex.log (-I * w1) = I * (Real.pi / 2) := by
    have h := log_I_mul_of_re_pos_im_neg (u := -I * w1)
      (by simp [w1]; linarith) (by simp [w1]; linarith)
    have hmul : I * (-I * w1) = 1 * w1 := by
      calc I * (-I * w1) = -(I * I) * w1 := by ring
        _ = 1 * w1 := by rw [I_mul_I]; ring
    rwa [hmul] at h
  have c2 : Complex.log (-I * w2) - Complex.log (-1 * w2) = I * (Real.pi / 2) := by
    have h := log_I_mul_of_re_pos_im_neg (u := -1 * w2)
      (by simp [w2]; linarith) (by simp [w2]; linarith)
    have hmul : I * (-1 * w2) = -I * w2 := by ring
    rwa [hmul] at h
  have c3 : Complex.log (-1 * w3) - Complex.log (I * w3) = I * (Real.pi / 2) := by
    have h := log_I_mul_of_re_pos_im_neg (u := I * w3)
      (by simp [w3]; linarith) (by simp [w3]; linarith)
    have hmul : I * (I * w3) = -1 * w3 := by
      calc I * (I * w3) = (I * I) * w3 := by ring
        _ = -1 * w3 := by rw [I_mul_I]
    rwa [hmul] at h
  calc (Complex.log (I * w4) - Complex.log (I * w3)) -
        (Complex.log (-I * w1) - Complex.log (-I * w2)) +
        (Complex.log (1 * w1) - Complex.log (1 * w4)) -
        (Complex.log (-1 * w2) - Complex.log (-1 * w3))
      = (Complex.log (I * w4) - Complex.log (1 * w4)) +
        (Complex.log (1 * w1) - Complex.log (-I * w1)) +
        (Complex.log (-I * w2) - Complex.log (-1 * w2)) +
        (Complex.log (-1 * w3) - Complex.log (I * w3)) := by ring
    _ = I * (Real.pi / 2) + I * (Real.pi / 2) + I * (Real.pi / 2) + I * (Real.pi / 2) := by
        rw [c4, c1, c2, c3]
    _ = 2 * Real.pi * I := by ring

theorem cauchy_rect_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b c d : ℝ} {f : ℂ → E} (hfc : ContinuousOn f (CRect a b c d))
    (hfd : DifferentiableOn ℂ f (ORect a b c d)) {z : ℂ} (hz : z ∈ ORect a b c d) :
    (2 * (Real.pi : ℂ) * I) • f z =
      (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)) +
      I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((a : ℂ) + (y : ℂ) * I)) := by
  have hab : a ≤ b := (hz.1.trans hz.2.1).le
  have hcd : c ≤ d := (hz.2.2.1.trans hz.2.2.2).le
  let g : ℂ → E := fun ζ => if ζ = z then deriv f z else (ζ - z)⁻¹ • (f ζ - f z)
  have hfd_z : DifferentiableAt ℂ f z := hfd.differentiableAt ((isOpen_ORect a b c d).mem_nhds hz)
  have hgc : ContinuousOn g (CRect a b c d) := by
    intro ζ hζ
    by_cases hζz : ζ = z
    · subst hζz
      have hlim : Tendsto g (𝓝[≠] ζ) (𝓝 (deriv f ζ)) := by
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hfd_z.hasDerivAt)
        refine hslope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w ≠ ζ := hw
        simp only [g, hne, ↓reduceIte, slope_def_module]
      have hcont : ContinuousAt g ζ :=
        continuousAt_iff_punctured_nhds.mpr (by simpa [g] using hlim)
      exact hcont.continuousWithinAt
    · have hcont_inv : ContinuousWithinAt (fun w => (w - z)⁻¹ • (f w - f z)) (CRect a b c d) ζ := by
        refine ContinuousWithinAt.smul ?_ ((hfc ζ hζ).sub continuousWithinAt_const)
        exact ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr hζz))
      refine hcont_inv.congr_of_eventuallyEq ?_ (by simp [g, hζz])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hζz)] with w hw
      simp [g, hw]
  have hgd : ∀ w ∈ Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d) \ {z},
      DifferentiableAt ℂ g w := by
    intro w ⟨hw, hwz⟩
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd, ← ORect_eq_reProdIm] at hw
    have hwne : w ≠ z := by simpa using hwz
    have hdw : DifferentiableAt ℂ f w := hfd.differentiableAt ((isOpen_ORect a b c d).mem_nhds hw)
    have hdiff : DifferentiableAt ℂ (fun ζ => (ζ - z)⁻¹ • (f ζ - f z)) w :=
      ((differentiableAt_id.sub_const z).inv (sub_ne_zero.mpr hwne)).smul (hdw.sub_const (f z))
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hwne] with ζ hζ
    simp [g, hζ]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g ⟨a, c⟩ ⟨b, d⟩ {z} (countable_singleton z)
    (by
      have heq : uIcc a b ×ℂ uIcc c d = CRect a b c d := by
        rw [CRect_eq_reProdIm, uIcc_of_le hab, uIcc_of_le hcd]
      simpa [heq] using hgc)
    (by simpa using hgd)
  
  have edge_horiz : ∀ y : ℝ, y ∈ ({c, d} : Set ℝ) →
      (∫ x : ℝ in a..b, g ((x : ℂ) + (y : ℂ) * I)) =
        (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I)) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - z)⁻¹) • f z := by
    intro y hy
    have hne : ∀ x ∈ uIcc a b, (x : ℂ) + (y : ℂ) * I ≠ z := by
      intro x _ h0
      have him : y = z.im := by simpa using congrArg Complex.im h0
      rcases hy with rfl | rfl <;> linarith [hz.2.2.1, hz.2.2.2]
    have hmem : ∀ x ∈ uIcc a b, (x : ℂ) + (y : ℂ) * I ∈ CRect a b c d := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      rcases hy with rfl | rfl
      · exact ⟨by simpa using hx.1, by simpa using hx.2, by simp, by simpa using hcd⟩
      · exact ⟨by simpa using hx.1, by simpa using hx.2, by simpa using hcd, by simp⟩
    have hcongr : EqOn (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I))
        (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I) -
          ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f z) (uIcc a b) := by
      intro x hx
      simp only [g, hne x hx, ↓reduceIte, smul_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont1 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I))
        (uIcc a b) := by
      refine ContinuousOn.smul ?_ (hfc.comp ?_ hmem)
      · exact ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).sub continuousOn_const).inv₀
          (fun x hx => sub_ne_zero.mpr (hne x hx))
      · exact Complex.continuous_ofReal.continuousOn.add continuousOn_const
    have hcont2 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹) (uIcc a b) :=
      ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).sub continuousOn_const).inv₀
        (fun x hx => sub_ne_zero.mpr (hne x hx))
    have hcont2' : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f z) (uIcc a b) :=
      hcont2.smul continuousOn_const
    rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2'.intervalIntegrable]
    rw [intervalIntegral.integral_smul_const]
  have edge_vert : ∀ x : ℝ, x ∈ ({a, b} : Set ℝ) →
      (∫ y : ℝ in c..d, g ((x : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - z)⁻¹) • f z := by
    intro x hx
    have hne : ∀ y ∈ uIcc c d, (x : ℂ) + (y : ℂ) * I ≠ z := by
      intro y _ h0
      have hre : x = z.re := by simpa using congrArg Complex.re h0
      rcases hx with rfl | rfl <;> linarith [hz.1, hz.2.1]
    have hmem : ∀ y ∈ uIcc c d, (x : ℂ) + (y : ℂ) * I ∈ CRect a b c d := by
      intro y hy
      rw [uIcc_of_le hcd] at hy
      rcases hx with rfl | rfl
      · exact ⟨by simp, by simpa using hab, by simpa using hy.1, by simpa using hy.2⟩
      · exact ⟨by simpa using hab, by simp, by simpa using hy.1, by simpa using hy.2⟩
    have hcongr : EqOn (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * I))
        (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I) -
          ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f z) (uIcc c d) := by
      intro y hy
      simp only [g, hne y hy, ↓reduceIte, smul_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont1 : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I))
        (uIcc c d) := by
      refine ContinuousOn.smul ?_ (hfc.comp ?_ hmem)
      · exact ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).sub
          continuousOn_const).inv₀ (fun y hy => sub_ne_zero.mpr (hne y hy))
      · exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    have hcont2 : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹) (uIcc c d) :=
      ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).sub
        continuousOn_const).inv₀ (fun y hy => sub_ne_zero.mpr (hne y hy))
    have hcont2' : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f z) (uIcc c d) :=
      hcont2.smul continuousOn_const
    rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2'.intervalIntegrable]
    rw [intervalIntegral.integral_smul_const]
  simp only at hrect
  rw [edge_horiz c (by simp), edge_horiz d (by simp),
      edge_vert b (by simp), edge_vert a (by simp)] at hrect
  have hinv := boundaryRect_inv_sub hz
  have hsmul : ((∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹) +
      I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹) -
      I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹)) • f z =
      (2 * (Real.pi : ℂ) * I) • f z := by
    rw [hinv]
  rw [← hsmul]
  simp only [sub_smul, add_smul, mul_smul] at hrect ⊢
  rw [smul_sub, smul_sub] at hrect
  set A1 := ∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)
  set A2 := ∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)
  set A3 := I • ∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I)
  set A4 := I • ∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((a : ℂ) + (y : ℂ) * I)
  set B1 := (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹) • f z
  set B2 := (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹) • f z
  set B3 := I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹) • f z
  set B4 := I • (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹) • f z
  have heq : (A1 - A2 + A3 - A4) - (B1 - B2 + B3 - B4) = 0 := by
    rw [← hrect]; abel
  exact (sub_eq_zero.mp heq).symm

lemma banachExp_add_of_commute {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x y : A} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

lemma banachExp_continuous {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] :
    Continuous (NormedSpace.exp : A → A) :=
  continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

lemma banachExp_isUnit {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (x : A) :
    IsUnit (NormedSpace.exp x) :=
  NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℂ)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

noncomputable def banachLog {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (x : A) : A :=
  ∑' n : ℕ, -(((n + 1 : ℂ)⁻¹) • x ^ (n + 1))

lemma summable_banachLog {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x : A} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => -(((n + 1 : ℂ)⁻¹) • x ^ (n + 1))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ‖x‖ ^ n * ‖x‖)
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_right ‖x‖) fun n => ?_
  rw [norm_neg, norm_smul, norm_inv]
  have h1 : (‖((n : ℂ) + 1)‖)⁻¹ ≤ 1 := by
    have hge : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
      have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_le_one_of_one_le₀ hge
  calc ‖(n : ℂ) + 1‖⁻¹ * ‖x ^ (n + 1)‖
      ≤ 1 * ‖x ^ (n + 1)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖x ^ (n + 1)‖ := one_mul _
    _ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
    _ = ‖x‖ ^ n * ‖x‖ := pow_succ ‖x‖ n

lemma exp_banachLog {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x : A} (hx : ‖x‖ < 1) : NormedSpace.exp (banachLog x) = 1 - x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [banachLog, NormedSpace.exp_zero]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let R : ℝ := (1 + ‖x‖⁻¹) / 2
  have h1R : 1 < R := by
    have : 1 < ‖x‖⁻¹ := one_lt_inv₀ hxpos |>.mpr hx
    simp only [R]; linarith
  have hRx : R * ‖x‖ < 1 := by
    have : (1 + ‖x‖⁻¹) / 2 * ‖x‖ = (‖x‖ + 1) / 2 := by field_simp [hxpos.ne']
    simp only [R]; linarith
  let U : Set ℝ := Ioo (-R) R
  have hU : IsOpen U := isOpen_Ioo
  let g : ℝ → A := fun t => banachLog ((t : ℂ) • x)
  
  have hcomm_x : ∀ t : ℝ, Commute x (g t) := by
    intro t
    unfold g banachLog
    refine Commute.tsum_right x fun n => ?_
    rw [smul_pow]
    exact (((Commute.pow_right (Commute.refl x) (n + 1)).smul_right _).smul_right _).neg_right
  have hcomm_g : ∀ s t : ℝ, Commute (g s) (g t) := by
    intro s t
    unfold g banachLog
    refine Commute.tsum_left (g t) fun n => ?_
    rw [smul_pow]
    exact ((((hcomm_x t).pow_left (n + 1)).smul_left _).smul_left _).neg_left
  
  let S : ℕ → ℝ → A := fun N t => ∑ n ∈ Finset.range N, -(((n + 1 : ℂ)⁻¹) • ((t : ℂ) • x) ^ (n + 1))
  let S' : ℕ → ℝ → A := fun N t => ∑ n ∈ Finset.range N, -(((t : ℂ) ^ n) • x ^ (n + 1))
  have hS_deriv : ∀ N, ∀ t ∈ U, HasDerivAt (S N) (S' N t) t := by
    intro N t _
    have hterm : ∀ n ∈ Finset.range N,
        HasDerivAt (fun s : ℝ => -(((n + 1 : ℂ)⁻¹) • ((s : ℂ) • x) ^ (n + 1)))
          (-(((t : ℂ) ^ n) • x ^ (n + 1))) t := by
      intro n _
      have heq : (fun s : ℝ => -(((n + 1 : ℂ)⁻¹) • ((s : ℂ) • x) ^ (n + 1))) =
          fun s : ℝ => (-(((n + 1 : ℂ)⁻¹) * (s : ℂ) ^ (n + 1))) • x ^ (n + 1) := by
        ext s; rw [smul_pow, smul_smul, neg_smul]
      rw [heq]
      have hd1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) t := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := t)).fun_pow (n + 1)
        simpa [mul_one] using h
      have hd2 : HasDerivAt (fun s : ℝ => -(((n + 1 : ℂ)⁻¹) * (s : ℂ) ^ (n + 1)))
          (-((t : ℂ) ^ n)) t := by
        have h := (hd1.const_mul ((n + 1 : ℂ)⁻¹)).neg
        have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have heq' : -((n + 1 : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n)) = -((t : ℂ) ^ n) := by
          push_cast
          rw [neg_inj, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        rwa [heq'] at h
      simpa [neg_smul] using hd2.smul_const (x ^ (n + 1))
    simpa [S, S'] using HasDerivAt.fun_sum hterm
  let g' : ℝ → A := fun t => -(x * Ring.inverse (1 - (t : ℂ) • x))
  have hS'_unif : TendstoUniformlyOn S' g' atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set ρ : ℝ := R * ‖x‖
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ < 1 := hRx
    have htend : Tendsto (fun N : ℕ => ‖x‖ * ρ ^ N / (1 - ρ)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul ‖x‖).div_const (1 - ρ)
    obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp htend).2 ε hε).exists_forall_of_atTop
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN t ht
    have htx_lt : ‖(t : ℂ) • x‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have htab : |t| < R := abs_lt.mpr ⟨ht.1, ht.2⟩
      exact (mul_lt_mul_of_pos_right htab hxpos).trans hRx
    have hinv_eq : Ring.inverse (1 - (t : ℂ) • x) = ∑' n : ℕ, ((t : ℂ) • x) ^ n :=
      NormedRing.inverse_one_sub _ htx_lt
    have hgeom_sum : Summable (fun n : ℕ => ((t : ℂ) • x) ^ n) :=
      HasSummableGeomSeries.summable_geometric_of_norm_lt_one _ htx_lt
    have hfun : (fun n : ℕ => -(((t : ℂ) ^ n) • x ^ (n + 1))) =
        fun n : ℕ => -(x * ((t : ℂ) • x) ^ n) := by
      ext n; rw [smul_pow, mul_smul_comm, ← pow_succ']
    have hg'_eq : g' t = ∑' n : ℕ, -(((t : ℂ) ^ n) • x ^ (n + 1)) := by
      rw [hfun, tsum_neg, hgeom_sum.tsum_mul_left, ← hinv_eq]
    have hsum' : Summable (fun n : ℕ => -(((t : ℂ) ^ n) • x ^ (n + 1))) :=
      hfun ▸ (hgeom_sum.mul_left x).neg
    rw [dist_eq_norm, hg'_eq]
    have hrem : (∑' n : ℕ, -(((t : ℂ) ^ n) • x ^ (n + 1))) - S' N t =
        ∑' k : ℕ, -(((t : ℂ) ^ (N + k)) • x ^ (N + k + 1)) := by
      have htsum := hsum'.sum_add_tsum_nat_add N
      unfold S'
      rw [← htsum, add_sub_cancel_left]
      congr 1; ext k; rw [add_comm k N]
    rw [hrem]
    have hpt_le : ∀ k : ℕ, ‖-(((t : ℂ) ^ (N + k)) • x ^ (N + k + 1))‖ ≤ ‖x‖ * ρ ^ N * ρ ^ k := by
      intro k
      rw [norm_neg, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have htab : |t| ≤ R := (abs_lt.mpr ⟨ht.1, ht.2⟩).le
      calc |t| ^ (N + k) * ‖x ^ (N + k + 1)‖
          ≤ |t| ^ (N + k) * ‖x‖ ^ (N + k + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.succ_pos _)) (by positivity)
        _ ≤ R ^ (N + k) * ‖x‖ ^ (N + k + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) htab _) (by positivity)
        _ = ‖x‖ * ρ ^ N * ρ ^ k := by
            simp only [ρ, mul_pow, pow_succ, pow_add]; ring
    have hgeom_sum' : Summable (fun k : ℕ => ‖x‖ * ρ ^ N * ρ ^ k) :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left (‖x‖ * ρ ^ N)
    have hnorm_sum' : Summable (fun k : ℕ => ‖-(((t : ℂ) ^ (N + k)) • x ^ (N + k + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hgeom_sum'
    have hle : ‖∑' k : ℕ, -(((t : ℂ) ^ (N + k)) • x ^ (N + k + 1))‖ ≤
        ∑' k : ℕ, ‖x‖ * ρ ^ N * ρ ^ k :=
      (norm_tsum_le_tsum_norm hnorm_sum').trans (Summable.tsum_le_tsum hpt_le hnorm_sum' hgeom_sum')
    have htsum_eq : ∑' k : ℕ, ‖x‖ * ρ ^ N * ρ ^ k = ‖x‖ * ρ ^ N / (1 - ρ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
    exact (hle.trans_eq htsum_eq).trans_lt (hN₀ N hN)
  have hg_deriv : ∀ t ∈ U, HasDerivAt g (g' t) t := by
    intro t ht
    refine hasDerivAt_of_tendstoLocallyUniformlyOn hU hS'_unif.tendstoLocallyUniformlyOn
      (Eventually.of_forall hS_deriv) (fun s hs => ?_) ht
    have hs_lt : ‖(s : ℂ) • x‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_right (abs_lt.mpr ⟨hs.1, hs.2⟩) hxpos).trans hRx
    exact (summable_banachLog hs_lt).hasSum.tendsto_sum_nat
  
  let Φ : ℝ → A := fun t => NormedSpace.exp (-g t) * (1 - (t : ℂ) • x)
  have hΦ_deriv : ∀ t ∈ U, HasDerivAt Φ 0 t := by
    intro t ht
    have ht_lt : ‖(t : ℂ) • x‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_right (abs_lt.mpr ⟨ht.1, ht.2⟩) hxpos).trans hRx
    have hexp_deriv : HasDerivAt (fun s : ℝ => NormedSpace.exp (-g s))
        (NormedSpace.exp (-g t) * (-g' t)) t := by
      have hsub_deriv : HasDerivAt (fun s : ℝ => (-g s) - (-g t)) (-g' t) t := by
        simpa using (hg_deriv t ht).neg.sub_const (-g t)
      have h0 : (-g t) - (-g t) = 0 := sub_self _
      have hcomp : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-g s) - (-g t))) (-g' t) t := by
        have hf0 : HasFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) ((-g t) - (-g t)) := by
          rw [h0]
          exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
        simpa [Function.comp_def] using hf0.comp_hasDerivAt t hsub_deriv
      have hmul := hcomp.const_mul (NormedSpace.exp (-g t))
      refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only
      have hc : Commute (-g t) ((-g s) - (-g t)) :=
        ((hcomm_g t s).neg_left.neg_right).sub_right (Commute.refl (-g t))
      rw [← banachExp_add_of_commute hc, add_sub_cancel]
    have hlin_deriv : HasDerivAt (fun s : ℝ => (1 : A) - (s : ℂ) • x) (-x) t := by
      have hd : HasDerivAt (fun s : ℝ => (s : ℂ) • x) x t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const x
      simpa using hd.const_sub 1
    have hprod := hexp_deriv.mul hlin_deriv
    have hunit : IsUnit (1 - (t : ℂ) • x) := (Units.oneSub ((t : ℂ) • x) ht_lt).isUnit
    have hinv_mul : Ring.inverse (1 - (t : ℂ) • x) * (1 - (t : ℂ) • x) = 1 :=
      Ring.inverse_mul_cancel _ hunit
    have hzero_d : NormedSpace.exp (-g t) * -g' t * (1 - (t : ℂ) • x) +
        NormedSpace.exp (-g t) * -x = 0 := by
      simp only [g', neg_neg]
      calc NormedSpace.exp (-g t) * (x * Ring.inverse (1 - (t : ℂ) • x)) * (1 - (t : ℂ) • x) +
            NormedSpace.exp (-g t) * (-x)
          = NormedSpace.exp (-g t) * (x * (Ring.inverse (1 - (t : ℂ) • x) * (1 - (t : ℂ) • x))) +
            NormedSpace.exp (-g t) * (-x) := by noncomm_ring
        _ = NormedSpace.exp (-g t) * (x * 1) + NormedSpace.exp (-g t) * (-x) := by rw [hinv_mul]
        _ = 0 := by noncomm_ring
    rwa [hzero_d] at hprod
  have hconst : Φ 1 = Φ 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (f := Φ)
      (f' := fun _ => (0 : A))
      (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        exact hΦ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    exact sub_eq_zero.mp hint.symm
  have hΦ0 : Φ 0 = 1 := by
    simp [Φ, g, banachLog, NormedSpace.exp_zero]
  have hΦ1 : NormedSpace.exp (-banachLog x) * (1 - x) = 1 := by
    rw [hΦ0] at hconst
    simpa [Φ, g] using hconst
  calc NormedSpace.exp (banachLog x)
      = NormedSpace.exp (banachLog x) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (banachLog x) * (NormedSpace.exp (-banachLog x) * (1 - x)) := by rw [hΦ1]
    _ = (NormedSpace.exp (banachLog x) * NormedSpace.exp (-banachLog x)) * (1 - x) := by rw [mul_assoc]
    _ = NormedSpace.exp (banachLog x + -banachLog x) * (1 - x) := by
        rw [banachExp_add_of_commute (Commute.refl _).neg_right]
    _ = 1 - x := by rw [add_neg_cancel, NormedSpace.exp_zero, one_mul]

end OMA.P_mo_374847

end P0

section P1

open scoped Topology Complex
open Set Filter Metric MeasureTheory

namespace Oka

section Analysis
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_fderiv_le_aux {f : V → E} {c : V} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c r)) (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f c‖ ≤ 2 * M / r := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c hc)
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball hd _ hr
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  calc _ ≤ ‖f z‖ + ‖f c‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hM z hz) (hM c hc)
    _ = 2 * M := by ring

theorem quad_rem {f : V → E} {c : V} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c r)) (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M)
    {z : V} (hz : z ∈ ball c r) :
    ‖f z - f c - fderiv ℂ f c (z - c)‖ ≤ 4 * M * (‖z - c‖ / r) ^ 2 := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c hc)
  have hL := norm_fderiv_le_aux hr hd hM
  have hfc : DifferentiableAt ℂ f c := hd.differentiableAt (ball_mem_nhds c hr)
  set L := fderiv ℂ f c
  let g : V → E := fun z => f z - L (z - c)
  have hgc : g c = f c := by simp [g]
  have hgd : DifferentiableOn ℂ g (ball c r) :=
    hd.sub (L.differentiable.comp (differentiable_id.sub_const c)).differentiableOn
  have hmaps : MapsTo g (ball c r) (closedBall (g c) (4 * M)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, hgc]
    have h1 : ‖L (w - c)‖ ≤ 2 * M := by
      calc _ ≤ ‖L‖ * ‖w - c‖ := L.le_opNorm _
        _ ≤ 2 * M / r * r := by
            apply mul_le_mul hL _ (norm_nonneg _) (by positivity)
            rw [mem_ball, dist_eq_norm] at hw; exact hw.le
        _ = 2 * M := by field_simp
    calc ‖f w - L (w - c) - f c‖ = ‖f w - f c - L (w - c)‖ := by congr 1; abel
      _ ≤ ‖f w - f c‖ + ‖L (w - c)‖ := norm_sub_le _ _
      _ ≤ (‖f w‖ + ‖f c‖) + 2 * M := add_le_add (norm_sub_le _ _) h1
      _ ≤ (M + M) + 2 * M := by gcongr; exacts [hM w hw, hM c hc]
      _ = 4 * M := by ring
  have ho : (g · - g c) =o[𝓝 c] (fun w ↦ ‖w - c‖ ^ 1) := by
    have := hfc.hasFDerivAt.isLittleO
    simp only [pow_one]
    refine (this.norm_right).congr_left ?_
    intro w; simp only [g, hgc]; abel
  have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hgd hmaps ho hz
  rw [dist_eq_norm, dist_eq_norm, hgc] at this
  calc _ = ‖g z - f c‖ := by congr 1; simp only [g]; abel
    _ ≤ _ := this

/-- one variable: continuous family, pointwise holomorphic -/
theorem family_one_var {X : Type*} [TopologicalSpace X] [CompactSpace X] [CompleteSpace E]
    {h : ℂ → C(X, E)} {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn h (closedBall c r))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => h z x) (ball c r)) : DifferentiableAt ℂ h c := by
  lift r to NNReal using hr.le
  have hr' : 0 < r := by exact_mod_cast hr
  have hci : CircleIntegrable h c r :=
    ContinuousOn.circleIntegrable hr.le (hc.mono sphere_subset_closedBall)
  have key := hasFPowerSeriesOn_cauchy_integral hci hr'
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ z in C(c, r), (z - w)⁻¹ • h z) c := key.analyticAt.differentiableAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds c hr] with w hw
  ext x
  have hci2 : CircleIntegrable (fun z => (z - w)⁻¹ • h z) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    refine ContinuousOn.smul (f := fun z : ℂ => (z - w)⁻¹) ?_ (hc.mono sphere_subset_closedBall)
    apply ContinuousOn.inv₀ (by fun_prop)
    intro z hz h0
    rw [sub_eq_zero] at h0; subst h0
    exact (mem_ball.1 hw).ne (mem_sphere.1 hz)
  have e1 : (∮ z in C(c, r), (z - w)⁻¹ • h z) x = ∮ z in C(c, r), (z - w)⁻¹ • h z x := by
    simp only [circleIntegral]
    have := (ContinuousMap.evalCLM ℂ x : C(X, E) →L[ℂ] E).intervalIntegral_comp_comm hci2.out
    simpa using this.symm
  have hdc : DiffContOnCl ℂ (fun z => h z x) (ball c r) := by
    refine ⟨hd x, ?_⟩
    rw [closure_ball c hr.ne']
    exact (continuous_eval_const x).comp_continuousOn hc
  have e2 := hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  rw [ContinuousMap.smul_apply, e1, e2]

variable [FiniteDimensional ℂ V]

theorem family_at {X : Type*} [TopologicalSpace X] [CompactSpace X] [CompleteSpace E]
    {F : V → C(X, E)} {Ω : Set V} (hΩ : IsOpen Ω) (hc : ContinuousOn F Ω)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => F z x) Ω) : DifferentiableOn ℂ F Ω := by
  intro z₀ hz₀
  apply DifferentiableAt.differentiableWithinAt
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  have hcb : closedBall z₀ (r/2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hrΩ
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (r/2)).exists_bound_of_continuousOn (hc.mono hcb)
  have hr2 : 0 < r/2 := by linarith
  have hbd : ∀ x, ∀ z ∈ ball z₀ (r/2), ‖F z x‖ ≤ M := fun x z hz =>
    ((F z).norm_coe_le_norm x).trans (hM z (ball_subset_closedBall hz))
  have hdd : ∀ x, DifferentiableOn ℂ (fun z => F z x) (ball z₀ (r/2)) := fun x =>
    (hd x).mono (ball_subset_closedBall.trans hcb)
  let b := Module.finBasis ℂ V
  -- directional derivatives
  have hdir : ∀ v : V, ∃ D : C(X, E), ∀ x, D x = fderiv ℂ (fun z => F z x) z₀ v := by
    intro v
    let ℓ : ℂ → V := fun s => z₀ + s • v
    have hℓc : Continuous ℓ := by fun_prop
    have hℓd : Differentiable ℂ ℓ := by fun_prop
    have : ℓ ⁻¹' (ball z₀ (r/2)) ∈ 𝓝 (0:ℂ) := by
      apply hℓc.continuousAt.preimage_mem_nhds
      simp only [ℓ, zero_smul, add_zero]; exact ball_mem_nhds _ hr2
    obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 this
    have h1 : DifferentiableAt ℂ (fun s => F (ℓ s)) 0 := by
      apply family_one_var hρ
      · exact (hc.mono (ball_subset_closedBall.trans hcb)).comp hℓc.continuousOn hρs
      · intro x
        exact (hdd x).comp hℓd.differentiableOn (fun s hs => hρs (ball_subset_closedBall hs))
    refine ⟨deriv (fun s => F (ℓ s)) 0, fun x => ?_⟩
    have h2 := ((ContinuousMap.evalCLM ℂ x : C(X, E) →L[ℂ] E).hasFDerivAt).comp_hasDerivAt
      (0:ℂ) h1.hasDerivAt
    have h3 : HasFDerivAt (fun z => F z x) (fderiv ℂ (fun z => F z x) z₀) (ℓ 0) := by
      have : ℓ 0 = z₀ := by simp [ℓ]
      rw [this]
      exact ((hdd x).differentiableAt (ball_mem_nhds _ hr2)).hasFDerivAt
    have h4 : HasDerivAt ℓ v 0 := by
      have := ((hasDerivAt_id (0:ℂ)).smul_const v).const_add z₀
      simpa [ℓ] using this
    have h5 := h3.comp_hasDerivAt (0:ℂ) h4
    exact h2.unique h5
  choose D hD using hdir
  let L : V →L[ℂ] C(X, E) := LinearMap.toContinuousLinearMap
    { toFun := D
      map_add' := fun v w => by ext x; simp [hD]
      map_smul' := fun c v => by ext x; simp [hD] }
  have hL : ∀ v x, L v x = fderiv ℂ (fun z => F z x) z₀ v := fun v x => hD v x
  refine HasFDerivAt.differentiableAt (f' := L) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀ (mem_closedBall_self hr2.le))
  set K := 4 * M / (r/2)^2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hδ : 0 < min (r/2) (ε / (K+1)) := lt_min hr2 (by positivity)
  filter_upwards [ball_mem_nhds (0:V) hδ] with v hv
  rw [mem_ball_zero_iff, lt_min_iff] at hv
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  have hz : z₀ + v ∈ ball z₀ (r/2) := by simpa [mem_ball, dist_eq_norm] using hv.1
  have := quad_rem hr2 (hdd x) (hbd x) hz
  simp only [add_sub_cancel_left] at this
  simp only [ContinuousMap.sub_apply, hL]
  refine this.trans ?_
  have e : 4 * M * (‖v‖ / (r/2)) ^ 2 = (K * ‖v‖) * ‖v‖ := by rw [hK]; field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc K * ‖v‖ ≤ (K+1) * (ε / (K+1)) := by
        apply mul_le_mul (by linarith) hv.2.le (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

/-- JH: a jointly continuous family of holomorphic functions is a holomorphic `C(X,E)`-valued map. -/
theorem exists_family {X : Type*} [TopologicalSpace X] [CompactSpace X] [CompleteSpace E]
    {Ω : Set V} (hΩ : IsOpen Ω) {G : V → X → E}
    (hc : ContinuousOn (Function.uncurry G) (Ω ×ˢ univ))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => G z x) Ω) :
    ∃ F : V → C(X, E), DifferentiableOn ℂ F Ω ∧ ∀ z ∈ Ω, ∀ x, F z x = G z x := by
  classical
  have h1 : ∀ z ∈ Ω, Continuous (G z) := by
    intro z hz
    rw [← continuousOn_univ]
    exact hc.comp (by fun_prop : ContinuousOn (fun x => (z, x)) univ) (fun x _ => ⟨hz, mem_univ _⟩)
  let F : V → C(X, E) := fun z => if h : z ∈ Ω then ⟨G z, h1 z h⟩ else 0
  have hF : ∀ z ∈ Ω, ∀ x, F z x = G z x := by
    intro z hz x; simp [F, hz]
  refine ⟨F, ?_, hF⟩
  apply family_at hΩ
  · rw [continuousOn_iff_continuous_restrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have : Continuous (fun p : Ω × X => Function.uncurry G (p.1.1, p.2)) := by
      rw [← continuousOn_univ]
      exact hc.comp (by fun_prop) (fun p _ => ⟨p.1.2, mem_univ _⟩)
    refine this.congr ?_
    intro p
    simp [Function.uncurry, hF p.1.1 p.1.2]
  · intro x
    exact (hd x).congr (fun z hz => hF z hz x)

/-- PI: holomorphy of parametric interval integrals -/
theorem differentiableOn_intervalIntegral [CompleteSpace E]
    {Ω : Set V} (hΩ : IsOpen Ω) {G : V → ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry G) (Ω ×ˢ Icc a b))
    (hd : ∀ t ∈ Icc a b, DifferentiableOn ℂ (fun z => G z t) Ω) :
    DifferentiableOn ℂ (fun z => ∫ t in a..b, G z t) Ω := by
  obtain ⟨F, hF, hFG⟩ := exists_family (X := Icc a b) hΩ (G := fun z t => G z t)
    (hc.comp (by fun_prop : ContinuousOn (fun p : V × Icc a b => (p.1, (p.2:ℝ))) _)
      (fun p hp => ⟨hp.1, p.2.2⟩)) (fun t => hd t t.2)
  let μ : Measure (Icc a b) := volume.comap ((↑) : Icc a b → ℝ)
  haveI : IsFiniteMeasure μ := by
    constructor
    rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc)]
    refine lt_of_le_of_lt (measure_mono (t := Icc a b) (by rintro _ ⟨⟨x, hx⟩, -, rfl⟩; exact hx)) ?_
    simp
  have hint : ∀ h : C(Icc a b, E), Integrable h μ := fun h => by
    have : IntegrableOn h univ μ := h.continuous.continuousOn.integrableOn_compact isCompact_univ
    rwa [integrableOn_univ] at this
  let Λ : C(Icc a b, E) →L[ℂ] E := LinearMap.mkContinuous
    { toFun := fun h => ∫ t, h t ∂μ
      map_add' := fun h k => by simpa using integral_add (hint h) (hint k)
      map_smul' := fun c h => by simpa using integral_smul c (fun t => h t) } (μ.real univ) (by
        intro h
        calc _ ≤ ‖h‖ * μ.real univ := norm_integral_le_of_norm_le_const
              (Eventually.of_forall fun t => h.norm_coe_le_norm t)
          _ = _ := mul_comm _ _)
  refine (Λ.differentiable.comp_differentiableOn hF).congr ?_
  intro z hz
  simp only [Function.comp]
  have : Λ (F z) = ∫ t, F z t ∂μ := rfl
  rw [this, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have e : (fun t : Icc a b => F z t) = fun t : Icc a b => G z t := by ext t; exact hFG z hz t
  rw [e]
  exact (MeasureTheory.integral_subtype_comap (μ := volume) measurableSet_Icc (G z)).symm

/-- W: locally uniform limits -/
theorem differentiableOn_of_tendsto [CompleteSpace E]
    {Ω : Set V} (hΩ : IsOpen Ω) {f : ℕ → V → E} {g : V → E}
    (hd : ∀ n, DifferentiableOn ℂ (f n) Ω)
    (hlim : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, TendstoUniformlyOn f g atTop U) : DifferentiableOn ℂ g Ω := by
  intro z₀ hz₀
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨U, hU, hUl⟩ := hlim z₀ hz₀
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hΩ.mem_nhds hz₀))
  have hrU' : ball z₀ r ⊆ U := fun z hz => (hrU hz).1
  have hrΩ : ball z₀ r ⊆ Ω := fun z hz => (hrU hz).2
  have hdb : ∀ n, DifferentiableOn ℂ (f n) (ball z₀ r) := fun n => (hd n).mono hrΩ
  have hU2 := hUl.mono hrU'
  have hcau := hU2.uniformCauchySeqOn
  rw [Metric.uniformCauchySeqOn_iff] at hcau
  have hLc : CauchySeq (fun n => fderiv ℂ (f n) z₀) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcau (ε * r / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 : ∀ k, DifferentiableAt ℂ (f k) z₀ := fun k =>
      (hdb k).differentiableAt (ball_mem_nhds _ hr)
    rw [dist_eq_norm, ← fderiv_sub (h1 m) (h1 n)]
    have := norm_fderiv_le_aux hr ((hdb m).sub (hdb n)) (M := ε * r / 4) (fun z hz => by
      have := hN m hm n hn z hz
      rw [dist_eq_norm] at this; exact this.le)
    refine lt_of_le_of_lt this ?_
    have : 2 * (ε * r / 4) / r = ε / 2 := by field_simp; norm_num
    rw [this]; linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hLc
  -- uniform bound: f n - f N is small, so consider f n - f N
  obtain ⟨N, hN⟩ := hcau 1 one_pos
  have hdN : DifferentiableAt ℂ (f N) z₀ := (hdb N).differentiableAt (ball_mem_nhds _ hr)
  have hptw : ∀ z ∈ ball z₀ r, Tendsto (fun n => f n z) atTop (𝓝 (g z)) := fun z hz =>
    hU2.tendsto_at hz
  have key : ∀ z ∈ ball z₀ r, ‖(g z - f N z) - (g z₀ - f N z₀) - (L - fderiv ℂ (f N) z₀) (z - z₀)‖
      ≤ 4 * 1 * (‖z - z₀‖ / r)^2 := by
    intro z hz
    have ht : Tendsto (fun n => (f n z - f N z) - (f n z₀ - f N z₀) -
        (fderiv ℂ (f n) z₀ - fderiv ℂ (f N) z₀) (z - z₀)) atTop
        (𝓝 ((g z - f N z) - (g z₀ - f N z₀) - (L - fderiv ℂ (f N) z₀) (z - z₀))) := by
      refine (((hptw z hz).sub_const _).sub ((hptw z₀ (mem_ball_self hr)).sub_const _)).sub ?_
      exact (((ContinuousLinearMap.apply ℂ E (z - z₀)).continuous.tendsto _).comp (hL.sub_const _))
    refine le_of_tendsto ht.norm ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hdn : DifferentiableAt ℂ (f n) z₀ := (hdb n).differentiableAt (ball_mem_nhds _ hr)
    have := quad_rem hr ((hdb n).sub (hdb N)) (M := 1) (fun z hz => by
      have := hN n hn N le_rfl z hz
      rw [dist_eq_norm] at this; exact this.le) hz
    rw [fderiv_sub hdn hdN] at this
    exact this
  have hdiff : HasFDerivAt (fun z => g z - f N z) (L - fderiv ℂ (f N) z₀) z₀ := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hδ : 0 < min r (ε * r^2 / 4) := lt_min hr (by positivity)
    filter_upwards [ball_mem_nhds z₀ hδ] with z hz
    rw [mem_ball, lt_min_iff] at hz
    refine (key z hz.1).trans ?_
    have h2 := hz.2; rw [dist_eq_norm] at h2
    have e : 4 * 1 * (‖z - z₀‖ / r)^2 = (4 * ‖z - z₀‖ / r^2) * ‖z - z₀‖ := by field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have := hdiff.differentiableAt.add hdN
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp

omit [FiniteDimensional ℂ V] in
/-- a differentiable map with values in a closed subspace is differentiable into the subspace -/
theorem differentiableOn_codRestrict {S : Submodule ℂ E} (hS : IsClosed (S : Set E))
    {f : V → E} {Ω : Set V} (hΩ : IsOpen Ω) (hd : DifferentiableOn ℂ f Ω) (hf : ∀ z ∈ Ω, f z ∈ S) :
    ∃ g : V → S, DifferentiableOn ℂ g Ω ∧ ∀ z ∈ Ω, (g z : E) = f z := by
  classical
  let g : V → S := fun z => if h : f z ∈ S then ⟨f z, h⟩ else 0
  have hg : ∀ z ∈ Ω, (g z : E) = f z := fun z hz => by simp [g, hf z hz]
  refine ⟨g, fun z hz => ?_, hg⟩
  apply DifferentiableAt.differentiableWithinAt
  have hfz : HasFDerivAt f (fderiv ℂ f z) z := (hd.differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt
  have hmem : ∀ v, fderiv ℂ f z v ∈ S := by
    intro v
    have h4 : HasDerivAt (fun s : ℂ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add z
    have h5 : HasDerivAt (fun s : ℂ => f (z + s • v)) (fderiv ℂ f z v) 0 := by
      have : HasFDerivAt f (fderiv ℂ f z) (z + (0:ℂ) • v) := by simpa using hfz
      exact this.comp_hasDerivAt (0:ℂ) h4
    rw [hasDerivAt_iff_tendsto_slope] at h5
    apply hS.mem_of_tendsto h5
    have hev : ∀ᶠ s in 𝓝 (0:ℂ), z + s • v ∈ Ω := by
      have : ContinuousAt (fun s : ℂ => z + s • v) 0 := by fun_prop
      apply this.eventually_mem
      simpa using hΩ.mem_nhds hz
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with s hs
    simp only [slope_def_module]
    apply S.smul_mem
    apply S.sub_mem (hf _ hs)
    simpa using hf z hz
  refine HasFDerivAt.differentiableAt (f' := (fderiv ℂ f z).codRestrict S hmem) ?_
  rw [hasFDerivAt_iff_isLittleO] at hfz ⊢
  rw [Asymptotics.isLittleO_iff] at hfz ⊢
  intro ε hε
  filter_upwards [hfz hε, hΩ.mem_nhds hz] with w hw hwΩ
  change ‖((g w - g z - (fderiv ℂ f z).codRestrict S hmem (w - z) : S) : E)‖ ≤ _
  simp only [Submodule.coe_sub, ContinuousLinearMap.coe_codRestrict_apply, hg w hwΩ, hg z hz]
  exact hw

end Analysis
end Oka

end P1

section P2

open scoped Topology Complex
open Set Filter Metric MeasureTheory OMA.P_mo_374847

namespace Oka

section Dom
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {m : ℕ}

def Dom (O : Set ℂ) (ϱ : Fin (m+1) → ℝ) : Set (Fin (m+1) → ℂ) :=
  {z | z 0 ∈ O ∧ ∀ j, j ≠ 0 → ‖z j‖ < ϱ j}

theorem isOpen_Dom {O : Set ℂ} (hO : IsOpen O) (ϱ : Fin (m+1) → ℝ) : IsOpen (Dom O ϱ) := by
  have : Dom O ϱ = (fun z : Fin (m+1) → ℂ => z 0) ⁻¹' O ∩
      ⋂ j : Fin (m+1), {z | j ≠ 0 → ‖z j‖ < ϱ j} := by
    ext z; simp [Dom]
  rw [this]
  refine (hO.preimage (continuous_apply 0)).inter (isOpen_iInter_of_finite fun j => ?_)
  by_cases hj : j = 0
  · simp [hj]
  · simp only [ne_eq, hj, not_false_eq_true, forall_const]
    exact isOpen_lt (by fun_prop) continuous_const

theorem Dom_mono {O O' : Set ℂ} {ϱ ϱ' : Fin (m+1) → ℝ} (h : O ⊆ O') (h' : ∀ j, j ≠ 0 → ϱ j ≤ ϱ' j) :
    Dom O ϱ ⊆ Dom O' ϱ' := fun _ hz => ⟨h hz.1, fun j hj => (hz.2 j hj).trans_le (h' j hj)⟩

/-- closed version -/
def CDom (K : Set ℂ) (ϱ : Fin (m+1) → ℝ) : Set (Fin (m+1) → ℂ) :=
  {z | z 0 ∈ K ∧ ∀ j, j ≠ 0 → ‖z j‖ ≤ ϱ j}

theorem isCompact_CDom {K : Set ℂ} (hK : IsCompact K) (ϱ : Fin (m+1) → ℝ) :
    IsCompact (CDom K ϱ) := by
  have : CDom K ϱ = Set.pi univ (fun j : Fin (m+1) => if j = 0 then K else closedBall 0 (ϱ j)) := by
    ext z
    simp only [CDom, mem_setOf_eq, mem_univ_pi]
    constructor
    · rintro ⟨h0, h⟩ j
      by_cases hj : j = 0
      · subst hj; simpa using h0
      · simpa [hj] using h j hj
    · intro h
      refine ⟨by simpa using h 0, fun j hj => by simpa [hj] using h j⟩
  rw [this]
  apply isCompact_univ_pi
  intro j
  by_cases hj : j = 0
  · simpa [hj] using hK
  · simpa [hj] using isCompact_closedBall (0:ℂ) (ϱ j)

theorem CDom_subset_Dom {K O : Set ℂ} {ϱ ϱ' : Fin (m+1) → ℝ} (h : K ⊆ O)
    (h' : ∀ j, j ≠ 0 → ϱ j < ϱ' j) : CDom K ϱ ⊆ Dom O ϱ' :=
  fun _ hz => ⟨h hz.1, fun j hj => (hz.2 j hj).trans_lt (h' j hj)⟩

theorem Dom_subset_CDom {K O : Set ℂ} {ϱ ϱ' : Fin (m+1) → ℝ} (h : O ⊆ K)
    (h' : ∀ j, j ≠ 0 → ϱ j ≤ ϱ' j) : Dom O ϱ ⊆ CDom K ϱ' :=
  fun _ hz => ⟨h hz.1, fun j hj => (hz.2 j hj).le.trans (h' j hj)⟩

theorem update_mem_Dom {O O' : Set ℂ} {ϱ : Fin (m+1) → ℝ} {z : Fin (m+1) → ℂ} (hz : z ∈ Dom O' ϱ)
    {t : ℂ} (ht : t ∈ O) : Function.update z 0 t ∈ Dom O ϱ := by
  refine ⟨by simpa using ht, fun j hj => ?_⟩
  rw [Function.update_of_ne hj]; exact hz.2 j hj

theorem differentiable_update {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (t : ℂ) :
    Differentiable ℂ (fun z : ι → ℂ => Function.update z j t) := by
  rw [differentiable_pi]
  intro i
  by_cases h : i = j
  · subst h; simp
  · simp only [Function.update_of_ne h]; fun_prop

variable [CompleteSpace E]

theorem side_hol {O O' : Set ℂ} (hO' : IsOpen O') {ϱ : Fin (m+1) → ℝ}
    {f : (Fin (m+1) → ℂ) → E} (hf : DifferentiableOn ℂ f (Dom O ϱ)) {α β : ℝ} (hαβ : α ≤ β)
    {γ : ℝ → ℂ} (hγ : Continuous γ) (hγO : ∀ t ∈ Icc α β, γ t ∈ O) {k : ℝ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k) (Icc α β ×ˢ O'))
    (hk' : ∀ t ∈ Icc α β, DifferentiableOn ℂ (k t) O') :
    DifferentiableOn ℂ (fun z => ∫ t in α..β, k t (z 0) • f (Function.update z 0 (γ t)))
      (Dom O' ϱ) := by
  apply differentiableOn_intervalIntegral (isOpen_Dom hO' ϱ) hαβ
  · apply ContinuousOn.smul
    · exact hk.comp (f := fun p : (Fin (m+1) → ℂ) × ℝ => (p.2, p.1 0)) (by fun_prop)
        (fun p hp => ⟨hp.2, hp.1.1⟩)
    · refine hf.continuousOn.comp (f := fun p : (Fin (m+1) → ℂ) × ℝ =>
        Function.update p.1 0 (γ p.2)) ?_ (fun p hp => update_mem_Dom hp.1 (hγO _ hp.2))
      exact (continuous_fst.update 0 (hγ.comp continuous_snd)).continuousOn
  · intro t ht
    apply DifferentiableOn.smul
    · exact (hk' t ht).comp (by fun_prop) (fun z hz => hz.1)
    · exact hf.comp (differentiable_update 0 (γ t)).differentiableOn
        (fun z hz => update_mem_Dom hz (hγO _ ht))

theorem side_bound {f : (Fin (m+1) → ℂ) → E} {α β : ℝ} (hαβ : α ≤ β)
    {γ : ℝ → ℂ} {k : ℝ → ℂ → ℂ} {z : Fin (m+1) → ℂ} {K M : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ t ∈ Icc α β, ‖k t (z 0)‖ ≤ K) (h2 : ∀ t ∈ Icc α β, ‖f (Function.update z 0 (γ t))‖ ≤ M) :
    ‖∫ t in α..β, k t (z 0) • f (Function.update z 0 (γ t))‖ ≤ K * M * (β - α) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β) (C := K * M)
    (f := fun t => k t (z 0) • f (Function.update z 0 (γ t))) (by
      intro t ht
      rw [uIoc_of_le hαβ] at ht
      have ht' : t ∈ Icc α β := ⟨ht.1.le, ht.2⟩
      rw [norm_smul]
      exact mul_le_mul (h1 t ht') (h2 t ht') (norm_nonneg _) hK)
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm_inv_le_of_re {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ |w.re| ∨ δ ≤ |w.im|) : ‖w⁻¹‖ ≤ δ⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ hδ
  rcases h with h | h
  · exact h.trans (Complex.abs_re_le_norm w)
  · exact h.trans (Complex.abs_im_le_norm w)

theorem cauchy4 {a b c d : ℝ} {O : Set ℂ} (hO : CRect a b c d ⊆ O) {ϱ : Fin (m+1) → ℝ}
    {f : (Fin (m+1) → ℂ) → E} (hf : DifferentiableOn ℂ f (Dom O ϱ)) {z : Fin (m+1) → ℂ}
    (hz : z ∈ Dom (ORect a b c d) ϱ) :
    (2 * (Real.pi : ℂ) * Complex.I) • f z =
      (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((x : ℂ) + (c : ℂ) * Complex.I))) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((x : ℂ) + (d : ℂ) * Complex.I))) +
      Complex.I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((b : ℂ) + (y : ℂ) * Complex.I))) -
      Complex.I • (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((a : ℂ) + (y : ℂ) * Complex.I))) := by
  have hd : DifferentiableOn ℂ (fun t : ℂ => f (Function.update z 0 t)) (CRect a b c d) := by
    refine hf.comp (t := Dom O ϱ) ?_ (fun t ht => update_mem_Dom hz (hO ht))
    apply Differentiable.differentiableOn
    rw [differentiable_pi]
    intro i
    by_cases h : i = 0
    · subst h; simp
    · simp only [Function.update_of_ne h]; fun_prop
  have := cauchy_rect_formula (f := fun t : ℂ => f (Function.update z 0 t)) hd.continuousOn
    (hd.mono (ORect_subset_CRect a b c d)) hz.1
  simpa using this

/-- margin rectangle -/
def Rm (a b r δ : ℝ) : Set ℂ := ORect (a+δ) (b-δ) (-r+δ) (r-δ)

theorem split_rect {a b r δ M : ℝ} (hδ : 0 < δ) (hab : a + 4*δ < b) (hr : 4*δ < r)
    {ϱ : Fin (m+1) → ℝ}
    {f : (Fin (m+1) → ℂ) → E} (hf : DifferentiableOn ℂ f (Dom (ORect a b (-r) r) ϱ))
    (hM : ∀ z ∈ Dom (ORect a b (-r) r) ϱ, ‖f z‖ ≤ M) :
    ∃ u v : (Fin (m+1) → ℂ) → E,
      DifferentiableOn ℂ u (Dom {ζ | ζ.re < b - 2*δ ∧ |ζ.im| < r - 2*δ} ϱ) ∧
      DifferentiableOn ℂ v (Dom {ζ | a + 2*δ < ζ.re ∧ |ζ.im| < r - 2*δ} ϱ) ∧
      (∀ z ∈ Dom {ζ | a + 2*δ < ζ.re ∧ ζ.re < b - 2*δ ∧ |ζ.im| < r - 2*δ} ϱ, f z = u z + v z) ∧
      (∀ z ∈ Dom {ζ | ζ.re < b - 2*δ ∧ |ζ.im| < r - 2*δ} ϱ, ‖u z‖ ≤ ((b - a) + 2 * r) / δ * M) ∧
      (∀ z ∈ Dom {ζ | a + 2*δ < ζ.re ∧ |ζ.im| < r - 2*δ} ϱ, ‖v z‖ ≤ ((b - a) + 2 * r) / δ * M) := by
  set a₁ := a + δ with ha₁
  set b₁ := b - δ with hb₁
  set c₁ := -r + δ with hc₁
  set d₁ := r - δ with hd₁
  have hab1 : a₁ ≤ b₁ := by linarith
  have hcd1 : c₁ ≤ d₁ := by linarith
  have hsub : CRect a₁ b₁ c₁ d₁ ⊆ ORect a b (-r) r :=
    CRect_subset_ORect (by linarith) (by linarith) (by linarith) (by linarith)
  have hbot : ∀ t ∈ Icc a₁ b₁, (t : ℂ) + (c₁ : ℂ) * Complex.I ∈ ORect a b (-r) r := fun t ht =>
    hsub ⟨by simpa using ht.1, by simpa using ht.2, by simp, by simpa using hcd1⟩
  have htop : ∀ t ∈ Icc a₁ b₁, (t : ℂ) + (d₁ : ℂ) * Complex.I ∈ ORect a b (-r) r := fun t ht =>
    hsub ⟨by simpa using ht.1, by simpa using ht.2, by simpa using hcd1, by simp⟩
  have hrig : ∀ t ∈ Icc c₁ d₁, (b₁ : ℂ) + (t : ℂ) * Complex.I ∈ ORect a b (-r) r := fun t ht =>
    hsub ⟨by simpa using hab1, by simp, by simpa using ht.1, by simpa using ht.2⟩
  have hlef : ∀ t ∈ Icc c₁ d₁, (a₁ : ℂ) + (t : ℂ) * Complex.I ∈ ORect a b (-r) r := fun t ht =>
    hsub ⟨by simp, by simpa using hab1, by simpa using ht.1, by simpa using ht.2⟩
  let Sb : (Fin (m+1) → ℂ) → E := fun z => ∫ x : ℝ in a₁..b₁, ((x : ℂ) + (c₁ : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((x : ℂ) + (c₁ : ℂ) * Complex.I))
  let St : (Fin (m+1) → ℂ) → E := fun z => ∫ x : ℝ in a₁..b₁, ((x : ℂ) + (d₁ : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((x : ℂ) + (d₁ : ℂ) * Complex.I))
  let Sr : (Fin (m+1) → ℂ) → E := fun z => ∫ y : ℝ in c₁..d₁, ((b₁ : ℂ) + (y : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((b₁ : ℂ) + (y : ℂ) * Complex.I))
  let Sl : (Fin (m+1) → ℂ) → E := fun z => ∫ y : ℝ in c₁..d₁, ((a₁ : ℂ) + (y : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((a₁ : ℂ) + (y : ℂ) * Complex.I))
  let O1 : Set ℂ := {ζ | ζ.re < b - 2*δ ∧ |ζ.im| < r - 2*δ}
  let O2 : Set ℂ := {ζ | a + 2*δ < ζ.re ∧ |ζ.im| < r - 2*δ}
  have hO1 : IsOpen O1 := by apply IsOpen.and <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  have hO2 : IsOpen O2 := by apply IsOpen.and <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  -- distance facts
  have dbot : ∀ t : ℝ, ∀ ζ : ℂ, |ζ.im| < r - 2*δ → δ ≤ |((t:ℂ) + (c₁ : ℂ) * Complex.I - ζ).im| := by
    intro t ζ h
    rw [abs_lt] at h
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    rw [abs_of_nonpos (by linarith)]; linarith
  have dtop : ∀ t : ℝ, ∀ ζ : ℂ, |ζ.im| < r - 2*δ → δ ≤ |((t:ℂ) + (d₁ : ℂ) * Complex.I - ζ).im| := by
    intro t ζ h
    rw [abs_lt] at h
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    rw [abs_of_nonneg (by linarith)]; linarith
  have drig : ∀ t : ℝ, ∀ ζ : ℂ, ζ.re < b - 2*δ → δ ≤ |((b₁:ℂ) + (t : ℂ) * Complex.I - ζ).re| := by
    intro t ζ h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, sub_zero]
    rw [abs_of_nonneg (by linarith)]; linarith
  have dlef : ∀ t : ℝ, ∀ ζ : ℂ, a + 2*δ < ζ.re → δ ≤ |((a₁:ℂ) + (t : ℂ) * Complex.I - ζ).re| := by
    intro t ζ h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, sub_zero]
    rw [abs_of_nonpos (by linarith)]; linarith
  -- holomorphy of one side
  have hside : ∀ {O' : Set ℂ} (hO' : IsOpen O') {α β : ℝ} (hαβ : α ≤ β) {γ : ℝ → ℂ} (hγ : Continuous γ)
      (hγO : ∀ t ∈ Icc α β, γ t ∈ ORect a b (-r) r)
      (hdist : ∀ t, ∀ ζ ∈ O', δ ≤ |(γ t - ζ).re| ∨ δ ≤ |(γ t - ζ).im|),
      DifferentiableOn ℂ (fun z : Fin (m+1) → ℂ => ∫ t in α..β, (γ t - z 0)⁻¹ • f (Function.update z 0 (γ t))) (Dom O' ϱ) ∧
      ∀ z ∈ Dom O' ϱ, ‖∫ t in α..β, (γ t - z 0)⁻¹ • f (Function.update z 0 (γ t))‖ ≤ δ⁻¹ * M * (β - α) := by
    intro O' hO' α β hαβ γ hγ hγO hdist
    have hne : ∀ t, ∀ ζ ∈ O', γ t - ζ ≠ 0 := by
      intro t ζ hζ h0
      rcases hdist t ζ hζ with h | h <;> rw [h0] at h <;> simp at h <;> linarith
    constructor
    · apply side_hol hO' hf hαβ hγ hγO (k := fun t ζ => (γ t - ζ)⁻¹)
      · apply ContinuousOn.inv₀ (by fun_prop)
        rintro ⟨t, ζ⟩ ⟨_, hζ⟩; exact hne t ζ hζ
      · intro t ht
        exact DifferentiableOn.inv (by fun_prop) (fun ζ hζ => hne t ζ hζ)
    · intro z hz
      apply side_bound (k := fun t ζ => (γ t - ζ)⁻¹) hαβ (by positivity)
      · intro t ht; exact norm_inv_le_of_re hδ (hdist t _ hz.1)
      · intro t ht; exact hM _ (update_mem_Dom hz (hγO t ht))
  have B := hside hO1 hab1 (γ := fun t => (t:ℂ) + (c₁ : ℂ) * Complex.I) (by fun_prop) hbot (fun t ζ hζ => Or.inr (dbot t ζ hζ.2))
  have T := hside hO1 hab1 (γ := fun t => (t:ℂ) + (d₁ : ℂ) * Complex.I) (by fun_prop) htop (fun t ζ hζ => Or.inr (dtop t ζ hζ.2))
  have R := hside hO1 hcd1 (γ := fun t => (b₁:ℂ) + (t : ℂ) * Complex.I) (by fun_prop) hrig (fun t ζ hζ => Or.inl (drig t ζ hζ.1))
  have L := hside hO2 hcd1 (γ := fun t => (a₁:ℂ) + (t : ℂ) * Complex.I) (by fun_prop) hlef (fun t ζ hζ => Or.inl (dlef t ζ hζ.1))
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have hpin : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 2⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ (by norm_num)
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have := Real.pi_gt_three
    simp; linarith
  refine ⟨fun z => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (Sb z - St z + Complex.I • Sr z),
    fun z => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (- (Complex.I • Sl z)), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((B.1.sub T.1).add (R.1.const_smul _)).const_smul _
  · exact ((L.1.const_smul _).neg).const_smul _
  · intro z hz
    have hz1 : z ∈ Dom (ORect a₁ b₁ c₁ d₁) ϱ := by
      refine ⟨?_, hz.2⟩
      obtain ⟨h1, h2, h3⟩ := hz.1
      rw [abs_lt] at h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have := cauchy4 hsub hf hz1
    rw [← smul_add, eq_inv_smul_iff₀ hpi, this]
    simp only [Sb, St, Sr, Sl]; abel
  · intro z hz
    have hM0 : 0 ≤ M := by
      have hz' : Function.update z 0 ((a₁:ℂ) + (c₁ : ℂ) * Complex.I) ∈ Dom (ORect a b (-r) r) ϱ :=
        update_mem_Dom hz (hbot a₁ ⟨le_rfl, hab1⟩)
      exact (norm_nonneg _).trans (hM _ hz')
    rw [norm_smul]
    have h1 := B.2 z hz
    have h2 := T.2 z hz
    have h3 := R.2 z hz
    have h4 : ‖Sb z - St z + Complex.I • Sr z‖ ≤ δ⁻¹ * M * (b₁ - a₁) + δ⁻¹ * M * (b₁ - a₁) + δ⁻¹ * M * (d₁ - c₁) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) ?_)
      rw [norm_smul, Complex.norm_I, one_mul]; exact h3
    calc _ ≤ 2⁻¹ * (δ⁻¹ * M * (b₁ - a₁) + δ⁻¹ * M * (b₁ - a₁) + δ⁻¹ * M * (d₁ - c₁)) :=
          mul_le_mul hpin h4 (norm_nonneg _) (by norm_num)
      _ = δ⁻¹ * M * ((b₁ - a₁) + (d₁ - c₁)/2) := by ring
      _ ≤ δ⁻¹ * M * ((b - a) + 2 * r) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = _ := by ring
  · intro z hz
    have hM0 : 0 ≤ M := by
      have hz' : Function.update z 0 ((a₁:ℂ) + (c₁ : ℂ) * Complex.I) ∈ Dom (ORect a b (-r) r) ϱ :=
        update_mem_Dom hz (hbot a₁ ⟨le_rfl, hab1⟩)
      exact (norm_nonneg _).trans (hM _ hz')
    rw [norm_smul, norm_neg, norm_smul, Complex.norm_I, one_mul]
    have h3 := L.2 z hz
    calc _ ≤ 2⁻¹ * (δ⁻¹ * M * (d₁ - c₁)) :=
          mul_le_mul hpin h3 (norm_nonneg _) (by norm_num)
      _ = δ⁻¹ * M * ((d₁ - c₁)/2) := by ring
      _ ≤ δ⁻¹ * M * ((b - a) + 2 * r) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = _ := by ring

/-- entire approximation of `1/w` on a half plane -/
theorem kern_approx {ω : ℂ} (hω : ‖ω‖ = 1) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ κ : ℂ → ℂ, Differentiable ℂ κ ∧ ∀ w : ℂ, δ ≤ (ω * w).re → ‖κ w - w⁻¹‖ ≤ ε := by
  obtain ⟨T, hT, hTn⟩ : ∃ T : ℝ, Real.exp (-T * δ) * δ⁻¹ ≤ ε ∧ 0 ≤ T := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-T * δ) * δ⁻¹) atTop (𝓝 (0 * δ⁻¹)) := by
      apply Tendsto.mul_const
      apply Real.tendsto_exp_atBot.comp
      have : (fun T : ℝ => -T * δ) = fun T => -(T * δ) := by ext; ring
      rw [this]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ)
    rw [zero_mul] at h1
    exact ((h1.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  let g : ℂ → ℂ := fun w => - Complex.exp (-(T:ℂ) * (ω * w))
  have hg : Differentiable ℂ g := by fun_prop
  refine ⟨dslope g 0, ?_, ?_⟩
  · rw [← differentiableOn_univ] at hg ⊢
    exact (Complex.differentiableOn_dslope univ_mem).2 hg
  · intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have hwn : δ ≤ ‖w‖ := by
      calc δ ≤ (ω * w).re := hw
        _ ≤ ‖ω * w‖ := Complex.re_le_norm _
        _ = ‖w‖ := by rw [norm_mul, hω, one_mul]
    have e : dslope g 0 w - w⁻¹ = - (Complex.exp (-(T:ℂ) * (ω * w)) * w⁻¹) := by
      rw [dslope_of_ne _ hw0, slope_def_field]
      simp only [g, mul_zero, Complex.exp_zero, sub_zero]
      field_simp; ring
    have hT0 : ‖Complex.exp (-(T:ℂ) * (ω * w))‖ = Real.exp (-T * (ω * w).re) := by
      rw [Complex.norm_exp]; congr 1; simp
    rw [e, norm_neg, norm_mul, hT0, norm_inv]
    refine le_trans ?_ hT
    apply mul_le_mul _ (inv_anti₀ hδ hwn) (by positivity) (by positivity)
    rw [Real.exp_le_exp]; nlinarith

end Dom
end Oka

end P2

section P3

open scoped Topology Complex
open Set Filter Metric MeasureTheory OMA.P_mo_374847

namespace Oka

section Runge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {m : ℕ}

theorem two_pi_inv_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 2⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (by norm_num)
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have := Real.pi_gt_three
  simp; linarith

theorem runge_zeta {a b r δ : ℝ} (hδ : 0 < δ) (hab : a + 4*δ < b) (hr : 4*δ < r)
    {ϱ ϱ' : Fin (m+1) → ℝ} (hϱ : ∀ j, j ≠ 0 → ϱ' j < ϱ j)
    {f : (Fin (m+1) → ℂ) → E} (hf : DifferentiableOn ℂ f (Dom (ORect a b (-r) r) ϱ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin (m+1) → ℂ) → E, DifferentiableOn ℂ g (Dom univ ϱ) ∧
      ∀ z ∈ Dom {ζ | a + 2*δ < ζ.re ∧ ζ.re < b - 2*δ ∧ |ζ.im| < r - 2*δ} ϱ', ‖f z - g z‖ ≤ ε := by
  set a₁ := a + δ with ha₁
  set b₁ := b - δ with hb₁
  set c₁ := -r + δ with hc₁
  set d₁ := r - δ with hd₁
  have hab1 : a₁ ≤ b₁ := by linarith
  have hcd1 : c₁ ≤ d₁ := by linarith
  have hsub : CRect a₁ b₁ c₁ d₁ ⊆ ORect a b (-r) r :=
    CRect_subset_ORect (by linarith) (by linarith) (by linarith) (by linarith)
  have hbot : ∀ t ∈ Icc a₁ b₁, (t : ℂ) + (c₁ : ℂ) * Complex.I ∈ CRect a₁ b₁ c₁ d₁ := fun t ht =>
    ⟨by simpa using ht.1, by simpa using ht.2, by simp, by simpa using hcd1⟩
  have htop : ∀ t ∈ Icc a₁ b₁, (t : ℂ) + (d₁ : ℂ) * Complex.I ∈ CRect a₁ b₁ c₁ d₁ := fun t ht =>
    ⟨by simpa using ht.1, by simpa using ht.2, by simpa using hcd1, by simp⟩
  have hrig : ∀ t ∈ Icc c₁ d₁, (b₁ : ℂ) + (t : ℂ) * Complex.I ∈ CRect a₁ b₁ c₁ d₁ := fun t ht =>
    ⟨by simpa using hab1, by simp, by simpa using ht.1, by simpa using ht.2⟩
  have hlef : ∀ t ∈ Icc c₁ d₁, (a₁ : ℂ) + (t : ℂ) * Complex.I ∈ CRect a₁ b₁ c₁ d₁ := fun t ht =>
    ⟨by simp, by simpa using hab1, by simpa using ht.1, by simpa using ht.2⟩
  obtain ⟨M, hM⟩ := (isCompact_CDom (isCompact_CRect a₁ b₁ c₁ d₁) ϱ').exists_bound_of_continuousOn
    (hf.continuousOn.mono (CDom_subset_Dom hsub hϱ))
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  set ε' := ε / (M' * ((b₁ - a₁) + (d₁ - c₁)) + 1) with hε'
  have hden : 0 < M' * ((b₁ - a₁) + (d₁ - c₁)) + 1 := by
    have : 0 ≤ (b₁ - a₁) + (d₁ - c₁) := by linarith
    positivity
  have hε'0 : 0 < ε' := by positivity
  let O1 : Set ℂ := {ζ | a + 2*δ < ζ.re ∧ ζ.re < b - 2*δ ∧ |ζ.im| < r - 2*δ}
  have hside : ∀ {α β : ℝ} (hαβ : α ≤ β) {γ : ℝ → ℂ} (hγ : Continuous γ)
      (hγO : ∀ t ∈ Icc α β, γ t ∈ CRect a₁ b₁ c₁ d₁) {ω : ℂ} (hω : ‖ω‖ = 1)
      (hdist : ∀ t, ∀ ζ ∈ O1, δ ≤ (ω * (ζ - γ t)).re),
      ∃ S : (Fin (m+1) → ℂ) → E, DifferentiableOn ℂ S (Dom univ ϱ) ∧
      ∀ z ∈ Dom O1 ϱ', ‖(∫ t in α..β, (γ t - z 0)⁻¹ • f (Function.update z 0 (γ t))) - S z‖ ≤ ε' * M' * (β - α) := by
    intro α β hαβ γ hγ hγO ω hω hdist
    obtain ⟨κ, hκ, hκe⟩ := kern_approx hω hδ hε'0
    have hκc := hκ.continuous
    refine ⟨fun z => ∫ t in α..β, (-κ (z 0 - γ t)) • f (Function.update z 0 (γ t)), ?_, ?_⟩
    · apply side_hol isOpen_univ hf hαβ hγ (fun t ht => hsub (hγO t ht)) (k := fun t ζ => -κ (ζ - γ t))
      · apply Continuous.continuousOn
        exact (by fun_prop : Continuous fun p : ℝ × ℂ => -κ (p.2 - γ p.1))
      · intro t ht; exact (by fun_prop : Differentiable ℂ (fun ζ => -κ (ζ - γ t))).differentiableOn
    · intro z hz
      have hz' : z ∈ Dom O1 ϱ := ⟨hz.1, fun j hj => (hz.2 j hj).trans (hϱ j hj)⟩
      have hfc : ContinuousOn (fun t => f (Function.update z 0 (γ t))) (uIcc α β) := by
        rw [uIcc_of_le hαβ]
        refine hf.continuousOn.comp ?_ (fun t ht => update_mem_Dom hz' (hsub (hγO t ht)))
        exact (continuous_const.update 0 hγ).continuousOn
      have hne : ∀ t, γ t - z 0 ≠ 0 := by
        intro t h0
        have := hdist t (z 0) hz.1
        have h1 : z 0 - γ t = 0 := by rw [← neg_sub, h0, neg_zero]
        rw [h1] at this; simp at this; linarith
      rw [← intervalIntegral.integral_sub]
      · have : (fun t => (γ t - z 0)⁻¹ • f (Function.update z 0 (γ t)) - (-κ (z 0 - γ t)) • f (Function.update z 0 (γ t)))
            = fun t => (fun t ζ => (κ (ζ - γ t) - (ζ - γ t)⁻¹)) t (z 0) • f (Function.update z 0 (γ t)) := by
          ext t
          simp only
          rw [← sub_smul]; congr 1
          have : (γ t - z 0)⁻¹ = - (z 0 - γ t)⁻¹ := by rw [← neg_sub, inv_neg]
          rw [this]; ring
        rw [this]
        apply side_bound (f := f) (γ := γ) (z := z) (k := fun t ζ => κ (ζ - γ t) - (ζ - γ t)⁻¹) hαβ hε'0.le
        · intro t ht; exact hκe _ (hdist t _ hz.1)
        · intro t ht
          refine (hM _ ⟨by simpa using hγO t ht, fun j hj => ?_⟩).trans (le_max_left _ _)
          rw [Function.update_of_ne hj]; exact (hz.2 j hj).le
      · apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.smul (f := fun t => (γ t - z 0)⁻¹) ?_ hfc
        exact ContinuousOn.inv₀ (by fun_prop) (fun t _ => hne t)
      · apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.smul (f := fun t => -κ (z 0 - γ t)) ?_ hfc
        fun_prop
  obtain ⟨B, hB, hBe⟩ := hside hab1 (γ := fun t => (t:ℂ) + (c₁ : ℂ) * Complex.I) (by fun_prop) hbot
    (ω := -Complex.I) (by simp) (fun t ζ hζ => by
      have := (abs_lt.1 hζ.2.2).1
      simp; linarith)
  obtain ⟨T, hT, hTe⟩ := hside hab1 (γ := fun t => (t:ℂ) + (d₁ : ℂ) * Complex.I) (by fun_prop) htop
    (ω := Complex.I) (by simp) (fun t ζ hζ => by
      have := (abs_lt.1 hζ.2.2).2
      simp; linarith)
  obtain ⟨R, hR, hRe⟩ := hside hcd1 (γ := fun t => (b₁:ℂ) + (t : ℂ) * Complex.I) (by fun_prop) hrig
    (ω := -1) (by simp) (fun t ζ hζ => by
      have := hζ.2.1
      simp; linarith)
  obtain ⟨L, hL, hLe⟩ := hside hcd1 (γ := fun t => (a₁:ℂ) + (t : ℂ) * Complex.I) (by fun_prop) hlef
    (ω := 1) (by simp) (fun t ζ hζ => by
      have := hζ.1
      simp; linarith)
  refine ⟨fun z => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (B z - T z + Complex.I • R z - Complex.I • L z), ?_, ?_⟩
  · exact (((hB.sub hT).add (hR.const_smul _)).sub (hL.const_smul _)).const_smul _
  · intro z hz
    have hz1 : z ∈ Dom (ORect a₁ b₁ c₁ d₁) ϱ := by
      refine ⟨?_, fun j hj => (hz.2 j hj).trans (hϱ j hj)⟩
      obtain ⟨h1, h2, h3⟩ := hz.1
      rw [abs_lt] at h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have key := cauchy4 hsub hf hz1
    have e : f z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ((2 * (Real.pi : ℂ) * Complex.I) • f z) := by
      rw [inv_smul_smul₀ Complex.two_pi_I_ne_zero]
    rw [e, key, ← smul_sub, norm_smul]
    have h1 := hBe z hz
    have h2 := hTe z hz
    have h3 := hRe z hz
    have h4 := hLe z hz
    set I1 := ∫ x : ℝ in a₁..b₁, ((x : ℂ) + (c₁ : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((x : ℂ) + (c₁ : ℂ) * Complex.I))
    set I2 := ∫ x : ℝ in a₁..b₁, ((x : ℂ) + (d₁ : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((x : ℂ) + (d₁ : ℂ) * Complex.I))
    set I3 := ∫ y : ℝ in c₁..d₁, ((b₁ : ℂ) + (y : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((b₁ : ℂ) + (y : ℂ) * Complex.I))
    set I4 := ∫ y : ℝ in c₁..d₁, ((a₁ : ℂ) + (y : ℂ) * Complex.I - z 0)⁻¹ • f (Function.update z 0 ((a₁ : ℂ) + (y : ℂ) * Complex.I))
    have e2 : I1 - I2 + Complex.I • I3 - Complex.I • I4 - (B z - T z + Complex.I • R z - Complex.I • L z)
        = (I1 - B z) - (I2 - T z) + Complex.I • (I3 - R z) - Complex.I • (I4 - L z) := by
      simp only [smul_sub]; abel
    rw [e2]
    have h5 : ‖(I1 - B z) - (I2 - T z) + Complex.I • (I3 - R z) - Complex.I • (I4 - L z)‖ ≤
        ε' * M' * (b₁ - a₁) + ε' * M' * (b₁ - a₁) + ε' * M' * (d₁ - c₁) + ε' * M' * (d₁ - c₁) := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add h1 h2)) ?_)) ?_)
      · rw [norm_smul, Complex.norm_I, one_mul]; exact h3
      · rw [norm_smul, Complex.norm_I, one_mul]; exact h4
    calc _ ≤ 2⁻¹ * (ε' * M' * (b₁ - a₁) + ε' * M' * (b₁ - a₁) + ε' * M' * (d₁ - c₁) + ε' * M' * (d₁ - c₁)) :=
          mul_le_mul two_pi_inv_norm h5 (norm_nonneg _) (by norm_num)
      _ = ε' * (M' * ((b₁ - a₁) + (d₁ - c₁))) := by ring
      _ ≤ ε' * (M' * ((b₁ - a₁) + (d₁ - c₁)) + 1) := by
          apply mul_le_mul_of_nonneg_left _ hε'0.le; linarith
      _ = ε := by rw [hε']; field_simp

/-- one-variable polydisc -/
def PD {ι : Type*} (s : Finset ι) (R : ℝ) : Set (ι → ℂ) := {z | ∀ i ∈ s, ‖z i‖ < R}

theorem isOpen_PD {ι : Type*} [Fintype ι] (s : Finset ι) (R : ℝ) : IsOpen (PD s R) := by
  have : PD s R = ⋂ i ∈ s, {z : ι → ℂ | ‖z i‖ < R} := by ext z; simp [PD]
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_lt (by fun_prop) continuous_const

theorem circ_step {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι} {j : ι} {R R' : ℝ} (hR' : 0 < R')
    (hRR : R' < R) {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (PD (insert j s) R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (ι → ℂ) → E, DifferentiableOn ℂ g (PD s R) ∧ ∀ z, (∀ i, ‖z i‖ ≤ R') → ‖f z - g z‖ ≤ ε := by
  set R₁ := (R + R') / 2 with hR₁
  have h1 : R' < R₁ := by linarith
  have h2 : R₁ < R := by linarith
  have hR₁0 : 0 < R₁ := by linarith
  set δ := R₁ - R' with hδd
  have hδ : 0 < δ := by linarith
  have hK : IsCompact {z : ι → ℂ | ∀ i, ‖z i‖ ≤ R₁} := by
    have : {z : ι → ℂ | ∀ i, ‖z i‖ ≤ R₁} = Set.pi univ (fun _ : ι => closedBall (0:ℂ) R₁) := by
      ext z; simp [Set.mem_pi]
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf.continuousOn.mono (fun z hz i _ => (hz i).trans_lt h2))
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  set ε' := ε / (R₁ * M' + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨κ, hκ, hκe⟩ := kern_approx (ω := 1) (by simp) hδ hε'0
  have hκc := hκ.continuous
  let ω : ℝ → ℂ := fun θ => - Complex.exp (-(θ:ℂ) * Complex.I)
  have hωc : Continuous ω := by fun_prop
  have hωn : ∀ θ, ‖ω θ‖ = 1 := by
    intro θ; simp only [ω, norm_neg]
    have := Complex.norm_exp_ofReal_mul_I (-θ); simpa using this
  let c : ℝ → ℂ := fun θ => circleMap 0 R₁ θ
  have hcc : Continuous c := continuous_circleMap 0 R₁
  have hcn : ∀ θ, ‖c θ‖ = R₁ := by intro θ; simp [c, abs_of_pos hR₁0]
  let k : ℝ → ℂ → ℂ := fun θ ζ => - (ω θ * κ (ω θ * (ζ - c θ)))
  have hkc : Continuous (Function.uncurry k) := by
    simp only [k, Function.uncurry]; fun_prop
  have hωmul : ∀ θ, ω θ * c θ = - (R₁ : ℂ) := by
    intro θ
    simp only [ω, c, circleMap, zero_add]
    have : Complex.exp (-(θ:ℂ) * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (-(R₁:ℂ)) * this
  have hke : ∀ θ, ∀ ζ : ℂ, ‖ζ‖ ≤ R' → ‖(c θ - ζ)⁻¹ - k θ ζ‖ ≤ ε' := by
    intro θ ζ hζ
    have h3 : δ ≤ (1 * (ω θ * (ζ - c θ))).re := by
      rw [one_mul, mul_sub, hωmul]
      have : -R' ≤ (ω θ * ζ).re := by
        have h := Complex.abs_re_le_norm (ω θ * ζ)
        rw [norm_mul, hωn, one_mul] at h
        have := (abs_le.1 h).1; linarith
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]; linarith
    have h4 := hκe _ h3
    have hω0 : ω θ ≠ 0 := by intro h; have := hωn θ; rw [h] at this; simp at this
    have e : (c θ - ζ)⁻¹ - k θ ζ = ω θ * (κ (ω θ * (ζ - c θ)) - (ω θ * (ζ - c θ))⁻¹) := by
      have : (c θ - ζ)⁻¹ = - (ζ - c θ)⁻¹ := by rw [← neg_sub, inv_neg]
      rw [this, mul_inv]; simp only [k]; field_simp; ring
    rw [e, norm_mul, hωn, one_mul]; exact h4
  refine ⟨fun z => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∫ θ in (0:ℝ)..(2*Real.pi),
    deriv (circleMap 0 R₁) θ • k θ (z j) • f (Function.update z j (c θ)), ?_, ?_⟩
  · refine DifferentiableOn.const_smul ?_ _
    have hmem : ∀ z ∈ PD s R, ∀ θ, Function.update z j (c θ) ∈ PD (insert j s) R := by
      intro z hz θ i hi
      by_cases h : i = j
      · subst h; rw [Function.update_self, hcn]; exact h2
      · rw [Function.update_of_ne h]; exact hz i (Finset.mem_of_mem_insert_of_ne hi h)
    apply differentiableOn_intervalIntegral (isOpen_PD s R) Real.two_pi_pos.le
    · apply ContinuousOn.smul
      · apply Continuous.continuousOn
        simp only [deriv_circleMap]; fun_prop
      apply ContinuousOn.smul
      · apply Continuous.continuousOn
        exact hkc.comp (by fun_prop : Continuous fun p : (ι → ℂ) × ℝ => (p.2, p.1 j))
      · refine hf.continuousOn.comp (f := fun p : (ι → ℂ) × ℝ =>
          Function.update p.1 j (c p.2)) ?_ (fun p hp => hmem p.1 hp.1 p.2)
        exact (continuous_fst.update j (hcc.comp continuous_snd)).continuousOn
    · intro θ _
      apply DifferentiableOn.const_smul
      apply DifferentiableOn.smul
      · apply Differentiable.differentiableOn; simp only [k]; fun_prop
      · exact hf.comp (differentiable_update j (c θ)).differentiableOn (fun z hz => hmem z hz θ)
  · intro z hz
    let h : ℂ → E := fun t => f (Function.update z j t)
    have hmem : ∀ t : ℂ, ‖t‖ ≤ R₁ → ∀ i, ‖Function.update z j t i‖ ≤ R₁ := by
      intro t ht i
      by_cases h : i = j
      · subst h; rw [Function.update_self]; exact ht
      · rw [Function.update_of_ne h]; exact (hz i).trans h1.le
    have hhd : DifferentiableOn ℂ h (closedBall 0 R₁) := by
      refine hf.comp (t := PD (insert j s) R) ?_ (fun t ht i _ => (hmem t (by simpa using ht) i).trans_lt h2)
      apply Differentiable.differentiableOn
      rw [differentiable_pi]
      intro i
      by_cases h : i = j
      · subst h; simp
      · simp only [Function.update_of_ne h]; fun_prop
    have hzj : z j ∈ ball (0:ℂ) R₁ := by simpa using (hz j).trans_lt h1
    have hC := (hhd.diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hzj
    have e0 : f z = h (z j) := by simp [h]
    rw [e0, ← hC, circleIntegral, ← smul_sub, norm_smul]
    have hhc : Continuous fun θ => h (c θ) := by
      have : ContinuousOn (fun θ => h (c θ)) univ :=
        hhd.continuousOn.comp hcc.continuousOn (fun θ _ => by simp [hcn])
      rwa [continuousOn_univ] at this
    have hne : ∀ θ, c θ - z j ≠ 0 := by
      intro θ h0
      have h5 : c θ = z j := sub_eq_zero.1 h0
      have := hcn θ; rw [h5] at this
      have h6 := hz j; linarith
    have hdc : Continuous (deriv (circleMap 0 R₁)) := by
      have : deriv (circleMap 0 R₁) = fun θ => circleMap 0 R₁ θ * Complex.I := by ext θ; simp
      rw [this]; fun_prop
    rw [← intervalIntegral.integral_sub]
    · have hb : ‖∫ θ in (0:ℝ)..(2*Real.pi), (deriv (circleMap 0 R₁) θ • (circleMap 0 R₁ θ - z j)⁻¹ • h (circleMap 0 R₁ θ)
          - deriv (circleMap 0 R₁) θ • k θ (z j) • f (Function.update z j (c θ)))‖ ≤ R₁ * (ε' * M') * |2*Real.pi - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro θ _
        have e3 : deriv (circleMap 0 R₁) θ • (circleMap 0 R₁ θ - z j)⁻¹ • h (circleMap 0 R₁ θ)
          - deriv (circleMap 0 R₁) θ • k θ (z j) • f (Function.update z j (c θ)) =
          deriv (circleMap 0 R₁) θ • ((c θ - z j)⁻¹ - k θ (z j)) • h (c θ) := by
          simp only [h, c]; rw [← smul_sub, ← sub_smul]
        rw [e3, norm_smul, norm_smul]
        have e4 : ‖deriv (circleMap 0 R₁) θ‖ = R₁ := by simp [abs_of_pos hR₁0]
        rw [e4]
        apply mul_le_mul_of_nonneg_left _ hR₁0.le
        apply mul_le_mul (hke θ _ (hz j)) _ (norm_nonneg _) hε'0.le
        exact (hM _ (hmem _ (hcn θ).le)).trans (le_max_left _ _)
      refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
      have e5 : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2*Real.pi)⁻¹ := by
        rw [norm_inv]; congr 1; simp [abs_of_pos Real.pi_pos]
      rw [e5, sub_zero, abs_of_pos Real.two_pi_pos]
      have hpi := Real.pi_pos
      calc _ = ε' * (R₁ * M') := by field_simp
        _ ≤ ε' * (R₁ * M' + 1) := by apply mul_le_mul_of_nonneg_left _ hε'0.le; linarith
        _ = ε := by rw [hε']; field_simp
    · apply Continuous.intervalIntegrable
      refine hdc.smul ?_
      refine Continuous.smul (f := fun θ => (circleMap 0 R₁ θ - z j)⁻¹) ?_ hhc
      exact Continuous.inv₀ (by fun_prop) hne
    · apply Continuous.intervalIntegrable
      refine hdc.smul ?_
      refine Continuous.smul (f := fun θ => k θ (z j)) ?_ hhc
      exact hkc.comp (by fun_prop : Continuous fun θ : ℝ => (θ, z j))

theorem runge_polydisc {ι : Type*} [Fintype ι] [DecidableEq ι] {R R' : ℝ} (hR' : 0 < R')
    (hRR : R' < R) {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (PD Finset.univ R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (ι → ℂ) → E, Differentiable ℂ g ∧ ∀ z, (∀ i, ‖z i‖ ≤ R') → ‖f z - g z‖ ≤ ε := by
  suffices H : ∀ s : Finset ι, ∀ f : (ι → ℂ) → E, DifferentiableOn ℂ f (PD s R) → ∀ ε > 0,
      ∃ g : (ι → ℂ) → E, Differentiable ℂ g ∧ ∀ z, (∀ i, ‖z i‖ ≤ R') → ‖f z - g z‖ ≤ ε from
    H Finset.univ f hf ε hε
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf ε hε
    refine ⟨f, ?_, fun z _ => by simp [hε.le]⟩
    rw [← differentiableOn_univ]
    exact hf.mono (fun z _ i hi => by simp at hi)
  | insert j s _ ih =>
    intro f hf ε hε
    obtain ⟨g, hg, hge⟩ := circ_step hR' hRR hf (half_pos hε)
    obtain ⟨g', hg', hge'⟩ := ih g hg _ (half_pos hε)
    refine ⟨g', hg', fun z hz => ?_⟩
    calc ‖f z - g' z‖ = ‖(f z - g z) + (g z - g' z)‖ := by congr 1; abel
      _ ≤ ε/2 + ε/2 := (norm_add_le _ _).trans (add_le_add (hge z hz) (hge' z hz))
      _ = ε := by ring

end Runge
end Oka

end P3

section P4

open scoped Topology Complex
open Set Filter Metric MeasureTheory OMA.P_mo_374847

namespace Oka

/-- the quadratic form -/
def qf {k : ℕ} (z : Fin k → ℂ) : ℂ := ∑ i, z i ^ 2

theorem differentiable_qf {k : ℕ} : Differentiable ℂ (qf : (Fin k → ℂ) → ℂ) := by
  unfold qf; fun_prop

theorem qf_update {k : ℕ} (z : Fin k → ℂ) (j : Fin k) (t : ℂ) :
    qf (Function.update z j t) = qf z - z j ^ 2 + t ^ 2 := by
  unfold qf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase (a := j) _ (fun i => z i ^2) (Finset.mem_univ j)]
  rw [Function.update_self, Finset.sum_congr rfl (g := fun i => z i ^ 2)]
  · ring
  · intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- `u² = pp z` on the quadric, `u = z 1` -/
def pp {k : ℕ} (z : Fin (k+2) → ℂ) : ℂ := 1 - qf z + z 1 ^ 2

theorem differentiable_pp {k : ℕ} : Differentiable ℂ (pp : (Fin (k+2) → ℂ) → ℂ) := by
  unfold pp
  exact (differentiable_qf.const_sub 1).add (by fun_prop)

theorem pp_update {k : ℕ} (z : Fin (k+2) → ℂ) (t : ℂ) : pp (Function.update z 1 t) = pp z := by
  unfold pp; rw [qf_update, Function.update_self]; ring

theorem qf_update_one {k : ℕ} (z : Fin (k+2) → ℂ) (t : ℂ) :
    qf (Function.update z 1 t) - 1 = t^2 - pp z := by
  unfold pp; rw [qf_update]; ring

theorem qf_sub_one {k : ℕ} (z : Fin (k+2) → ℂ) : qf z - 1 = z 1 ^2 - pp z := by
  unfold pp; ring

/-- points with `pp ≠ 0` are dense -/
theorem pp_dense {k : ℕ} {z : Fin (k+2) → ℂ} (h0 : pp z = 0) :
    ∃ w : ℂ → (Fin (k+2) → ℂ), Tendsto w (𝓝[≠] 0) (𝓝 z) ∧ ∀ᶠ h in 𝓝[≠] (0:ℂ), pp (w h) ≠ 0 := by
  refine ⟨fun h => Function.update z 0 (z 0 + h), ?_, ?_⟩
  · have : Continuous fun h : ℂ => Function.update z 0 (z 0 + h) :=
      continuous_const.update 0 (by fun_prop)
    have h2 := this.tendsto 0
    simp only [add_zero, Function.update_eq_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : ∀ h : ℂ, pp (Function.update z 0 (z 0 + h)) = -h * (2 * z 0 + h) := by
      intro h
      have e1 : (1 : Fin (k+2)) ≠ 0 := by simp
      unfold pp at h0 ⊢
      rw [qf_update, Function.update_of_ne e1]
      linear_combination h0
    have h3 : ∀ᶠ h in 𝓝[≠] (0:ℂ), 2 * z 0 + h ≠ 0 := by
      by_cases hz : z 0 = 0
      · filter_upwards [self_mem_nhdsWithin] with h hh
        simpa [hz] using hh
      · have : Tendsto (fun h : ℂ => 2 * z 0 + h) (𝓝[≠] 0) (𝓝 (2 * z 0 + 0)) :=
          ((by fun_prop : Continuous fun h : ℂ => 2 * z 0 + h).tendsto 0).mono_left nhdsWithin_le_nhds
        apply this.eventually_ne
        simpa using hz
    filter_upwards [h3, self_mem_nhdsWithin] with h hh hh0
    rw [h1]
    exact mul_ne_zero (neg_ne_zero.2 hh0) hh

theorem eq_of_pp_dense {k : ℕ} {F : Type*} [TopologicalSpace F] [T2Space F] {f g : (Fin (k+2) → ℂ) → F}
    {z : Fin (k+2) → ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : ∀ᶠ w in 𝓝 z, pp w ≠ 0 → f w = g w) : f z = g z := by
  by_cases h0 : pp z = 0
  · obtain ⟨w, hw, hw0⟩ := pp_dense h0
    refine tendsto_nhds_unique (hf.tendsto.comp hw) ((hg.tendsto.comp hw).congr' ?_)
    filter_upwards [hw.eventually h, hw0] with t ht ht0
    exact (ht ht0).symm
  · exact h.self_of_nhds h0

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {k : ℕ}

theorem circ_hol {Ω : Set (Fin (k+2) → ℂ)} (hΩ : IsOpen Ω) {ℓ : ℝ}
    {K : ℂ → (Fin (k+2) → ℂ) → ℂ} {f : (Fin (k+2) → ℂ) → E} {Ω' : Set (Fin (k+2) → ℂ)}
    (hK : ContinuousOn (Function.uncurry K) (sphere 0 |ℓ| ×ˢ Ω))
    (hKd : ∀ t ∈ sphere (0:ℂ) |ℓ|, DifferentiableOn ℂ (K t) Ω)
    (hf : DifferentiableOn ℂ f Ω') (hmem : ∀ z ∈ Ω, ∀ t ∈ sphere (0:ℂ) |ℓ|, Function.update z 1 t ∈ Ω') :
    DifferentiableOn ℂ (fun z => ∮ t in C(0, ℓ), K t z • f (Function.update z 1 t)) Ω := by
  simp only [circleIntegral]
  have hc : ∀ θ, circleMap 0 ℓ θ ∈ sphere (0:ℂ) |ℓ| := circleMap_mem_sphere' 0 ℓ
  apply differentiableOn_intervalIntegral hΩ Real.two_pi_pos.le
  · apply ContinuousOn.smul
    · apply Continuous.continuousOn
      simp only [deriv_circleMap]; fun_prop
    apply ContinuousOn.smul
    · exact hK.comp (f := fun p : (Fin (k+2) → ℂ) × ℝ => (circleMap 0 ℓ p.2, p.1))
        (by fun_prop) (fun p hp => ⟨hc _, hp.1⟩)
    · refine hf.continuousOn.comp (f := fun p : (Fin (k+2) → ℂ) × ℝ =>
        Function.update p.1 1 (circleMap 0 ℓ p.2)) ?_ (fun p hp => hmem p.1 hp.1 _ (hc _))
      exact (continuous_fst.update 1 ((continuous_circleMap 0 ℓ).comp continuous_snd)).continuousOn
  · intro θ _
    apply DifferentiableOn.const_smul
    apply DifferentiableOn.smul
    · exact hKd _ (hc _)
    · exact hf.comp (differentiable_update 1 _).differentiableOn (fun z hz => hmem z hz _ (hc _))

/-- division by `q - 1` with bounds -/
theorem division {O : Set ℂ} (hO : IsOpen O) {ϱ : Fin (k+2) → ℝ} {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ < ϱ 1) {P : ℝ}
    (hP : ∀ z ∈ Dom O ϱ, ‖pp z‖ ≤ P) (hPℓ : P + 1 ≤ ℓ^2)
    {w : (Fin (k+2) → ℂ) → E} (hw : DifferentiableOn ℂ w (Dom O ϱ))
    (hw0 : ∀ z ∈ Dom O ϱ, qf z = 1 → w z = 0) {M : ℝ} (hM : ∀ z ∈ Dom O ϱ, ‖w z‖ ≤ M) :
    ∃ W : (Fin (k+2) → ℂ) → E, DifferentiableOn ℂ W (Dom O (Function.update ϱ 1 (ℓ - δ))) ∧
      ∀ z ∈ Dom O (Function.update ϱ 1 (ℓ - δ)), w z = (qf z - 1) • W z ∧ ‖W z‖ ≤ ℓ / δ * M := by
  have h10 : (1 : Fin (k+2)) ≠ 0 := by simp
  set Ω := Dom O (Function.update ϱ 1 (ℓ - δ)) with hΩdef
  have hΩo : IsOpen Ω := isOpen_Dom hO _
  have hsub : Ω ⊆ Dom O ϱ := Dom_mono subset_rfl (fun j hj => by
    by_cases h : j = 1
    · subst h; simp; linarith
    · simp [Function.update_of_ne h])
  have hz1 : ∀ z ∈ Ω, ‖z 1‖ < ℓ - δ := fun z hz => by simpa using hz.2 1 h10
  have hupd : ∀ z ∈ Dom O ϱ, ∀ t : ℂ, ‖t‖ < ϱ 1 → Function.update z 1 t ∈ Dom O ϱ := by
    intro z hz t ht
    refine ⟨by rw [Function.update_of_ne h10.symm]; exact hz.1, fun j hj => ?_⟩
    by_cases h : j = 1
    · subst h; simpa using ht
    · rw [Function.update_of_ne h]; exact hz.2 j hj
  have hkne : ∀ z ∈ Ω, ∀ t ∈ sphere (0:ℂ) |ℓ|, (t^2 - pp z) * (t - z 1) ≠ 0 ∧
      ‖((t^2 - pp z) * (t - z 1))⁻¹‖ ≤ δ⁻¹ := by
    intro z hz t ht
    rw [abs_of_pos hℓ0, mem_sphere_zero_iff_norm] at ht
    have h1 : 1 ≤ ‖t^2 - pp z‖ := by
      have := norm_sub_norm_le (t^2) (pp z)
      rw [norm_pow, ht] at this
      have := hP z (hsub hz); linarith
    have h2 : δ ≤ ‖t - z 1‖ := by
      have := norm_sub_norm_le t (z 1)
      rw [ht] at this
      have := hz1 z hz; linarith
    have h3 : δ ≤ ‖(t^2 - pp z) * (t - z 1)‖ := by
      rw [norm_mul]; nlinarith [norm_nonneg (t - z 1)]
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, norm_zero] at h3; linarith
    · rw [norm_inv]; exact inv_anti₀ hδ h3
  let W : (Fin (k+2) → ℂ) → E := fun z => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∮ t in C(0, ℓ), ((t^2 - pp z) * (t - z 1))⁻¹ • w (Function.update z 1 t)
  have hWd : DifferentiableOn ℂ W Ω := by
    refine DifferentiableOn.const_smul ?_ _
    apply circ_hol hΩo (K := fun t z => ((t^2 - pp z) * (t - z 1))⁻¹) (Ω' := Dom O ϱ) _ _ hw _
    · apply ContinuousOn.inv₀
      · have := (differentiable_pp (k := k)).continuous
        apply Continuous.continuousOn; fun_prop
      · rintro ⟨t, z⟩ ⟨ht, hz⟩; exact (hkne z hz t ht).1
    · intro t ht
      have := (differentiable_pp (k := k))
      exact DifferentiableOn.inv (by fun_prop) (fun z hz => (hkne z hz t ht).1)
    · intro z hz t ht
      apply hupd z (hsub hz)
      rw [abs_of_pos hℓ0, mem_sphere_zero_iff_norm] at ht; rw [ht]; exact hℓ
  refine ⟨W, hWd, fun z hz => ⟨?_, ?_⟩⟩
  · apply eq_of_pp_dense
    · exact hw.continuousOn.continuousAt ((isOpen_Dom hO _).mem_nhds (hsub hz))
    · apply ContinuousAt.smul
      · exact (differentiable_qf.continuous.sub continuous_const).continuousAt
      · exact hWd.continuousOn.continuousAt (hΩo.mem_nhds hz)
    filter_upwards [hΩo.mem_nhds hz] with z hz hpz
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s^2 = pp z := by
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (pp z) (n := 2) (by norm_num)
      exact ⟨s, hs⟩
    have hs0 : s ≠ 0 := by rintro rfl; apply hpz; rw [← hs]; simp
    have hsn : ‖s‖ < ℓ := by
      have h1 : ‖s‖^2 ≤ P := by rw [← norm_pow, hs]; exact hP z (hsub hz)
      nlinarith [norm_nonneg s]
    let h : ℂ → E := fun t => w (Function.update z 1 t)
    have hhd : DifferentiableOn ℂ h (ball 0 (ϱ 1)) := by
      refine hw.comp (t := Dom O ϱ) ?_ (fun t ht => hupd z (hsub hz) t (by simpa using ht))
      apply Differentiable.differentiableOn
      rw [differentiable_pi]
      intro i
      by_cases h : i = 1
      · subst h; simp
      · simp only [Function.update_of_ne h]; fun_prop
    have hroot : ∀ t : ℂ, ‖t‖ < ϱ 1 → t^2 = pp z → h t = 0 := by
      intro t ht ht2
      apply hw0 _ (hupd z (hsub hz) t ht)
      have := qf_update_one z t
      rw [ht2, sub_self] at this
      exact sub_eq_zero.1 this
    let h1 := dslope h s
    let h2 := dslope h1 (-s)
    have hsb : ball (0:ℂ) (ϱ 1) ∈ 𝓝 s := isOpen_ball.mem_nhds (by simpa using hsn.trans hℓ)
    have hsb' : ball (0:ℂ) (ϱ 1) ∈ 𝓝 (-s) := isOpen_ball.mem_nhds (by simpa using hsn.trans hℓ)
    have hh1 : DifferentiableOn ℂ h1 (ball 0 (ϱ 1)) := (Complex.differentiableOn_dslope hsb).2 hhd
    have hh2 : DifferentiableOn ℂ h2 (ball 0 (ϱ 1)) := (Complex.differentiableOn_dslope hsb').2 hh1
    have e1 : ∀ t, h t = (t - s) • h1 t := by
      intro t
      have := sub_smul_dslope h s t
      rw [hroot s (hsn.trans hℓ) hs, sub_zero] at this
      exact this.symm
    have e1' : h1 (-s) = 0 := by
      have := e1 (-s)
      rw [hroot (-s) (by rw [norm_neg]; exact hsn.trans hℓ) (by rw [neg_sq]; exact hs)] at this
      have h3 := this.symm
      rw [smul_eq_zero] at h3
      rcases h3 with h3 | h3
      · exfalso; apply hs0
        have : -2 * s = 0 := by linear_combination h3
        simpa using this
      · exact h3
    have e2 : ∀ t, h1 t = (t + s) • h2 t := by
      intro t
      have := sub_smul_dslope h1 (-s) t
      rw [e1', sub_zero, sub_neg_eq_add] at this
      exact this.symm
    have e3 : ∀ t, h t = (t^2 - pp z) • h2 t := by
      intro t; rw [e1, e2, smul_smul, ← hs]; congr 1; ring
    have hzb : z 1 ∈ ball (0:ℂ) ℓ := by
      have := hz1 z hz; simp; linarith
    have hC := ((hh2.mono (closedBall_subset_ball hℓ)).diffContOnCl_ball
      subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hzb
    have e4 : W z = h2 (z 1) := by
      rw [← hC]
      simp only [W]
      congr 1
      apply circleIntegral.integral_congr hℓ0.le
      intro t ht
      have ht' : t ∈ sphere (0:ℂ) |ℓ| := by rwa [abs_of_pos hℓ0]
      have h5 := (hkne z hz t ht').1
      have e5 : w (Function.update z 1 t) = (t^2 - pp z) • h2 t := e3 t
      simp only
      rw [e5, smul_smul]
      congr 1
      have h6 := left_ne_zero_of_mul h5
      have h7 := right_ne_zero_of_mul h5
      field_simp
    have e6 : w z = h (z 1) := by simp [h]
    rw [e4, e6, e3, qf_sub_one]
  · simp only [W]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (hsub hz))
    have := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := 0) hℓ0.le
      (f := fun t => ((t^2 - pp z) * (t - z 1))⁻¹ • w (Function.update z 1 t)) (C := δ⁻¹ * M) (by
        intro t ht
        have ht' : t ∈ sphere (0:ℂ) |ℓ| := by rwa [abs_of_pos hℓ0]
        rw [norm_smul]
        apply mul_le_mul (hkne z hz t ht').2 _ (norm_nonneg _) (by positivity)
        apply hM _ (hupd z (hsub hz) t _)
        rw [mem_sphere_zero_iff_norm] at ht; rw [ht]; exact hℓ)
    calc _ ≤ ℓ * (δ⁻¹ * M) := this
      _ = _ := by ring
end
end Oka

end P4

section P5

namespace Oka
open Set Filter Topology OMA.P_mo_374847

section Exp
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem exp_hasSum (x : A) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) := by
  have h := (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).hasSum
  rwa [show (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • x ^ n) = NormedSpace.exp x from
    (congrFun (NormedSpace.exp_eq_tsum ℂ) x).symm] at h

theorem real_exp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

theorem norm_pow_sub_pow_le' {x y : A} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (n : ℕ) :
    ‖x ^ (n+1) - y ^ (n+1)‖ ≤ (n+1) * M ^ n * ‖x - y‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x ^ (n+1+1) - y ^ (n+1+1) = x ^ (n+1) * (x - y) + (x ^ (n+1) - y ^ (n+1)) * y := by
      rw [pow_succ x (n+1), pow_succ y (n+1)]; noncomm_ring
    have h2 : ‖x ^ (n+1)‖ ≤ M ^ (n+1) :=
      (norm_pow_le' x (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
    rw [h1]
    calc _ ≤ ‖x ^ (n+1)‖ * ‖x - y‖ + ‖x ^ (n+1) - y ^ (n+1)‖ * ‖y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M ^ (n+1) * ‖x - y‖ + ((n+1) * M ^ n * ‖x - y‖) * M := by gcongr
      _ = _ := by push_cast; ring

theorem norm_exp_sub_exp_le {x y : A} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖NormedSpace.exp x - NormedSpace.exp y‖ ≤ Real.exp M * ‖x - y‖ := by
  have h1 := (exp_hasSum x).sub (exp_hasSum y)
  have h1' := (hasSum_nat_add_iff' 1).2 h1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, sub_self, sub_zero] at h1'
  have h2 := (real_exp_hasSum M).mul_right ‖x - y‖
  rw [← h1'.tsum_eq]
  refine tsum_of_norm_bounded h2 fun n => ?_
  rw [← smul_sub, norm_smul, norm_inv, Complex.norm_natCast, Nat.factorial_succ]
  have := norm_pow_sub_pow_le' hx hy n
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [inv_mul_le_iff₀ (by positivity)]
  refine this.trans (le_of_eq ?_)
  push_cast; field_simp

theorem norm_exp_sub_one_sub_le {x : A} (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by
  have h1' := (hasSum_nat_add_iff' 2).2 (exp_hasSum x)
  have h2' := (hasSum_nat_add_iff' 2).2 (real_exp_hasSum ‖x‖)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1' h2'
  have e1 : NormedSpace.exp x - 1 - x = ∑' n : ℕ, (((n+2).factorial : ℂ)⁻¹) • x ^ (n+2) := by
    rw [h1'.tsum_eq]; simp [sub_sub]
  rw [e1]
  refine (tsum_of_norm_bounded h2' fun n => ?_).trans ?_
  · rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    gcongr
    exact norm_pow_le' x (Nat.succ_pos _)
  · have := Real.abs_exp_sub_one_sub_id_le (x := ‖x‖) (by rwa [abs_of_nonneg (norm_nonneg _)])
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans this)
    simp [sub_sub]

theorem norm_exp_sub_one_le {x : A} (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - 1‖ ≤ 2 * ‖x‖ := by
  have h := norm_exp_sub_one_sub_le hx
  calc ‖NormedSpace.exp x - 1‖ = ‖(NormedSpace.exp x - 1 - x) + x‖ := by congr 1; abel
    _ ≤ ‖x‖ ^ 2 + ‖x‖ := (norm_add_le _ _).trans (by gcongr)
    _ ≤ _ := by nlinarith [norm_nonneg x]

theorem eq_zero_of_exp_eq_one {x : A} (hx : ‖x‖ < 1) (h : NormedSpace.exp x = 1) : x = 0 := by
  have h1 := norm_exp_sub_one_sub_le hx.le
  rw [h, sub_self, zero_sub, norm_neg] at h1
  by_contra h0
  have : 0 < ‖x‖ := norm_pos_iff.2 h0
  nlinarith

theorem differentiable_exp : Differentiable ℂ (NormedSpace.exp : A → A) := fun x =>
  (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt

/-- logarithm near the identity -/
noncomputable def lg (h : A) : A := banachLog (1 - h)

theorem exp_lg {h : A} (hh : ‖1 - h‖ < 1) : NormedSpace.exp (lg h) = h := by
  rw [lg, exp_banachLog hh]; abel

theorem lg_term_le (x : A) (n : ℕ) : ‖-((n+1:ℂ)⁻¹ • x^(n+1))‖ ≤ ‖x‖ * ‖x‖ ^ n := by
  have h1 : (1:ℝ) ≤ ‖((n:ℂ)+1)‖ := by
    rw [show ((n:ℂ)+1) = ((n+1:ℕ):ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  rw [norm_neg, norm_smul, norm_inv]
  calc _ ≤ 1 * ‖x‖ ^ (n+1) := by
        gcongr
        · exact inv_le_one_of_one_le₀ h1
        · exact norm_pow_le' x (Nat.succ_pos n)
    _ = _ := by ring

theorem norm_lg_le' {h : A} {r : ℝ} (hh : ‖1 - h‖ ≤ r) (hr : r < 1) : ‖lg h‖ ≤ ‖1 - h‖ * (1 - r)⁻¹ := by
  have h0 : ‖1 - h‖ < 1 := hh.trans_lt hr
  have h2 := (hasSum_geometric_of_lt_one (norm_nonneg (1-h)) h0).mul_left ‖1-h‖
  unfold lg banachLog
  refine (tsum_of_norm_bounded h2 (lg_term_le (1-h))).trans ?_
  gcongr

theorem norm_lg_le {h : A} (hh : ‖1 - h‖ ≤ 1/2) : ‖lg h‖ ≤ 2 * ‖1 - h‖ := by
  have := norm_lg_le' hh (by norm_num)
  norm_num at this; linarith

theorem lg_mem {S : Submodule ℂ A} (hS : IsClosed (S : Set A)) {h : A}
    (hp : ∀ n : ℕ, (1 - h) ^ (n+1) ∈ S) : lg h ∈ S := by
  unfold lg banachLog
  exact tsum_mem hS fun n => S.neg_mem (S.smul_mem _ (hp n))

theorem continuousOn_lg {X : Type*} [TopologicalSpace X] {f : X → A} {s : Set X}
    (hf : ContinuousOn f s) {r : ℝ} (hr : r < 1) (hb : ∀ x ∈ s, ‖1 - f x‖ ≤ r) :
    ContinuousOn (fun x => lg (f x)) s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact continuousOn_empty _
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hb x0 hx0)
  unfold lg banachLog
  refine continuousOn_tsum (u := fun n => r * r ^ n) (fun n => ?_)
    ((summable_geometric_of_lt_one hr0 hr).mul_left r) fun n x hx => ?_
  · exact (((continuousOn_const.sub hf).pow (n+1)).const_smul ((n+1:ℂ)⁻¹)).neg
  · refine (lg_term_le _ n).trans ?_
    have := hb x hx
    gcongr

theorem differentiableOn_lg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {f : V → A} {Ω : Set V} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hb : ∀ z ∈ Ω, ‖1 - f z‖ < 1) :
    DifferentiableOn ℂ (fun z => lg (f z)) Ω := by
  refine differentiableOn_of_tendsto (f := fun N z => ∑ n ∈ Finset.range N,
    -((n+1:ℂ)⁻¹ • (1 - f z)^(n+1))) hΩ (fun N => ?_) fun z hz => ?_
  · refine DifferentiableOn.fun_sum fun n _ => ?_
    exact ((((differentiableOn_const _).sub hf).pow (n+1)).const_smul ((n+1:ℂ)⁻¹)).neg
  · obtain ⟨r, h1, h2⟩ := exists_between (hb z hz)
    have hr0 : 0 ≤ r := (norm_nonneg _).trans h1.le
    have hc : ContinuousAt (fun w => ‖1 - f w‖) z :=
      (continuousAt_const.sub (hf.continuousOn.continuousAt (hΩ.mem_nhds hz))).norm
    refine ⟨{w | ‖1 - f w‖ < r}, hc.eventually (gt_mem_nhds h1), ?_⟩
    unfold lg banachLog
    refine tendstoUniformlyOn_tsum_nat (u := fun n => r * r ^ n)
      ((summable_geometric_of_lt_one hr0 h2).mul_left r) fun n x hx => ?_
    refine (lg_term_le _ n).trans ?_
    have := (show ‖1 - f x‖ < r from hx).le
    gcongr

/-- anti-involution -/
structure AInv (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] where
  t : A →L[ℂ] A
  mul' : ∀ a b, t (a * b) = t b * t a
  inv' : ∀ a, t (t a) = a
  norm' : ∀ a, ‖t a‖ = ‖a‖

namespace AInv
omit [CompleteSpace A] in
theorem one' (T : AInv A) : T.t 1 = 1 := by
  have : T.t 1 * T.t (T.t 1) = T.t (T.t 1) := by rw [← T.mul', T.inv', mul_one, T.inv']
  rwa [T.inv', mul_one] at this

omit [CompleteSpace A] in
theorem pow' (T : AInv A) (a : A) (n : ℕ) : T.t (a ^ n) = T.t a ^ n := by
  induction n with
  | zero => simp [T.one']
  | succ n ih => rw [pow_succ, T.mul', ih, pow_succ']

theorem exp' (T : AInv A) (a : A) : T.t (NormedSpace.exp a) = NormedSpace.exp (T.t a) := by
  have h := (exp_hasSum a).mapL T.t
  simp only [map_smul, T.pow'] at h
  exact h.unique (exp_hasSum _)

theorem lg' (T : AInv A) {h : A} (hh : ‖1 - h‖ < 1) : T.t (lg h) = lg (T.t h) := by
  have h1 := (summable_banachLog hh).hasSum.mapL T.t
  simp only [map_neg, map_smul, T.pow', map_sub, T.one'] at h1
  exact h1.tsum_eq.symm
end AInv

variable (T : AInv A) (J : NonUnitalSubalgebra ℂ A)

def Grp : Set A := {h | T.t h * h = 1 ∧ h * T.t h = 1 ∧ h - 1 ∈ J}

def Lie : Submodule ℂ A where
  carrier := {b | b ∈ J ∧ T.t b = -b}
  add_mem' := fun {a b} ha hb => ⟨J.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]; abel⟩
  zero_mem' := ⟨J.zero_mem, by simp⟩
  smul_mem' := fun c b hb => ⟨J.smul_mem c hb.1, by rw [map_smul, hb.2, smul_neg]⟩

variable {T J}

omit [CompleteSpace A] in
theorem isClosed_Lie (hJ : IsClosed (J : Set A)) : IsClosed (Lie T J : Set A) :=
  hJ.inter (isClosed_eq T.t.continuous continuous_neg)

omit [CompleteSpace A] in
theorem isClosed_Grp (hJ : IsClosed (J : Set A)) : IsClosed (Grp T J) := by
  refine (isClosed_eq (T.t.continuous.mul continuous_id) continuous_const).inter
    ((isClosed_eq (continuous_id.mul T.t.continuous) continuous_const).inter
    (hJ.preimage (continuous_id.sub continuous_const)))

omit [CompleteSpace A] in
theorem one_mem_Grp : (1 : A) ∈ Grp T J := ⟨by simp [T.one'], by simp [T.one'], by simp [J.zero_mem]⟩

omit [CompleteSpace A] in
theorem mul_mem_Grp {g h : A} (hg : g ∈ Grp T J) (hh : h ∈ Grp T J) : g * h ∈ Grp T J := by
  refine ⟨?_, ?_, ?_⟩
  · rw [T.mul', mul_assoc, ← mul_assoc (T.t g), hg.1, one_mul, hh.1]
  · rw [T.mul', mul_assoc, ← mul_assoc h, hh.2.1, one_mul, hg.2.1]
  · have : g * h - 1 = (g - 1) * (h - 1) + (g - 1) + (h - 1) := by noncomm_ring
    rw [this]; exact J.add_mem (J.add_mem (J.mul_mem hg.2.2 hh.2.2) hg.2.2) hh.2.2

omit [CompleteSpace A] in
theorem inv_mem_Grp (hT : ∀ b ∈ J, T.t b ∈ J) {g : A} (hg : g ∈ Grp T J) : T.t g ∈ Grp T J := by
  refine ⟨by rw [T.inv', hg.2.1], by rw [T.inv', hg.1], ?_⟩
  have := hT _ hg.2.2
  rwa [map_sub, T.one'] at this

omit [CompleteSpace A] in
theorem J_pow {x : A} (hx : x ∈ J) (n : ℕ) : x ^ (n+1) ∈ J := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ]; exact J.mul_mem ih hx

theorem exp_sub_one_mem (hJ : IsClosed (J : Set A)) {b : A} (hb : b ∈ J) :
    NormedSpace.exp b - 1 ∈ J := by
  have h1' := (hasSum_nat_add_iff' 1).2 (exp_hasSum b)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul] at h1'
  exact hJ.mem_of_tendsto h1' (Eventually.of_forall fun s =>
    J.toSubmodule.sum_mem fun n _ => J.smul_mem _ (J_pow hb n))

theorem exp_mem_Grp (hJ : IsClosed (J : Set A)) {b : A} (hb : b ∈ Lie T J) :
    NormedSpace.exp b ∈ Grp T J := by
  have h1 : T.t (NormedSpace.exp b) = NormedSpace.exp (-b) := by rw [T.exp', hb.2]
  refine ⟨?_, ?_, exp_sub_one_mem hJ hb.1⟩
  · rw [h1, ← banachExp_add_of_commute (Commute.neg_left (Commute.refl b))]; simp
  · rw [h1, ← banachExp_add_of_commute (Commute.neg_right (Commute.refl b))]; simp

theorem lg_mem_J (hJ : IsClosed (J : Set A)) {h : A} (hh : h - 1 ∈ J) : lg h ∈ J := by
  have h1 : 1 - h ∈ J := by have := J.neg_mem hh; rwa [neg_sub] at this
  exact lg_mem (S := J.toSubmodule) hJ fun n => J_pow h1 n

theorem lg_mem_Lie (hJ : IsClosed (J : Set A)) {h : A} (hh : h ∈ Grp T J) (hs : ‖1 - h‖ ≤ 1/4) :
    lg h ∈ Lie T J := by
  refine ⟨lg_mem_J hJ hh.2.2, ?_⟩
  have e1 : 1 - T.t h = T.t (1 - h) := by rw [map_sub, T.one']
  have hs' : ‖1 - T.t h‖ ≤ 1/4 := by rw [e1, T.norm']; exact hs
  have hl : T.t (lg h) = lg (T.t h) := T.lg' (by linarith)
  rw [hl]
  have hcomm : Commute (lg (T.t h)) (lg h) := by
    have c0 : Commute (1 - T.t h) (1 - h) := by
      have : T.t h * h = h * T.t h := by rw [hh.1, hh.2.1]
      change (1 - T.t h) * (1 - h) = (1 - h) * (1 - T.t h)
      rw [sub_mul, mul_sub, sub_mul, mul_sub, mul_sub, mul_sub, this]; simp; abel
    unfold lg banachLog
    refine Commute.tsum_left _ fun n => Commute.tsum_right _ fun m => ?_
    exact (((c0.pow_pow (n+1) (m+1)).smul_left _).smul_right _).neg_left.neg_right
  have h1 : NormedSpace.exp (lg (T.t h) + lg h) = 1 := by
    rw [banachExp_add_of_commute hcomm, exp_lg (by linarith), exp_lg (by linarith), hh.1]
  have h2 : lg (T.t h) + lg h = 0 := by
    refine eq_zero_of_exp_eq_one ?_ h1
    have a1 := norm_lg_le' hs (by norm_num)
    have a2 := norm_lg_le' hs' (by norm_num)
    norm_num at a1 a2
    calc _ ≤ _ := norm_add_le _ _
      _ < 1 := by linarith
  exact eq_neg_of_add_eq_zero_left h2

theorem lg_mul_eq_zero {h Z : A} (hh : ‖1 - h‖ < 1) (hZ : h * Z = Z) : lg h * Z = 0 := by
  have h1 := (summable_banachLog hh).hasSum.mul_right Z
  have h0 : (1 - h) * Z = 0 := by rw [sub_mul, hZ, one_mul, sub_self]
  have h2 : ∀ n : ℕ, -((n+1:ℂ)⁻¹ • (1-h)^(n+1)) * Z = 0 := fun n => by
    rw [neg_mul, smul_mul_assoc, pow_succ, mul_assoc, h0, mul_zero, smul_zero, neg_zero]
  simp only [h2] at h1
  exact h1.unique hasSum_zero

theorem exp_mul_eq {b Z : A} (hZ : b * Z = 0) : NormedSpace.exp b * Z = Z := by
  have h1 := ((hasSum_nat_add_iff' 1).2 (exp_hasSum b)).mul_right Z
  have h2 : ∀ n : ℕ, (((n+1).factorial : ℂ)⁻¹) • b ^ (n+1) * Z = 0 := fun n => by
    rw [smul_mul_assoc, pow_succ, mul_assoc, hZ, mul_zero, smul_zero]
  simp only [h2] at h1
  have := h1.unique hasSum_zero
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, sub_mul, one_mul] at this
  exact sub_eq_zero.1 this

/-- ordered product of exponentials -/
noncomputable def pexp (b : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => pexp b n * NormedSpace.exp (b n)

theorem pexp_mem_Grp (hJ : IsClosed (J : Set A)) {b : ℕ → A} (m : ℕ) (hb : ∀ j < m, b j ∈ Lie T J) :
    pexp b m ∈ Grp T J := by
  induction m with
  | zero => exact one_mem_Grp
  | succ n ih =>
    exact mul_mem_Grp (ih fun j hj => hb j (hj.trans (Nat.lt_succ_self n)))
      (exp_mem_Grp hJ (hb n (Nat.lt_succ_self n)))

theorem pexp_mul_eq {b : ℕ → A} {Z : A} (m : ℕ) (hb : ∀ j < m, b j * Z = 0) :
    pexp b m * Z = Z := by
  induction m with
  | zero => simp [pexp]
  | succ n ih =>
    rw [pexp, mul_assoc, exp_mul_eq (hb n (Nat.lt_succ_self n)),
      ih fun j hj => hb j (hj.trans (Nat.lt_succ_self n))]

theorem pexp_differentiableOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {b : ℕ → V → A} {Ω : Set V} (m : ℕ) (hb : ∀ j < m, DifferentiableOn ℂ (b j) Ω) :
    DifferentiableOn ℂ (fun z => pexp (fun j => b j z) m) Ω := by
  induction m with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    exact (ih fun j hj => hb j (hj.trans (Nat.lt_succ_self n))).mul
      (differentiable_exp.comp_differentiableOn (hb n (Nat.lt_succ_self n)))

theorem pexp_continuousOn {V : Type*} [TopologicalSpace V]
    {b : ℕ → V → A} {Ω : Set V} (m : ℕ) (hb : ∀ j < m, ContinuousOn (b j) Ω) :
    ContinuousOn (fun z => pexp (fun j => b j z) m) Ω := by
  induction m with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact (ih fun j hj => hb j (hj.trans (Nat.lt_succ_self n))).mul
      (differentiable_exp.continuous.comp_continuousOn (hb n (Nat.lt_succ_self n)))

theorem norm_exp_le_aux {x : A} {M : ℝ} (hx : ‖x‖ ≤ M) :
    ‖NormedSpace.exp x‖ ≤ ‖(1:A)‖ + Real.exp M * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  have h := norm_exp_sub_exp_le hx (show ‖(0:A)‖ ≤ M by simpa using hM)
  rw [NormedSpace.exp_zero, sub_zero] at h
  calc _ = ‖1 + (NormedSpace.exp x - 1)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact h.trans (by gcongr))

theorem pexp_bound (m : ℕ) (M : ℝ) : ∃ C, 0 < C ∧ ∀ b : ℕ → A, (∀ j < m, ‖b j‖ ≤ M) →
    ‖pexp b m‖ ≤ C := by
  induction m with
  | zero => exact ⟨‖(1:A)‖ + 1, by positivity, fun b _ => by simp [pexp]⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C * (‖(1:A)‖ + Real.exp M * |M| + 1), by positivity, fun b hb => ?_⟩
    refine (norm_mul_le _ _).trans ?_
    have h1 := h b fun j hj => hb j (hj.trans (Nat.lt_succ_self n))
    have h2 := norm_exp_le_aux (hb n (Nat.lt_succ_self n))
    have h3 : Real.exp M * M ≤ Real.exp M * |M| := by gcongr; exact le_abs_self M
    gcongr
    linarith

theorem pexp_approx (m : ℕ) (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ b b' : ℕ → A,
    (∀ j < m, ‖b j‖ ≤ M) → (∀ j < m, ‖b' j - b j‖ ≤ δ) → ‖pexp b' m - pexp b m‖ ≤ ε := by
  induction m generalizing ε with
  | zero => exact ⟨1, one_pos, fun b b' _ _ => by simp [pexp, hε.le]⟩
  | succ n ih =>
    obtain ⟨C, hC, hCb⟩ := pexp_bound (A := A) n M
    set L := ‖(1:A)‖ + Real.exp (|M|+1) * (|M|+1) with hL
    have hL0 : 0 < L := by positivity
    obtain ⟨δ, hδ, h⟩ := ih (show 0 < ε / (2 * L) by positivity)
    refine ⟨min (min δ 1) (ε / (2 * C * Real.exp (|M|+1))), by positivity, fun b b' hb hbb => ?_⟩
    have a1 := h b b' (fun j hj => hb j (hj.trans (Nat.lt_succ_self n)))
      fun j hj => (hbb j (hj.trans (Nat.lt_succ_self n))).trans ((min_le_left _ _).trans (min_le_left _ _))
    have a2 := hCb b fun j hj => hb j (hj.trans (Nat.lt_succ_self n))
    have b1 : ‖b n‖ ≤ |M| + 1 := by
      have := hb n (Nat.lt_succ_self n); have := le_abs_self M; linarith
    have b3 := hbb n (Nat.lt_succ_self n)
    have b2 : ‖b' n‖ ≤ |M| + 1 := by
      have h1 := hb n (Nat.lt_succ_self n); have h2 := le_abs_self M
      have h3 := b3.trans ((min_le_left _ _).trans (min_le_right _ _))
      calc ‖b' n‖ = ‖b n + (b' n - b n)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith
    have a3 := norm_exp_sub_exp_le b2 b1
    have a4 := norm_exp_le_aux b2
    have b4 := b3.trans (min_le_right _ _)
    have e : pexp b' (n+1) - pexp b (n+1) = (pexp b' n - pexp b n) * NormedSpace.exp (b' n)
        + pexp b n * (NormedSpace.exp (b' n) - NormedSpace.exp (b n)) := by
      simp only [pexp]; noncomm_ring
    rw [e]
    calc _ ≤ ‖pexp b' n - pexp b n‖ * ‖NormedSpace.exp (b' n)‖
        + ‖pexp b n‖ * ‖NormedSpace.exp (b' n) - NormedSpace.exp (b n)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ε / (2 * L) * L + C * (Real.exp (|M|+1) * (ε / (2 * C * Real.exp (|M|+1)))) := by
          gcongr
          exact a3.trans (by gcongr)
      _ = ε := by field_simp; ring

end Exp
end Oka

end P5

section P6

namespace Oka
open Set Filter Topology OMA.P_mo_374847

section Path
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

theorem norm_cm_aux (T : AInv A) (X : Type*) [TopologicalSpace X] [CompactSpace X] (h : C(X, A)) :
    ‖(⟨fun x => T.t (h x), by fun_prop⟩ : C(X, A))‖ ≤ ‖h‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x
  simp only [ContinuousMap.coe_mk, T.norm']
  exact h.norm_coe_le_norm x

noncomputable def cmL (T : AInv A) (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C(X, A) →L[ℂ] C(X, A) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun x => T.t (h x), by fun_prop⟩
      map_add' := fun a b => by ext x; exact map_add T.t _ _
      map_smul' := fun c a => by ext x; exact map_smul T.t _ _ } 1 fun h => by
    rw [one_mul]; exact norm_cm_aux T X h

theorem norm_cmL_le (T : AInv A) (X : Type*) [TopologicalSpace X] [CompactSpace X] (h : C(X, A)) :
    ‖cmL T X h‖ ≤ ‖h‖ := norm_cm_aux T X h

/-- pointwise anti-involution on continuous functions -/
noncomputable def AInv.cm (T : AInv A) (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    AInv C(X, A) where
  t := cmL T X
  mul' := fun a b => by ext x; exact T.mul' _ _
  inv' := fun a => by ext x; exact T.inv' _
  norm' := fun a => by
    refine le_antisymm (norm_cmL_le T X a) ?_
    have h2 := norm_cmL_le T X (cmL T X a)
    rwa [show cmL T X (cmL T X a) = a by ext x; exact T.inv' _] at h2

@[simp] theorem cm_apply (T : AInv A) (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (a : C(X, A)) (x : X) : (T.cm X).t a x = T.t (a x) := rfl

/-- functions into `J` vanishing on `X0` -/
def JX (J : NonUnitalSubalgebra ℂ A) (X : Type*) [TopologicalSpace X] [CompactSpace X] (X0 : Set X) :
    NonUnitalSubalgebra ℂ C(X, A) where
  carrier := {b | (∀ x ∈ X0, b x = 0) ∧ ∀ x, b x ∈ J}
  add_mem' := fun {a b} ha hb => ⟨fun x hx => by simp [ha.1 x hx, hb.1 x hx],
    fun x => J.add_mem (ha.2 x) (hb.2 x)⟩
  zero_mem' := ⟨fun x _ => rfl, fun x => J.zero_mem⟩
  mul_mem' := fun {a b} ha hb => ⟨fun x hx => by simp [ha.1 x hx],
    fun x => J.mul_mem (ha.2 x) (hb.2 x)⟩
  smul_mem' := fun c b hb => ⟨fun x hx => by simp [hb.1 x hx], fun x => J.smul_mem c (hb.2 x)⟩

theorem mem_JX {J : NonUnitalSubalgebra ℂ A} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {X0 : Set X} {b : C(X, A)} : b ∈ JX J X X0 ↔ (∀ x ∈ X0, b x = 0) ∧ ∀ x, b x ∈ J := Iff.rfl

theorem isClosed_JX {J : NonUnitalSubalgebra ℂ A} (hJ : IsClosed (J : Set A))
    (X : Type*) [TopologicalSpace X] [CompactSpace X] (X0 : Set X) :
    IsClosed (JX J X X0 : Set C(X, A)) := by
  have : (JX J X X0 : Set C(X, A)) = (⋂ x ∈ X0, {b | b x = 0}) ∩ ⋂ x, {b | b x ∈ J} := by
    ext b; simp [mem_JX]
  rw [this]
  refine (isClosed_biInter fun x _ => ?_).inter (isClosed_iInter fun x => ?_)
  · exact isClosed_eq (continuous_eval_const x) continuous_const
  · exact hJ.preimage (continuous_eval_const x)

theorem stable_JX {T : AInv A} {J : NonUnitalSubalgebra ℂ A} (hT : ∀ b ∈ J, T.t b ∈ J)
    (X : Type*) [TopologicalSpace X] [CompactSpace X] (X0 : Set X) :
    ∀ b ∈ JX J X X0, (T.cm X).t b ∈ JX J X X0 := fun b hb =>
  ⟨fun x hx => by simp [hb.1 x hx], fun x => hT _ (hb.2 x)⟩

theorem mem_Grp_cm {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {X0 : Set X} {h : C(X, A)} :
    h ∈ Grp (T.cm X) (JX J X X0) ↔ (∀ x ∈ X0, h x = 1) ∧ ∀ x, h x ∈ Grp T J := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x hx => sub_eq_zero.1 (h3 x hx), fun x => ⟨?_, ?_, h4 x⟩⟩
    · exact congrArg (fun f : C(X, A) => f x) h1
    · exact congrArg (fun f : C(X, A) => f x) h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, fun x hx => sub_eq_zero.2 (h1 x hx), fun x => (h2 x).2.2⟩
    · ext x; exact (h2 x).1
    · ext x; exact (h2 x).2.1


/-- constant functions -/
def cst (a : A) : C(unitInterval, A) := ContinuousMap.const _ a
@[simp] theorem cst_apply (a : A) (s : unitInterval) : cst a s = a := rfl

/-- truncation of the parameter -/
noncomputable def kap (σ : unitInterval) : C(unitInterval, A) →L[ℂ] C(unitInterval, A) :=
  LinearMap.mkContinuous
    { toFun := fun h => h.comp ⟨fun s => min s σ, by fun_prop⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl } 1 fun h => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun x => h.norm_coe_le_norm _

@[simp] theorem kap_apply (σ : unitInterval) (h : C(unitInterval, A)) (s : unitInterval) : kap σ h s = h (min s σ) := rfl

theorem norm_kap_le (σ : unitInterval) (h : C(unitInterval, A)) : ‖kap σ h‖ ≤ ‖h‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun x => h.norm_coe_le_norm _

theorem kap_mem_Grp {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {h : C(unitInterval, A)}
    (hh : h ∈ Grp (T.cm unitInterval) (JX J unitInterval {0})) (σ : unitInterval) : kap σ h ∈ Grp (T.cm unitInterval) (JX J unitInterval {0}) := by
  rw [mem_Grp_cm] at hh ⊢
  refine ⟨fun x hx => ?_, fun x => hh.2 _⟩
  rw [kap_apply, show x = 0 from hx, show min (0:unitInterval) σ = 0 from min_eq_left σ.2.1]
  exact hh.1 0 rfl

theorem kap_zero {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {h : C(unitInterval, A)}
    (hh : h ∈ Grp (T.cm unitInterval) (JX J unitInterval {0})) : kap 0 h = 1 := by
  rw [mem_Grp_cm] at hh
  ext s
  rw [kap_apply, show min s (0:unitInterval) = 0 from min_eq_right s.2.1]
  exact hh.1 0 rfl

theorem kap_one (h : C(unitInterval, A)) : kap 1 h = h := by
  ext s
  rw [kap_apply, show min s (1:unitInterval) = s from min_eq_left s.2.2]

theorem continuous_kap : Continuous fun p : unitInterval × C(unitInterval, A) => kap p.1 p.2 := by
  have h1 : Continuous fun σ : unitInterval => (⟨fun s => min s σ, by fun_prop⟩ : C(unitInterval, unitInterval)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      simp only [Function.uncurry_def, ContinuousMap.coe_mk]; fun_prop)
  exact (continuous_snd).compCM (h1.comp continuous_fst)

noncomputable def node (m j : ℕ) : unitInterval := projIcc 0 1 zero_le_one ((j:ℝ) / m)

theorem node_zero (m : ℕ) : node m 0 = 0 := by
  simp [node, projIcc_left]

theorem node_self {m : ℕ} (hm : 0 < m) : node m m = 1 := by
  have : ((m:ℝ) / m) = 1 := div_self (by positivity)
  simp [node, this, projIcc_right]

theorem dist_node (m j : ℕ) (hm : 0 < m) : dist (node m j) (node m (j+1)) ≤ 1 / m := by
  have h1 : dist (node m j) (node m (j+1)) ≤ dist ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m) := by
    have := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m)
    simpa [node] using this
  refine h1.trans (le_of_eq ?_)
  rw [dist_comm, Real.dist_eq, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]

/-- increments of a path -/
noncomputable def incr (T : AInv A) (m j : ℕ) (h : C(unitInterval, A)) : C(unitInterval, A) :=
  (T.cm unitInterval).t (kap (node m j) h) * kap (node m (j+1)) h

theorem continuous_incr (T : AInv A) (m j : ℕ) : Continuous (incr T m j) :=
  ((T.cm unitInterval).t.continuous.comp (kap (node m j)).continuous).mul (kap (node m (j+1))).continuous

theorem incr_mem_Grp {T : AInv A} {J : NonUnitalSubalgebra ℂ A} (hT : ∀ b ∈ J, T.t b ∈ J)
    {h : C(unitInterval, A)} (hh : h ∈ Grp (T.cm unitInterval) (JX J unitInterval {0})) (m j : ℕ) :
    incr T m j h ∈ Grp (T.cm unitInterval) (JX J unitInterval {0}) :=
  mul_mem_Grp (inv_mem_Grp (stable_JX hT unitInterval _) (kap_mem_Grp hh _)) (kap_mem_Grp hh _)

theorem incr_mul_cst {T : AInv A} {J : NonUnitalSubalgebra ℂ A}
    {h : C(unitInterval, A)} (hh : h ∈ Grp (T.cm unitInterval) (JX J unitInterval {0})) {Z : A} (hZ : h * cst Z = cst Z) (m j : ℕ) :
    incr T m j h * cst Z = cst Z := by
  have h1 : ∀ s, h s * Z = Z := fun s => congrArg (fun f : C(unitInterval, A) => f s) hZ
  rw [mem_Grp_cm] at hh
  ext s
  change T.t (h (min s (node m j))) * h (min s (node m (j+1))) * Z = Z
  rw [mul_assoc, h1]
  nth_rewrite 1 [← h1 (min s (node m j))]
  rw [← mul_assoc, (hh.2 _).1, one_mul]

theorem exists_fine {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {K : Set C(unitInterval, A)}
    (hK : IsCompact K) (hKG : K ⊆ Grp (T.cm unitInterval) (JX J unitInterval {0})) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ h ∈ K, ∀ j, ‖1 - incr T m j h‖ ≤ ε := by
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 < M ∧ ∀ h ∈ K, ‖h‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    exact ⟨max M 1, by positivity, fun h hh => (hM h hh).trans (le_max_left _ _)⟩
  have hu : UniformContinuousOn (fun p : unitInterval × C(unitInterval, A) => kap p.1 p.2) (univ ×ˢ K) :=
    (isCompact_univ.prod hK).uniformContinuousOn_of_continuous continuous_kap.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu (ε / M) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := (by positivity : (0:ℝ) < 1/δ).trans hm
    exact_mod_cast this
  refine ⟨m, hm0, fun g hg j => ?_⟩
  have h1 := h (node m j, g) ⟨mem_univ _, hg⟩ (node m (j+1), g) ⟨mem_univ _, hg⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    refine (dist_node m j hm0).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)] at hm ⊢; linarith)
  rw [dist_eq_norm] at h1
  have h2 := kap_mem_Grp (hKG hg) (node m j)
  have e : 1 - incr T m j g = (T.cm unitInterval).t (kap (node m j) g) *
      (kap (node m j) g - kap (node m (j+1)) g) := by
    rw [mul_sub, h2.1]; rfl
  rw [e]
  calc _ ≤ _ := norm_mul_le _ _
    _ ≤ M * (ε / M) := by
      refine mul_le_mul ?_ h1.le (norm_nonneg _) hM0.le
      rw [AInv.norm']; exact (norm_kap_le _ _).trans (hM g hg)
    _ = ε := by field_simp

theorem pexp_incr [CompleteSpace A] {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {h : C(unitInterval, A)}
    (hh : h ∈ Grp (T.cm unitInterval) (JX J unitInterval {0})) {m : ℕ} (hm : 0 < m)
    (hs : ∀ j < m, ‖1 - incr T m j h‖ < 1) :
    pexp (fun j => lg (incr T m j h)) m = h := by
  have key : ∀ n ≤ m, pexp (fun j => lg (incr T m j h)) n = kap (node m n) h := by
    intro n hn
    induction n with
    | zero => rw [node_zero, kap_zero hh]; rfl
    | succ n ih =>
      rw [pexp, ih (Nat.le_of_succ_le hn), exp_lg (hs n hn), incr, ← mul_assoc,
        (kap_mem_Grp hh _).2.1, one_mul]
  rw [key m le_rfl, node_self hm, kap_one]

theorem lg_incr_mul [CompleteSpace A] {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {h : C(unitInterval, A)}
    (hh : h ∈ Grp (T.cm unitInterval) (JX J unitInterval {0})) {Z : A} (hZ : h * cst Z = cst Z) {m j : ℕ}
    (hs : ‖1 - incr T m j h‖ < 1) : lg (incr T m j h) * cst Z = 0 :=
  lg_mul_eq_zero hs (incr_mul_cst hh hZ m j)

theorem differentiableOn_incr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (T : AInv A)
    {f : V → C(unitInterval, A)} {Ω : Set V} (hf : DifferentiableOn ℂ f Ω) (m j : ℕ) :
    DifferentiableOn ℂ (fun z => incr T m j (f z)) Ω :=
  have h1 := ((T.cm unitInterval).t.comp (kap (node m j))).differentiable.comp_differentiableOn hf
  have h2 := (kap (A := A) (node m (j+1))).differentiable.comp_differentiableOn hf
  h1.mul h2

end Path
end Oka

end P6

section P7

open scoped Topology Complex
open Set Filter Metric MeasureTheory OMA.P_mo_374847

namespace Oka

section LinExt
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- two point interpolation in the coordinate `z 1` -/
noncomputable def interp (F : (Fin (k+2) → ℂ) → E) (z : Fin (k+2) → ℂ) (s : ℂ) : E :=
  (2 * s)⁻¹ • ((s + z 1) • F (Function.update z 1 s) + (s - z 1) • F (Function.update z 1 (-s)))

theorem interp_neg (F : (Fin (k+2) → ℂ) → E) (z : Fin (k+2) → ℂ) (s : ℂ) :
    interp F z (-s) = interp F z s := by
  unfold interp
  rw [neg_neg, mul_neg, inv_neg, neg_smul, ← smul_neg]
  congr 1
  rw [neg_add, ← neg_smul, ← neg_smul, add_comm]
  congr 2 <;> ring

theorem interp_eq (F : (Fin (k+2) → ℂ) → E) (z : Fin (k+2) → ℂ) {s t : ℂ} (h : s^2 = t^2) :
    interp F z s = interp F z t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rfl
  · exact interp_neg F z t

theorem interp_self (F : (Fin (k+2) → ℂ) → E) (z : Fin (k+2) → ℂ) (h : z 1 ≠ 0) :
    interp F z (z 1) = F z := by
  unfold interp
  rw [sub_self, zero_smul, add_zero, smul_smul, Function.update_eq_self, ← two_mul,
    inv_mul_cancel₀ (by simpa using h), one_smul]

theorem sq_of_qf {z : Fin (k+2) → ℂ} (h : qf z = 1) : z 1 ^ 2 = pp z := by
  have := qf_sub_one z
  rw [h, sub_self] at this
  exact (sub_eq_zero.1 this.symm)

theorem sqrt_branch {z0 : Fin (k+2) → ℂ} (h0 : pp z0 ≠ 0) :
    ∃ (W : Set (Fin (k+2) → ℂ)) (σ : (Fin (k+2) → ℂ) → ℂ), IsOpen W ∧ z0 ∈ W ∧
      DifferentiableOn ℂ σ W ∧ ∀ z ∈ W, σ z ≠ 0 ∧ σ z ^ 2 = pp z := by
  obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_pow_nat_eq (pp z0) two_pos
  have hs0' : s0 ≠ 0 := by rintro rfl; exact h0 (by rw [← hs0]; norm_num)
  have hp : Differentiable ℂ (pp : (Fin (k+2) → ℂ) → ℂ) := differentiable_pp
  have hcd : Differentiable ℂ fun z : Fin (k+2) → ℂ => pp z / pp z0 := by
    simpa only [div_eq_mul_inv] using hp.mul_const _
  refine ⟨{z | pp z / pp z0 ∈ Complex.slitPlane}, fun z => s0 * Complex.exp (Complex.log (pp z / pp z0) / 2),
    Complex.isOpen_slitPlane.preimage hcd.continuous, ?_, ?_, ?_⟩
  · simp [div_self h0]
  · refine DifferentiableOn.const_mul (DifferentiableOn.cexp ?_) _
    have h1 : DifferentiableOn ℂ (fun z : Fin (k+2) → ℂ => Complex.log (pp z / pp z0))
        {z | pp z / pp z0 ∈ Complex.slitPlane} := hcd.differentiableOn.clog fun z hz => hz
    simpa only [div_eq_mul_inv] using h1.mul_const (2:ℂ)⁻¹
  · intro z hz
    have hz' : pp z / pp z0 ≠ 0 := Complex.slitPlane_ne_zero hz
    refine ⟨mul_ne_zero hs0' (Complex.exp_ne_zero _), ?_⟩
    rw [mul_pow, ← Complex.exp_nat_mul, hs0, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log hz', mul_div_cancel₀ _ h0]

variable [CompleteSpace E]

theorem lin_ext_local {Ω U : Set (Fin (k+2) → ℂ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : (Fin (k+2) → ℂ) → E} (hF : DifferentiableOn ℂ F U)
    (hmem : ∀ z ∈ Ω, ∀ t : ℂ, t^2 = pp z → Function.update z 1 t ∈ U) {z0 : Fin (k+2) → ℂ}
    (hz0 : z0 ∈ Ω) :
    ∃ (W : Set (Fin (k+2) → ℂ)) (G : (Fin (k+2) → ℂ) → E), IsOpen W ∧ z0 ∈ W ∧ W ⊆ Ω ∧
      DifferentiableOn ℂ G W ∧ ∀ z ∈ W, (∀ s, s ^ 2 = pp z → s ≠ 0 → G z = interp F z s) ∧
        (qf z = 1 → G z = F z) := by
  by_cases h0 : pp z0 = 0
  · -- circle integral
    have hu0 : Function.update z0 1 0 ∈ U := hmem z0 hz0 0 (by rw [h0]; norm_num)
    have hcu : Continuous fun p : (Fin (k+2) → ℂ) × ℂ => Function.update p.1 1 p.2 :=
      continuous_fst.update 1 continuous_snd
    have hnh : {p : (Fin (k+2) → ℂ) × ℂ | Function.update p.1 1 p.2 ∈ U} ∈ 𝓝 (z0, (0:ℂ)) :=
      (hU.preimage hcu).mem_nhds hu0
    rw [nhds_prod_eq] at hnh
    obtain ⟨W1, hW1, T1, hT1, hsub⟩ := Filter.mem_prod_iff.1 hnh
    obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hT1
    obtain ⟨W2, hW2s, hW2o, hW2⟩ := _root_.mem_nhds_iff.1 hW1
    set W := (W2 ∩ Ω) ∩ {z | ‖pp z‖ < r^2} with hW
    have hWo : IsOpen W := (hW2o.inter hΩ).inter (isOpen_lt differentiable_pp.continuous.norm continuous_const)
    have hWU : ∀ z ∈ W, ∀ t ∈ closedBall (0:ℂ) r, Function.update z 1 t ∈ U := fun z hz t ht =>
      hsub (show (z, t) ∈ W1 ×ˢ T1 from ⟨hW2s hz.1.1, hrT ht⟩)
    have hsr : sphere (0:ℂ) |r| ⊆ closedBall 0 r := by rw [abs_of_pos hr]; exact sphere_subset_closedBall
    have hne : ∀ z ∈ W, ∀ t ∈ sphere (0:ℂ) |r|, t^2 - pp z ≠ 0 := by
      intro z hz t ht h
      have h1 : ‖t‖ = r := by simpa [abs_of_pos hr] using ht
      have h2 : ‖pp z‖ < r^2 := hz.2
      rw [← sub_eq_zero.1 h, norm_pow, h1] at h2
      exact lt_irrefl _ h2
    refine ⟨W, fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ t in C(0, r), ((t + z 1) / (t^2 - pp z)) •
      F (Function.update z 1 t), hWo, ⟨⟨hW2, hz0⟩, by simp [h0, hr]⟩, fun z hz => hz.1.2, ?_, ?_⟩
    · apply DifferentiableOn.const_smul
      refine circ_hol (K := fun t z => (t + z 1) / (t^2 - pp z)) hWo ?_ ?_ hF
        (fun z hz t ht => hWU z hz t (hsr ht))
      · have hp : Continuous (pp : (Fin (k+2) → ℂ) → ℂ) := differentiable_pp.continuous
        refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        exact hne z hz t ht
      · intro t ht
        have hp : Differentiable ℂ (pp : (Fin (k+2) → ℂ) → ℂ) := differentiable_pp
        simp only [div_eq_mul_inv]
        refine DifferentiableOn.mul (by fun_prop) (DifferentiableOn.inv (by fun_prop) fun z hz => hne z hz t ht)
    · intro z hz
      have hFd : DifferentiableOn ℂ (fun t => F (Function.update z 1 t)) (closedBall 0 r) := by
        refine hF.comp (fun t _ => ?_) (fun t ht => hWU z hz t ht)
        exact (hasFDerivAt_update (𝕜 := ℂ) z t).differentiableAt.differentiableWithinAt
      have hdc : DiffContOnCl ℂ (fun t => F (Function.update z 1 t)) (ball 0 r) :=
        (hFd.mono closure_ball_subset_closedBall).diffContOnCl
      have hC : ∀ w ∈ ball (0:ℂ) r, ∮ t in C(0, r), (t - w)⁻¹ • F (Function.update z 1 t) =
          (2 * Real.pi * Complex.I : ℂ) • F (Function.update z 1 w) := fun w hw => hdc.circleIntegral_sub_inv_smul hw
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      have hint : ∀ c : ℂ, ∀ w ∈ ball (0:ℂ) r, CircleIntegrable (fun t => c • ((t - w)⁻¹ • F (Function.update z 1 t))) 0 r := by
        intro c w hw
        refine ContinuousOn.circleIntegrable hr.le (ContinuousOn.const_smul ?_ c)
        refine ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun t ht h => ?_)
          (hFd.continuousOn.mono sphere_subset_closedBall)
        rw [sub_eq_zero.1 h] at ht
        have h1 : ‖w‖ = r := by simpa using ht
        have h2 : ‖w‖ < r := by simpa using hw
        linarith
      have key : ∀ s, s ^ 2 = pp z → s ≠ 0 → (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ t in C(0, r),
          ((t + z 1) / (t^2 - pp z)) • F (Function.update z 1 t)) = interp F z s := by
        intro s hs hs0
        have hsb : s ∈ ball (0:ℂ) r := by
          have : ‖pp z‖ < r^2 := hz.2
          rw [← hs, norm_pow] at this
          simpa using lt_of_pow_lt_pow_left₀ 2 hr.le this
        have hsb' : -s ∈ ball (0:ℂ) r := by simpa using hsb
        have e : ∮ t in C(0, r), ((t + z 1) / (t^2 - pp z)) • F (Function.update z 1 t) =
            ∮ t in C(0, r), (((2*s)⁻¹ * (s + z 1)) • ((t - s)⁻¹ • F (Function.update z 1 t)) +
              ((2*s)⁻¹ * (s - z 1)) • ((t - (-s))⁻¹ • F (Function.update z 1 t))) := by
          refine circleIntegral.integral_congr hr.le fun t ht => ?_
          have hn := hne z hz t (by rwa [abs_of_pos hr])
          rw [← hs] at hn
          have h1 : t - s ≠ 0 := fun h => hn (by rw [show t^2 - s^2 = (t-s)*(t+s) by ring, h, zero_mul])
          have h2 : t + s ≠ 0 := fun h => hn (by rw [show t^2 - s^2 = (t-s)*(t+s) by ring, h, mul_zero])
          simp only [smul_smul, ← add_smul]
          congr 1
          rw [← hs, sub_neg_eq_add]
          rw [show t^2 - s^2 = (t-s)*(t+s) by ring]
          field_simp; ring
        rw [e, circleIntegral.integral_add (hint _ s hsb) (hint _ (-s) hsb'),
          circleIntegral.integral_smul, circleIntegral.integral_smul, hC s hsb, hC (-s) hsb']
        unfold interp
        simp only [smul_add, smul_smul]
        congr 2 <;> field_simp
      refine ⟨key, ?_⟩
      · intro hq
        have h1 := sq_of_qf hq
        by_cases hz1 : z 1 = 0
        · have hp : pp z = 0 := by rw [← h1, hz1]; norm_num
          have e : ∮ t in C(0, r), ((t + z 1) / (t^2 - pp z)) • F (Function.update z 1 t) =
              ∮ t in C(0, r), (t - 0)⁻¹ • F (Function.update z 1 t) := by
            refine circleIntegral.integral_congr hr.le fun t ht => ?_
            simp only [hp, hz1, add_zero, sub_zero]
            congr 1
            rw [pow_two, div_mul_cancel_left₀]
            rintro rfl
            simp at ht; exact hr.ne ht
          simp only []
          rw [e, hC 0 (by simpa using hr), smul_smul, inv_mul_cancel₀ hpi, one_smul]
          congr 1; rw [← hz1, Function.update_eq_self]
        · exact (key (z 1) h1 hz1).trans (interp_self F z hz1)
  · obtain ⟨W, σ, hWo, hzW, hσ, hW⟩ := sqrt_branch h0
    have hu : ∀ τ : (Fin (k+2) → ℂ) → ℂ, DifferentiableOn ℂ τ (W ∩ Ω) → (∀ z ∈ W ∩ Ω, τ z ^ 2 = pp z) →
        DifferentiableOn ℂ (fun z => F (Function.update z 1 (τ z))) (W ∩ Ω) := by
      intro τ hτ hτ2
      refine hF.comp (f := fun z => Function.update z 1 (τ z)) ?_ fun z hz => hmem z hz.2 _ (hτ2 z hz)
      rw [differentiableOn_pi]
      intro i
      by_cases hi : i = 1
      · subst hi; simpa using hτ
      · simp only [Function.update_of_ne hi]; fun_prop
    refine ⟨W ∩ Ω, fun z => interp F z (σ z), hWo.inter hΩ, ⟨hzW, hz0⟩, inter_subset_right, ?_, ?_⟩
    · have hσ' := hσ.mono (inter_subset_left (t := Ω))
      have hz1 : DifferentiableOn ℂ (fun z : Fin (k+2) → ℂ => z 1) (W ∩ Ω) := by fun_prop
      unfold interp
      refine DifferentiableOn.smul (DifferentiableOn.inv (hσ'.const_mul _) fun z hz =>
        mul_ne_zero two_ne_zero (hW z hz.1).1) ?_
      exact ((hσ'.add hz1).smul (hu σ hσ' fun z hz => (hW z hz.1).2)).add
        ((hσ'.sub hz1).smul (hu (fun z => - σ z) hσ'.neg fun z hz => by rw [neg_sq]; exact (hW z hz.1).2))
    · intro z hz
      refine ⟨fun s hs _ => interp_eq F z (by rw [hs]; exact (hW z hz.1).2), fun hq => ?_⟩
      have h1 := sq_of_qf hq
      have h2 := (hW z hz.1)
      have hz1 : z 1 ≠ 0 := by
        intro h; rw [h] at h1; apply h2.1
        have : σ z ^ 2 = 0 := by rw [h2.2, ← h1]; norm_num
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      exact (interp_eq F z (by rw [h1]; exact h2.2)).trans (interp_self F z hz1)

/-- linear holomorphic extension from the quadric -/
theorem lin_ext {Ω U : Set (Fin (k+2) → ℂ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : (Fin (k+2) → ℂ) → E} (hF : DifferentiableOn ℂ F U)
    (hmem : ∀ z ∈ Ω, ∀ t : ℂ, t^2 = pp z → Function.update z 1 t ∈ U) {S : Submodule ℂ E}
    (hS : IsClosed (S : Set E))
    (hFS : ∀ z ∈ Ω, ∀ t : ℂ, t^2 = pp z → F (Function.update z 1 t) ∈ S) :
    ∃ G : (Fin (k+2) → ℂ) → E, DifferentiableOn ℂ G Ω ∧ (∀ z ∈ Ω, qf z = 1 → G z = F z) ∧
      ∀ z ∈ Ω, G z ∈ S := by
  classical
  choose! W G hWo hzW hWΩ hG hGp using fun z0 (hz0 : z0 ∈ Ω) => lin_ext_local hΩ hU hF hmem hz0
  have hsame : ∀ z0 ∈ Ω, ∀ z ∈ W z0, G z z = G z0 z := by
    intro z0 hz0 z hz
    have hzΩ := hWΩ z0 hz0 hz
    refine eq_of_pp_dense ((hG z hzΩ).continuousOn.continuousAt ((hWo z hzΩ).mem_nhds (hzW z hzΩ)))
      ((hG z0 hz0).continuousOn.continuousAt ((hWo z0 hz0).mem_nhds hz)) ?_
    filter_upwards [(hWo z hzΩ).mem_nhds (hzW z hzΩ), (hWo z0 hz0).mem_nhds hz] with w hw1 hw2 hp
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (pp w) two_pos
    have hs0 : s ≠ 0 := by rintro rfl; exact hp (by rw [← hs]; norm_num)
    rw [(hGp z hzΩ w hw1).1 s hs hs0, (hGp z0 hz0 w hw2).1 s hs hs0]
  have hd : DifferentiableOn ℂ (fun z => G z z) Ω := by
    intro z0 hz0
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℂ (G z0) z0 := (hG z0 hz0).differentiableAt ((hWo z0 hz0).mem_nhds (hzW z0 hz0))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hWo z0 hz0).mem_nhds (hzW z0 hz0)] with z hz using hsame z0 hz0 z hz
  refine ⟨fun z => G z z, hd, fun z hz hq => (hGp z hz z (hzW z hz)).2 hq, ?_⟩
  have hne : ∀ z ∈ Ω, pp z ≠ 0 → G z z ∈ S := by
    intro z hz hp
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (pp z) two_pos
    have hs0 : s ≠ 0 := by rintro rfl; exact hp (by rw [← hs]; norm_num)
    rw [(hGp z hz z (hzW z hz)).1 s hs hs0]
    exact S.smul_mem _ (S.add_mem (S.smul_mem _ (hFS z hz s hs))
      (S.smul_mem _ (hFS z hz (-s) (by rw [neg_sq, hs]))))
  intro z hz
  by_cases hp : pp z = 0
  · obtain ⟨w, hw, hw0⟩ := pp_dense hp
    have hc : ContinuousAt (fun z => G z z) z := hd.continuousOn.continuousAt (hΩ.mem_nhds hz)
    refine hS.mem_of_tendsto (hc.tendsto.comp hw) ?_
    filter_upwards [hw.eventually (hΩ.mem_nhds hz), hw0] with t ht ht0 using hne _ ht ht0
  · exact hne z hz hp

end LinExt
end Oka

end P7

section P8

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka

section Weier
variable {k : ℕ}

/-- restrictions of entire functions which are real on `K` -/
noncomputable def entAlg (K : Set (Fin k → ℂ)) : Subalgebra ℝ C(K, ℝ) where
  carrier := {g | ∃ p : (Fin k → ℂ) → ℂ, Differentiable ℂ p ∧ ∀ x : K, p x = (g x : ℂ)}
  mul_mem' := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    exact ⟨fun z => p z * q z, hp.mul hq, fun x => by simp [hpa, hqb]⟩
  add_mem' := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    exact ⟨fun z => p z + q z, hp.add hq, fun x => by simp [hpa, hqb]⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiable_const _, fun x => by simp⟩

theorem weier_scalar {K : Set (Fin k → ℂ)} (hK : IsCompact K) (hr : ∀ x ∈ K, ∀ i, (x i).im = 0)
    (g : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : (Fin k → ℂ) → ℂ, Differentiable ℂ p ∧ ∀ x : K, ‖p x - g x‖ ≤ ε := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hsep : (entAlg K).SeparatesPoints := by
    intro x y hxy
    have : ∃ i, (x : Fin k → ℂ) i ≠ (y : Fin k → ℂ) i := by
      by_contra h; push_neg at h; exact hxy (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := this
    refine ⟨fun x : K => ((x : Fin k → ℂ) i).re, ⟨⟨fun x : K => ((x : Fin k → ℂ) i).re, Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)⟩,
      ⟨fun z => z i, by fun_prop, fun x => ?_⟩, rfl⟩, fun h => hi ?_⟩
    · apply Complex.ext <;> simp [hr x x.2 i]
    · apply Complex.ext
      · exact h
      · rw [hr x x.2 i, hr y y.2 i]
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints (entAlg K) hsep
  have hg : g ∈ closure (entAlg K : Set C(K, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, htop]; trivial
  obtain ⟨g', ⟨p, hp, hpg⟩, hd⟩ := Metric.mem_closure_iff.1 hg ε hε
  refine ⟨p, hp, fun x => ?_⟩
  rw [hpg, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist x).trans hd.le

/-- Weierstrass approximation with Banach values -/
theorem weier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set (Fin k → ℂ)} (hK : IsCompact K) (hr : ∀ x ∈ K, ∀ i, (x i).im = 0)
    {f : (Fin k → ℂ) → E} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : (Fin k → ℂ) → E, Differentiable ℂ P ∧ (∀ x ∈ K, ‖P x - f x‖ ≤ ε) ∧
      ∀ S : Submodule ℂ E, (∀ x ∈ K, f x ∈ S) → ∀ z, P z ∈ S := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have himg : IsCompact (f '' K) := hK.image_of_continuousOn hf
  obtain ⟨t, htK, htc⟩ := himg.elim_nhds_subcover (fun y => ball y (ε/2))
    (fun y _ => ball_mem_nhds y (half_pos hε))
  set φ : E → K → ℝ := fun y x => max 0 (ε/2 - ‖f x - y‖) with hφ
  have hfK : Continuous fun x : K => f x := continuousOn_iff_continuous_restrict.1 hf
  have hφc : ∀ y, Continuous (φ y) := fun y =>
    continuous_const.max (continuous_const.sub (hfK.sub continuous_const).norm)
  have hφ0 : ∀ y x, 0 ≤ φ y x := fun y x => le_max_left _ _
  have hsum : ∀ x, 0 < ∑ y ∈ t, φ y x := by
    intro x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htc (mem_image_of_mem f x.2))
    refine Finset.sum_pos' (fun y _ => hφ0 y x) ⟨y, hy, lt_max_of_lt_right ?_⟩
    rw [mem_ball, dist_eq_norm] at hxy; linarith
  set ψ : E → C(K, ℝ) := fun y => ⟨fun x => φ y x / ∑ y ∈ t, φ y x,
    (hφc y).div (continuous_finset_sum _ fun y _ => hφc y) fun x => (hsum x).ne'⟩ with hψ
  have hψs : ∀ x, ∑ y ∈ t, ψ y x = 1 := fun x => by
    simp only [hψ, ContinuousMap.coe_mk, ← Finset.sum_div]; exact div_self (hsum x).ne'
  have hψ0 : ∀ y x, 0 ≤ ψ y x := fun y x => div_nonneg (hφ0 y x) (hsum x).le
  set L := ∑ y ∈ t, ‖y‖ with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun y _ => norm_nonneg y
  choose p hp hpψ using fun y => weier_scalar hK hr (ψ y) (show 0 < ε / (2 * (L+1)) by positivity)
  refine ⟨fun z => ∑ y ∈ t, p y z • y, ?_, ?_, ?_⟩
  · exact Differentiable.fun_sum fun y _ => (hp y).smul_const y
  · intro x hx
    have e : (∑ y ∈ t, p y x • y) - f x = ∑ y ∈ t, (p y x - ψ y ⟨x, hx⟩) • y +
        ∑ y ∈ t, ((ψ y ⟨x, hx⟩ : ℝ) : ℂ) • (y - f x) := by
      simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [← Complex.ofReal_sum, hψs]; simp
    rw [e]
    have h1 : ‖∑ y ∈ t, (p y x - ψ y ⟨x, hx⟩) • y‖ ≤ ε/2 := by
      calc _ ≤ ∑ y ∈ t, ε / (2 * (L+1)) * ‖y‖ := by
            refine norm_sum_le_of_le _ fun y _ => ?_
            rw [norm_smul]; gcongr; exact hpψ y ⟨x, hx⟩
        _ = ε / (2 * (L+1)) * L := by rw [← Finset.mul_sum]
        _ ≤ ε / (2 * (L+1)) * (L+1) := by gcongr; linarith
        _ = ε/2 := by field_simp
    have h2 : ‖∑ y ∈ t, ((ψ y ⟨x, hx⟩ : ℝ) : ℂ) • (y - f x)‖ ≤ ε/2 := by
      calc _ ≤ ∑ y ∈ t, ψ y ⟨x, hx⟩ * (ε/2) := by
            refine norm_sum_le_of_le _ fun y _ => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hψ0 _ _)]
            by_cases h : φ y ⟨x, hx⟩ = 0
            · simp [hψ, h]
            · refine mul_le_mul_of_nonneg_left ?_ (hψ0 _ _)
              have : 0 < φ y ⟨x, hx⟩ := lt_of_le_of_ne (hφ0 _ _) (Ne.symm h)
              rcases lt_max_iff.1 this with h | h
              · exact absurd h (lt_irrefl _)
              · rw [norm_sub_rev]; simp only [] at h; linarith
        _ = ε/2 := by rw [← Finset.sum_mul, hψs, one_mul]
    exact (norm_add_le _ _).trans (by linarith)
  · intro S hS z
    refine S.sum_mem fun y hy => S.smul_mem _ ?_
    obtain ⟨x, hx, rfl⟩ := htK y hy
    exact hS x hx

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- the projector onto the infinitesimal stabiliser of `Z` -/
noncomputable def Prj (T : AInv A) (Z c : A) : A := (1 - Z * T.t Z) * c * (1 - Z * T.t Z)

theorem Prj_mem_Lie {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Z c : A}
    (h : ∀ b ∈ J, Prj T Z b ∈ J) (hc : c ∈ Lie T J) : Prj T Z c ∈ Lie T J := by
  refine ⟨h c hc.1, ?_⟩
  unfold Prj
  simp only [T.mul', map_sub, T.one', T.inv', hc.2]
  noncomm_ring

theorem Prj_mul {T : AInv A} {Z c : A} (hZ : Z * T.t Z * Z = Z) : Prj T Z c * Z = 0 := by
  unfold Prj
  have h : (1 - Z * T.t Z) * Z = 0 := by rw [sub_mul, one_mul, hZ, sub_self]
  rw [mul_assoc, h, mul_zero]

theorem Prj_eq {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Z c : A} (hc : c ∈ Lie T J)
    (hZ : c * Z = 0) : Prj T Z c = c := by
  have h1 : T.t Z * c = 0 := by
    have : T.t (c * Z) = 0 := by rw [hZ, map_zero]
    rw [T.mul', hc.2, mul_neg, neg_eq_zero] at this; exact this
  unfold Prj
  rw [sub_mul, one_mul, mul_assoc Z, h1, mul_zero, sub_zero, mul_sub, mul_one, ← mul_assoc, hZ,
    zero_mul, sub_zero]

/-- linear kernel lemma -/
theorem lin_kernel {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Ω : Set (Fin k → ℂ)}
    {Z : (Fin k → ℂ) → A} (hZd : DifferentiableOn ℂ Z Ω)
    (hZ : ∀ z ∈ Ω, qf z = 1 → Z z * T.t (Z z) * Z z = Z z)
    (hPr : ∀ z ∈ Ω, ∀ b ∈ J, Prj T (Z z) b ∈ J)
    {K : Set (Fin k → ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hr : ∀ x ∈ K, ∀ i, (x i).im = 0)
    {b : (Fin k → ℂ) → A} (hb : ContinuousOn b K) (hbL : ∀ x ∈ K, b x ∈ Lie T J)
    (hbZ : ∀ x ∈ K, qf x = 1 → b x * Z x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : (Fin k → ℂ) → A, DifferentiableOn ℂ β Ω ∧ (∀ z ∈ Ω, β z ∈ Lie T J) ∧
      (∀ z ∈ Ω, qf z = 1 → β z * Z z = 0) ∧ ∀ x ∈ K, ‖β x - b x‖ ≤ ε := by
  have hZc : ContinuousOn Z K := hZd.continuousOn.mono hKΩ
  have hqc : Continuous (qf : (Fin k → ℂ) → ℂ) := differentiable_qf.continuous
  have hEc : ContinuousOn (fun x => 1 - Z x * T.t (Z x)) K :=
    continuousOn_const.sub (hZc.mul (T.t.continuous.comp_continuousOn hZc))
  have hPc : ContinuousOn (fun x => Prj T (Z x) (b x)) K := (hEc.mul hb).mul hEc
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hEc
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hqc.sub (continuous_const (y := (1:ℂ)))).continuousOn
  set u : (Fin k → ℂ) → A := fun x => b x - Prj T (Z x) (b x) with hu
  have huc : ContinuousOn u K := hb.sub hPc
  have huL : ∀ x ∈ K, u x ∈ Lie T J := fun x hx =>
    (Lie T J).sub_mem (hbL x hx) (Prj_mem_Lie (hPr x (hKΩ hx)) (hbL x hx))
  have hu0 : ∀ x ∈ K, qf x = 1 → u x = 0 := fun x hx hq => by
    simp only [hu, Prj_eq (hbL x hx) (hbZ x hx hq), sub_self]
  obtain ⟨M3, hM3⟩ := hK.exists_bound_of_continuousOn huc
  -- approximate division
  have hdiv : ∃ s > 0, ∀ x ∈ K, s / (‖qf x - 1‖^2 + s) * ‖u x‖ ≤ ε/3 := by
    set K1 := {x ∈ K | ε/3 ≤ ‖u x‖} with hK1
    have hK1c : IsCompact K1 := by
      have : K1 = K ∩ u ⁻¹' {a | ε/3 ≤ ‖a‖} := rfl
      rw [this]
      exact hK.of_isClosed_subset (huc.preimage_isClosed_of_isClosed hK.isClosed
        (isClosed_le continuous_const continuous_norm)) inter_subset_left
    have hc : ∃ c > 0, ∀ x ∈ K1, c ≤ ‖qf x - 1‖^2 := by
      rcases K1.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact absurd hx (notMem_empty _)⟩
      · obtain ⟨x0, hx0, hmin⟩ := hK1c.exists_isMinOn h
          (show ContinuousOn (fun x => ‖qf x - 1‖^2) K1 from
            ((hqc.sub continuous_const).norm.pow 2).continuousOn)
        refine ⟨‖qf x0 - 1‖^2, ?_, fun x hx => hmin hx⟩
        have : qf x0 - 1 ≠ 0 := fun h => by
          have h1 := hx0.2
          rw [hu0 x0 hx0.1 (sub_eq_zero.1 h), norm_zero] at h1; linarith
        positivity
    obtain ⟨c, hc, hcK⟩ := hc
    refine ⟨c * (ε/3) / (|M3| + 1), by positivity, fun x hx => ?_⟩
    set s := c * (ε/3) / (|M3| + 1) with hs
    have hs0 : 0 < s := by positivity
    by_cases h : ε/3 ≤ ‖u x‖
    · have h1 := hcK x ⟨hx, h⟩
      have h2 : ‖u x‖ ≤ |M3| + 1 := by have := hM3 x hx; have := le_abs_self M3; linarith
      calc _ ≤ s / c * (|M3| + 1) := by gcongr; linarith
        _ = ε/3 := by rw [hs]; field_simp
    · push_neg at h
      calc _ ≤ 1 * ‖u x‖ := by
            gcongr
            rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ‖qf x - 1‖]
        _ ≤ _ := by linarith
  obtain ⟨s, hs, hsK⟩ := hdiv
  have hden : ∀ x : Fin k → ℂ, ((‖qf x - 1‖^2 + s : ℝ) : ℂ) ≠ 0 := fun x => by
    rw [Complex.ofReal_ne_zero]; positivity
  set w : (Fin k → ℂ) → A := fun x =>
    (((‖qf x - 1‖^2 + s : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (qf x - 1)) • u x with hw
  have hwc : ContinuousOn w K := by
    refine ContinuousOn.smul (Continuous.continuousOn ?_) huc
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) hden) ?_
    exact Complex.continuous_conj.comp (hqc.sub continuous_const)
  have hwL : ∀ x ∈ K, w x ∈ Lie T J := fun x hx => (Lie T J).smul_mem _ (huL x hx)
  have hwu : ∀ x ∈ K, ‖(qf x - 1) • w x - u x‖ ≤ ε/3 := by
    intro x hx
    refine le_trans (le_of_eq ?_) (hsK x hx)
    have e1 : (qf x - 1) * (((‖qf x - 1‖^2 + s : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (qf x - 1)) - 1 =
        ((-(s / (‖qf x - 1‖^2 + s)) : ℝ) : ℂ) := by
      have h1 : (qf x - 1) * (starRingEnd ℂ) (qf x - 1) = ((‖qf x - 1‖^2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_left_comm, h1]
      have := hden x
      push_cast at this ⊢
      field_simp; ring
    have e2 : (qf x - 1) • w x - u x = ((-(s / (‖qf x - 1‖^2 + s)) : ℝ) : ℂ) • u x := by
      have e3 : ∀ a : ℂ, (a - 1) • u x = a • u x - u x := fun a => by rw [sub_smul, one_smul]
      rw [← e1, e3 (_ * _), mul_smul]
    rw [e2, norm_smul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  obtain ⟨P1, hP1d, hP1, hP1S⟩ := weier hK hr hb (show 0 < ε / (3 * (|M1| + 1)^2) by positivity)
  obtain ⟨P2, hP2d, hP2, hP2S⟩ := weier hK hr hwc (show 0 < ε / (3 * (|M2| + 1)) by positivity)
  refine ⟨fun z => Prj T (Z z) (P1 z) + (qf z - 1) • P2 z, ?_, ?_, ?_, ?_⟩
  · have hE : DifferentiableOn ℂ (fun z => 1 - Z z * T.t (Z z)) Ω :=
      (differentiableOn_const _).sub (hZd.mul (T.t.differentiable.comp_differentiableOn hZd))
    exact ((hE.mul hP1d.differentiableOn).mul hE).add
      (((differentiable_qf.sub (differentiable_const _)).smul hP2d).differentiableOn)
  · intro z hz
    exact (Lie T J).add_mem (Prj_mem_Lie (hPr z hz) (hP1S _ hbL z)) ((Lie T J).smul_mem _ (hP2S _ hwL z))
  · intro z hz hq
    rw [add_mul, Prj_mul (hZ z hz hq), hq, sub_self, zero_smul, zero_mul, add_zero]
  · intro x hx
    have e : Prj T (Z x) (P1 x) + (qf x - 1) • P2 x - b x =
        Prj T (Z x) (P1 x - b x) + (qf x - 1) • (P2 x - w x) + ((qf x - 1) • w x - u x) := by
      simp only [hu, Prj, smul_sub]; noncomm_ring
    have h1 : ‖1 - Z x * T.t (Z x)‖ ≤ |M1| + 1 := by
      have := hM1 x hx; have := le_abs_self M1; linarith
    have h2 : ‖qf x - 1‖ ≤ |M2| + 1 := by
      have h3 := hM2 x hx; have := le_abs_self M2; simp only [Pi.sub_apply] at h3; linarith
    have a1 : ‖Prj T (Z x) (P1 x - b x)‖ ≤ ε/3 := by
      calc _ ≤ (|M1|+1) * (ε / (3 * (|M1| + 1)^2)) * (|M1| + 1) := by
            unfold Prj
            refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
              (mul_le_mul h1 (hP1 x hx) (norm_nonneg _) (by positivity))) h1 (norm_nonneg _) (by positivity))
        _ = ε/3 := by field_simp
    have a2 : ‖(qf x - 1) • (P2 x - w x)‖ ≤ ε/3 := by
      calc _ ≤ (|M2|+1) * (ε / (3 * (|M2| + 1))) := by
            rw [norm_smul]; exact mul_le_mul h2 (hP2 x hx) (norm_nonneg _) (by positivity)
        _ = ε/3 := by field_simp
    have a3 := hwu x hx
    simp only []
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (Prj T (Z x) (P1 x - b x)) ((qf x - 1) • (P2 x - w x))
    linarith

end Weier
end Oka

end P8

section P9

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section Kern
variable {k : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- paths in `J` starting at `0` -/
abbrev Jc (J : NonUnitalSubalgebra ℂ A) : NonUnitalSubalgebra ℂ C(unitInterval, A) := JX J unitInterval {0}

/-- group valued paths starting at `1` -/
abbrev Gc (T : AInv A) (J : NonUnitalSubalgebra ℂ A) : Set C(unitInterval, A) := Grp (T.cm unitInterval) (Jc J)

noncomputable def cstL : A →L[ℂ] C(unitInterval, A) :=
  LinearMap.mkContinuous
    { toFun := cst
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl } 1 fun h => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun x => le_rfl

theorem cstL_apply (a : A) : cstL a = cst a := rfl

theorem conj_mem_Grp {T : AInv A} {J J1 : NonUnitalSubalgebra ℂ A} {u h : A} (hu : u ∈ Grp T J1)
    (hc : ∀ b ∈ J, u * b * T.t u ∈ J) (hh : h ∈ Grp T J) : u * h * T.t u ∈ Grp T J := by
  have e1 := hu.1; have e2 := hu.2.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [T.mul', T.inv']
    calc _ = u * (T.t h * (T.t u * u) * h) * T.t u := by noncomm_ring
      _ = 1 := by rw [e1, mul_one, hh.1, mul_one, e2]
  · simp only [T.mul', T.inv']
    calc _ = u * (h * (T.t u * u) * T.t h) * T.t u := by noncomm_ring
      _ = 1 := by rw [e1, mul_one, hh.2.1, mul_one, e2]
  · have : u * h * T.t u - 1 = u * (h - 1) * T.t u := by
      rw [mul_sub, sub_mul, mul_one, e2]
    rw [this]; exact hc _ hh.2.2

variable [CompleteSpace A]

/-- kernel lemma: approximation of continuous sections of the stabiliser by holomorphic ones -/
theorem kernel_approx {T : AInv A} {J : NonUnitalSubalgebra ℂ A} (hJ : IsClosed (J : Set A))
    (hT : ∀ b ∈ J, T.t b ∈ J) {Ω : Set (Fin k → ℂ)}
    {Z : (Fin k → ℂ) → A} (hZd : DifferentiableOn ℂ Z Ω)
    (hZ : ∀ z ∈ Ω, qf z = 1 → Z z * T.t (Z z) * Z z = Z z)
    (hPr : ∀ z ∈ Ω, ∀ b ∈ J, Prj T (Z z) b ∈ J)
    {K : Set (Fin k → ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hr : ∀ x ∈ K, ∀ i, (x i).im = 0)
    {h : (Fin k → ℂ) → C(unitInterval, A)} (hh : ContinuousOn h K) (hG : ∀ x ∈ K, h x ∈ Gc T J)
    (hhZ : ∀ x ∈ K, qf x = 1 → h x * cst (Z x) = cst (Z x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : (Fin k → ℂ) → C(unitInterval, A), DifferentiableOn ℂ H Ω ∧ (∀ z ∈ Ω, H z ∈ Gc T J) ∧
      (∀ z ∈ Ω, qf z = 1 → H z * cst (Z z) = cst (Z z)) ∧ ∀ x ∈ K, ‖H x - h x‖ ≤ ε := by
  have hJc : IsClosed (Jc J : Set C(unitInterval, A)) := isClosed_JX hJ _ _
  obtain ⟨m, hm, hfine⟩ := exists_fine (T := T) (J := J) (hK.image_of_continuousOn hh)
    (by rintro _ ⟨x, hx, rfl⟩; exact hG x hx) (show (0:ℝ) < 1/4 by norm_num)
  have hs : ∀ x ∈ K, ∀ j, ‖1 - incr T m j (h x)‖ ≤ 1/4 := fun x hx j => hfine _ (mem_image_of_mem _ hx) j
  obtain ⟨δ, hδ, hap⟩ := pexp_approx (A := C(unitInterval, A)) m 1 hε
  have hex : ∀ j, ∃ β : (Fin k → ℂ) → C(unitInterval, A), DifferentiableOn ℂ β Ω ∧
      (∀ z ∈ Ω, β z ∈ Lie (T.cm unitInterval) (Jc J)) ∧ (∀ z ∈ Ω, qf z = 1 → β z * cst (Z z) = 0) ∧
      ∀ x ∈ K, ‖β x - lg (incr T m j (h x))‖ ≤ δ := by
    intro j
    have hZc' : DifferentiableOn ℂ (fun z => cst (Z z)) Ω :=
      (cstL (A := A)).differentiable.comp_differentiableOn hZd
    refine lin_kernel (T := T.cm unitInterval) (J := Jc J) (Z := fun z => cst (Z z)) hZc' ?_ ?_ hK hKΩ hr ?_ ?_ ?_ hδ
    · intro z hz hq
      ext s; exact hZ z hz hq
    · intro z hz b hb
      refine ⟨fun x hx => ?_, fun x => hPr z hz _ (hb.2 x)⟩
      change Prj T (Z z) (b x) = 0
      rw [hb.1 x hx]; simp [Prj]
    · exact continuousOn_lg ((continuous_incr T m j).comp_continuousOn hh) (by norm_num) fun x hx => hs x hx j
    · intro x hx
      exact lg_mem_Lie hJc (incr_mem_Grp hT (hG x hx) m j) (hs x hx j)
    · intro x hx hq
      exact lg_incr_mul (hG x hx) (hhZ x hx hq) ((hs x hx j).trans_lt (by norm_num))
  choose β hβd hβL hβZ hβ using hex
  refine ⟨fun z => pexp (fun j => β j z) m, pexp_differentiableOn m fun j _ => hβd j,
    fun z hz => pexp_mem_Grp hJc m fun j _ => hβL j z hz,
    fun z hz hq => pexp_mul_eq m fun j _ => hβZ j z hz hq, fun x hx => ?_⟩
  have h1 := hap (fun j => lg (incr T m j (h x))) (fun j => β j x)
    (fun j _ => (norm_lg_le ((hs x hx j).trans (by norm_num))).trans (by linarith [hs x hx j]))
    (fun j _ => hβ j x hx)
  rwa [pexp_incr (hG x hx) hm fun j _ => (hs x hx j).trans_lt (by norm_num)] at h1

theorem update_self_of_qf {z : Fin (k+2) → ℂ} {P : (Fin (k+2) → ℂ) → Prop}
    (h : ∀ t : ℂ, t^2 = pp z → P (Function.update z 1 t)) (hq : qf z = 1) : P z := by
  have := h (z 1) (sq_of_qf hq)
  rwa [Function.update_eq_self] at this

/-- a path of group elements on the quadric extends to the ambient domain -/
theorem lift_path {T : AInv A} {J : NonUnitalSubalgebra ℂ A} (hJ : IsClosed (J : Set A))
    (hT : ∀ b ∈ J, T.t b ∈ J) {Ω U C : Set (Fin (k+2) → ℂ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hC : IsCompact C) (hCU : C ⊆ U) {φ : (Fin (k+2) → ℂ) → C(unitInterval, A)}
    (hφ : DifferentiableOn ℂ φ U) (hφC : ∀ z ∈ C, φ z ∈ Gc T J)
    (hmem : ∀ z ∈ Ω, ∀ t : ℂ, t^2 = pp z → Function.update z 1 t ∈ C) :
    ∃ Φ : (Fin (k+2) → ℂ) → C(unitInterval, A), DifferentiableOn ℂ Φ Ω ∧ (∀ z ∈ Ω, Φ z ∈ Gc T J) ∧
      ∀ z ∈ Ω, qf z = 1 → Φ z = φ z := by
  have hJc : IsClosed (Jc J : Set C(unitInterval, A)) := isClosed_JX hJ _ _
  obtain ⟨m, hm, hfine⟩ := exists_fine (T := T) (J := J)
    (hC.image_of_continuousOn (hφ.continuousOn.mono hCU))
    (by rintro _ ⟨x, hx, rfl⟩; exact hφC x hx) (show (0:ℝ) < 1/4 by norm_num)
  have hs : ∀ x ∈ C, ∀ j, ‖1 - incr T m j (φ x)‖ ≤ 1/4 := fun x hx j => hfine _ (mem_image_of_mem _ hx) j
  have hex : ∀ j, ∃ β : (Fin (k+2) → ℂ) → C(unitInterval, A), DifferentiableOn ℂ β Ω ∧
      (∀ z ∈ Ω, qf z = 1 → β z = lg (incr T m j (φ z))) ∧ ∀ z ∈ Ω, β z ∈ Lie (T.cm unitInterval) (Jc J) := by
    intro j
    have hc : ContinuousOn (fun z => ‖1 - incr T m j (φ z)‖) U :=
      (continuousOn_const.sub ((continuous_incr T m j).comp_continuousOn hφ.continuousOn)).norm
    have hU' : IsOpen (U ∩ (fun z => ‖1 - incr T m j (φ z)‖) ⁻¹' Iio 1) :=
      hc.isOpen_inter_preimage hU isOpen_Iio
    refine lin_ext hΩ hU' (differentiableOn_lg hU' ((differentiableOn_incr T hφ m j).mono
      inter_subset_left) fun z hz => hz.2) ?_ (isClosed_Lie hJc) ?_
    · intro z hz t ht
      have h1 := hmem z hz t ht
      exact ⟨hCU h1, (hs _ h1 j).trans_lt (by norm_num)⟩
    · intro z hz t ht
      have h1 := hmem z hz t ht
      exact lg_mem_Lie hJc (incr_mem_Grp hT (hφC _ h1) m j) (hs _ h1 j)
  choose β hβd hβ hβL using hex
  refine ⟨fun z => pexp (fun j => β j z) m, pexp_differentiableOn m fun j _ => hβd j,
    fun z hz => pexp_mem_Grp hJc m fun j _ => hβL j z hz, fun z hz hq => ?_⟩
  have h1 : z ∈ C := update_self_of_qf (P := fun z => z ∈ C) (hmem z hz) hq
  have h2 : (fun j => β j z) = fun j => lg (incr T m j (φ z)) := funext fun j => hβ j z hz hq
  simp only [h2]
  exact pexp_incr (hφC z h1) hm fun j _ => (hs z h1 j).trans_lt (by norm_num)

/-- one sided solution: `X (U Z0) = φ (U Z0)` on the quadric and `X ≈ W0` on `K` -/
theorem one_side {T : AInv A} {J J1 : NonUnitalSubalgebra ℂ A} (hJ : IsClosed (J : Set A))
    (hT : ∀ b ∈ J, T.t b ∈ J) {Ω U C : Set (Fin (k+2) → ℂ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hC : IsCompact C) (hCU : C ⊆ U) {φ : (Fin (k+2) → ℂ) → C(unitInterval, A)}
    (hφ : DifferentiableOn ℂ φ U) (hφC : ∀ z ∈ C, φ z ∈ Gc T J)
    (hmem : ∀ z ∈ Ω, ∀ t : ℂ, t^2 = pp z → Function.update z 1 t ∈ C)
    {u : (Fin (k+2) → ℂ) → C(unitInterval, A)} (hu : DifferentiableOn ℂ u Ω) (huG : ∀ z ∈ Ω, u z ∈ Gc T J1)
    (hc1 : ∀ z ∈ Ω, ∀ s, ∀ b ∈ J, u z s * b * T.t (u z s) ∈ J)
    (hc2 : ∀ z ∈ Ω, ∀ s, ∀ b ∈ J, T.t (u z s) * b * u z s ∈ J)
    (hT1 : ∀ b ∈ J1, T.t b ∈ J1)
    {Z0 : A} (hZ0 : Z0 * T.t Z0 * Z0 = Z0) (hPr : ∀ b ∈ J, Prj T Z0 b ∈ J)
    {K : Set (Fin (k+2) → ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hr : ∀ x ∈ K, ∀ i, (x i).im = 0)
    {W0 : (Fin (k+2) → ℂ) → C(unitInterval, A)} (hW : ContinuousOn W0 K) (hWG : ∀ x ∈ K, W0 x ∈ Gc T J)
    (hWZ : ∀ x ∈ K, qf x = 1 → W0 x * (u x * cst Z0) = φ x * (u x * cst Z0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : (Fin (k+2) → ℂ) → C(unitInterval, A), DifferentiableOn ℂ X Ω ∧ (∀ z ∈ Ω, X z ∈ Gc T J) ∧
      (∀ z ∈ Ω, qf z = 1 → X z * (u z * cst Z0) = φ z * (u z * cst Z0)) ∧
      ∀ x ∈ K, ‖X x - W0 x‖ ≤ ε := by
  obtain ⟨Φ, hΦd, hΦG, hΦ⟩ := lift_path hJ hT hΩ hU hC hCU hφ hφC hmem
  set τ := (T.cm unitInterval).t with hτ
  have hTc := stable_JX hT unitInterval {0}
  have hT1c := stable_JX hT1 unitInterval {0}
  have hconj1 : ∀ z ∈ Ω, ∀ b ∈ Jc J, u z * b * τ (u z) ∈ Jc J := fun z hz b hb =>
    ⟨fun x hx => by change u z x * b x * _ = 0; rw [hb.1 x hx]; simp, fun s => hc1 z hz s _ (hb.2 s)⟩
  have hconj2 : ∀ z ∈ Ω, ∀ b ∈ Jc J, τ (u z) * b * τ (τ (u z)) ∈ Jc J := fun z hz b hb =>
    ⟨fun x hx => by change _ * b x * _ = 0; rw [hb.1 x hx]; simp, fun s => by
      rw [hτ, AInv.inv']; exact hc2 z hz s _ (hb.2 s)⟩
  have hΦc := hΦd.continuousOn.mono hKΩ
  have huc := hu.continuousOn.mono hKΩ
  have hτc : Continuous τ := τ.continuous
  set N : (Fin (k+2) → ℂ) → C(unitInterval, A) := fun x => τ (u x) * (τ (Φ x) * W0 x) * u x with hN
  have hNc : ContinuousOn N K :=
    ((hτc.comp_continuousOn huc).mul ((hτc.comp_continuousOn hΦc).mul hW)).mul huc
  have hNG : ∀ x ∈ K, N x ∈ Gc T J := by
    intro x hx
    have h1 := conj_mem_Grp (inv_mem_Grp hT1c (huG x (hKΩ hx))) (hconj2 x (hKΩ hx))
      (mul_mem_Grp (inv_mem_Grp hTc (hΦG x (hKΩ hx))) (hWG x hx))
    rwa [AInv.inv'] at h1
  have hNZ : ∀ x ∈ K, qf x = 1 → N x * cst Z0 = cst Z0 := by
    intro x hx hq
    have e1 := hWZ x hx hq
    rw [← hΦ x (hKΩ hx) hq] at e1
    calc N x * cst Z0 = τ (u x) * (τ (Φ x) * (W0 x * (u x * cst Z0))) := by
          simp only [hN, mul_assoc]
      _ = τ (u x) * ((τ (Φ x) * Φ x) * (u x * cst Z0)) := by rw [e1, mul_assoc]
      _ = (τ (u x) * u x) * cst Z0 := by rw [(hΦG x (hKΩ hx)).1, one_mul, mul_assoc]
      _ = _ := by rw [(huG x (hKΩ hx)).1, one_mul]
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hΦc
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn huc
  obtain ⟨H, hHd, hHG, hHZ, hH⟩ := kernel_approx hJ hT (Z := fun _ => Z0) (Ω := Ω)
    (differentiableOn_const _) (fun _ _ _ => hZ0) (fun _ _ => hPr) hK hKΩ hr hNc hNG hNZ
    (show 0 < ε / ((|M1|+1) * (|M2|+1)^2) by positivity)
  refine ⟨fun z => Φ z * (u z * H z * τ (u z)), ?_, ?_, ?_, ?_⟩
  · exact hΦd.mul ((hu.mul hHd).mul (τ.differentiable.comp_differentiableOn hu))
  · exact fun z hz => mul_mem_Grp (hΦG z hz) (conj_mem_Grp (huG z hz) (hconj1 z hz) (hHG z hz))
  · intro z hz hq
    calc _ = Φ z * (u z * (H z * ((τ (u z) * u z) * cst Z0))) := by simp only [mul_assoc]
      _ = _ := by rw [(huG z hz).1, one_mul, hHZ z hz hq, hΦ z hz hq]
  · intro x hx
    have g1 := huG x (hKΩ hx); have g2 := hΦG x (hKΩ hx)
    have e : Φ x * (u x * H x * τ (u x)) - W0 x = Φ x * (u x * (H x - N x) * τ (u x)) := by
      have : Φ x * (u x * N x * τ (u x)) = W0 x := by
        calc _ = Φ x * ((u x * τ (u x)) * (τ (Φ x) * W0 x) * (u x * τ (u x))) := by
              simp only [hN, mul_assoc]
          _ = _ := by rw [g1.2.1, one_mul, mul_one, ← mul_assoc, g2.2.1, one_mul]
      calc _ = Φ x * (u x * H x * τ (u x)) - Φ x * (u x * N x * τ (u x)) := by rw [this]
        _ = _ := by simp only [mul_sub, sub_mul]
    simp only []
    rw [e]
    have a1 : ‖Φ x‖ ≤ |M1| + 1 := by have := hM1 x hx; have := le_abs_self M1; linarith
    have a2 : ‖u x‖ ≤ |M2| + 1 := by have := hM2 x hx; have := le_abs_self M2; linarith
    have a3 : ‖τ (u x)‖ ≤ |M2| + 1 := by rw [hτ, AInv.norm']; exact a2
    calc _ ≤ (|M1|+1) * ((|M2|+1) * (ε / ((|M1|+1) * (|M2|+1)^2)) * (|M2|+1)) := by
          refine (norm_mul_le _ _).trans (mul_le_mul a1 ((norm_mul_le _ _).trans
            (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul a2 (hH x hx) (norm_nonneg _) (by positivity)))
            a3 (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
      _ = ε := by field_simp

end Kern
end Oka

end P9

section PA

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka

theorem dep_choice {X : Type*} (P : ℕ → X → Prop) (R : ℕ → X → X → Prop) (x0 : X) (h0 : P 0 x0)
    (hs : ∀ n x, P n x → ∃ y, P (n+1) y ∧ R n x y) :
    ∃ s : ℕ → X, s 0 = x0 ∧ ∀ n, P n (s n) ∧ R n (s n) (s (n+1)) := by
  classical
  choose! f hf hR using hs
  let s : ℕ → X := fun n => Nat.rec x0 (fun n x => f n x) n
  have h : ∀ n, P n (s n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact hf n _ ih
  exact ⟨s, rfl, fun n => ⟨h n, hR n _ (h n)⟩⟩

theorem geom_limit {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {G : ℕ → α → E} {S : Set α}
    {B r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (h : ∀ n, ∀ z ∈ S, ‖G (n+1) z - G n z‖ ≤ B * r ^ n) :
    ∃ g : α → E, TendstoUniformlyOn G g atTop S ∧ ∀ z ∈ S, ∀ n, ‖G n z - g z‖ ≤ B * r ^ n / (1 - r) := by
  classical
  have h1 : ∀ z ∈ S, ∃ y, Tendsto (fun n => G n z) atTop (𝓝 y) := fun z hz =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r B hr fun n => by
      rw [dist_comm, dist_eq_norm]; exact h n z hz)
  choose! g hg using h1
  have h2 : ∀ z ∈ S, ∀ n, ‖G n z - g z‖ ≤ B * r ^ n / (1 - r) := fun z hz n => by
    rw [← dist_eq_norm]
    exact dist_le_of_le_geometric_of_tendsto r B hr (fun n => by
      rw [dist_comm, dist_eq_norm]; exact h n z hz) (hg z hz) n
  refine ⟨g, ?_, h2⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h3 : Tendsto (fun n => B * r ^ n / (1 - r)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul B).div_const (1 - r)
    simpa using this
  filter_upwards [h3.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm, dist_eq_norm]; exact (h2 z hz n).trans_lt hn

section Cls
variable {k : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- infinitesimal class -/
structure LC (T : AInv A) (J : NonUnitalSubalgebra ℂ A) (Z : (Fin k → ℂ) → A) (Ω : Set (Fin k → ℂ))
    (b : (Fin k → ℂ) → A) : Prop where
  d : DifferentiableOn ℂ b Ω
  m : ∀ z ∈ Ω, b z ∈ Lie T J
  z : ∀ z ∈ Ω, qf z = 1 → b z * Z z = 0

/-- group class -/
structure GC (T : AInv A) (J : NonUnitalSubalgebra ℂ A) (Z : (Fin k → ℂ) → A) (Ω : Set (Fin k → ℂ))
    (h : (Fin k → ℂ) → A) : Prop where
  d : DifferentiableOn ℂ h Ω
  m : ∀ z ∈ Ω, h z ∈ Grp T J
  z : ∀ z ∈ Ω, qf z = 1 → h z * Z z = Z z

variable {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Z : (Fin k → ℂ) → A} {Ω Ω' : Set (Fin k → ℂ)}
  {b h g : (Fin k → ℂ) → A}

theorem LC.mono (hb : LC T J Z Ω b) (hs : Ω' ⊆ Ω) : LC T J Z Ω' b :=
  ⟨hb.d.mono hs, fun z hz => hb.m z (hs hz), fun z hz => hb.z z (hs hz)⟩
theorem GC.mono (hb : GC T J Z Ω h) (hs : Ω' ⊆ Ω) : GC T J Z Ω' h :=
  ⟨hb.d.mono hs, fun z hz => hb.m z (hs hz), fun z hz => hb.z z (hs hz)⟩
theorem LC.neg (hb : LC T J Z Ω b) : LC T J Z Ω fun z => - b z :=
  ⟨hb.d.neg, fun z hz => (Lie T J).neg_mem (hb.m z hz), fun z hz hq => by rw [neg_mul, hb.z z hz hq, neg_zero]⟩
theorem GC.one : GC T J Z Ω fun _ => 1 :=
  ⟨differentiableOn_const _, fun _ _ => one_mem_Grp, fun _ _ _ => one_mul _⟩
theorem GC.mul (hh : GC T J Z Ω h) (hg : GC T J Z Ω g) : GC T J Z Ω fun z => h z * g z :=
  ⟨hh.d.mul hg.d, fun z hz => mul_mem_Grp (hh.m z hz) (hg.m z hz), fun z hz hq => by
    rw [mul_assoc, hg.z z hz hq, hh.z z hz hq]⟩
theorem GC.inv (hT : ∀ b ∈ J, T.t b ∈ J) (hh : GC T J Z Ω h) : GC T J Z Ω fun z => T.t (h z) :=
  ⟨T.t.differentiable.comp_differentiableOn hh.d, fun z hz => inv_mem_Grp hT (hh.m z hz), fun z hz hq => by
    nth_rewrite 1 [← hh.z z hz hq]
    rw [← mul_assoc, (hh.m z hz).1, one_mul]⟩
theorem GC.congr (hh : GC T J Z Ω h) (e : ∀ z ∈ Ω, g z = h z) : GC T J Z Ω g :=
  ⟨hh.d.congr e, fun z hz => by rw [e z hz]; exact hh.m z hz, fun z hz hq => by rw [e z hz]; exact hh.z z hz hq⟩

theorem GC.limit [CompleteSpace A] (hJ : IsClosed (J : Set A)) (hΩ : IsOpen Ω)
    {G : ℕ → (Fin k → ℂ) → A} (hG : ∀ n, GC T J Z Ω (G n)) (hl : TendstoUniformlyOn G g atTop Ω) :
    GC T J Z Ω g := by
  have ht : ∀ z ∈ Ω, Tendsto (fun n => G n z) atTop (𝓝 (g z)) := fun z hz => hl.tendsto_at hz
  refine ⟨differentiableOn_of_tendsto hΩ (fun n => (hG n).d) fun z hz => ⟨Ω, hΩ.mem_nhds hz, hl⟩,
    fun z hz => (isClosed_Grp hJ).mem_of_tendsto (ht z hz) (Eventually.of_forall fun n => (hG n).m z hz),
    fun z hz hq => ?_⟩
  refine tendsto_nhds_unique ((ht z hz).mul_const (Z z)) ?_
  simp only [(hG _).z z hz hq]; exact tendsto_const_nhds

variable [CompleteSpace A]

theorem LC.exp (hJ : IsClosed (J : Set A)) (hb : LC T J Z Ω b) :
    GC T J Z Ω fun z => NormedSpace.exp (b z) :=
  ⟨differentiable_exp.comp_differentiableOn hb.d, fun z hz => exp_mem_Grp hJ (hb.m z hz),
    fun z hz hq => exp_mul_eq (hb.z z hz hq)⟩

theorem GC.lg (hJ : IsClosed (J : Set A)) (hΩ : IsOpen Ω) (hh : GC T J Z Ω h)
    (hs : ∀ z ∈ Ω, ‖1 - h z‖ ≤ 1/4) : LC T J Z Ω fun z => lg (h z) :=
  ⟨differentiableOn_lg hΩ hh.d fun z hz => (hs z hz).trans_lt (by norm_num),
    fun z hz => lg_mem_Lie hJ (hh.m z hz) (hs z hz),
    fun z hz hq => lg_mul_eq_zero ((hs z hz).trans_lt (by norm_num)) (hh.z z hz hq)⟩

/-- the quadratic estimate of the Newton step -/
theorem newton_quad {u v : A} {μ : ℝ} (hu : ‖u‖ ≤ μ) (hv : ‖v‖ ≤ μ) (hμ : μ ≤ 1/2) :
    ‖NormedSpace.exp (-u) * NormedSpace.exp (u + v) * NormedSpace.exp (-v) - 1‖ ≤ 42 * μ^2 := by
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans hu
  have huv : ‖u + v‖ ≤ 2 * μ := (norm_add_le _ _).trans (by linarith)
  have hu' : ‖-u‖ ≤ μ := by rwa [norm_neg]
  have hv' : ‖-v‖ ≤ μ := by rwa [norm_neg]
  set X := NormedSpace.exp (-u) - 1 with hX
  set Y := NormedSpace.exp (u + v) - 1 with hY
  set W := NormedSpace.exp (-v) - 1 with hW
  have x1 : ‖X‖ ≤ 2 * μ := (norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have y1 : ‖Y‖ ≤ 4 * μ := (norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have w1 : ‖W‖ ≤ 2 * μ := (norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have x2 : ‖X - (-u)‖ ≤ μ^2 := (norm_exp_sub_one_sub_le (by linarith)).trans (by gcongr)
  have y2 : ‖Y - (u+v)‖ ≤ (2*μ)^2 := (norm_exp_sub_one_sub_le (by linarith)).trans (by gcongr)
  have w2 : ‖W - (-v)‖ ≤ μ^2 := (norm_exp_sub_one_sub_le (by linarith)).trans (by gcongr)
  have e : NormedSpace.exp (-u) * NormedSpace.exp (u + v) * NormedSpace.exp (-v) - 1 =
      (X - (-u)) + (Y - (u+v)) + (W - (-v)) + X * Y + X * W + Y * W + X * Y * W := by
    simp only [hX, hY, hW]; noncomm_ring
  have b1 : ‖X * Y‖ ≤ (2*μ)*(4*μ) := (norm_mul_le _ _).trans (by gcongr)
  have b2 : ‖X * W‖ ≤ (2*μ)*(2*μ) := (norm_mul_le _ _).trans (by gcongr)
  have b3 : ‖Y * W‖ ≤ (4*μ)*(2*μ) := (norm_mul_le _ _).trans (by gcongr)
  have b4 : ‖X * Y * W‖ ≤ (2*μ)*(4*μ)*(2*μ) := (norm_mul_le _ _).trans (by gcongr)
  rw [e]
  have t1 := norm_add_le ((X - (-u)) + (Y - (u+v)) + (W - (-v)) + X * Y + X * W + Y * W) (X * Y * W)
  have t2 := norm_add_le ((X - (-u)) + (Y - (u+v)) + (W - (-v)) + X * Y + X * W) (Y * W)
  have t3 := norm_add_le ((X - (-u)) + (Y - (u+v)) + (W - (-v)) + X * Y) (X * W)
  have t4 := norm_add_le ((X - (-u)) + (Y - (u+v)) + (W - (-v))) (X * Y)
  have t5 := norm_add_le ((X - (-u)) + (Y - (u+v))) (W - (-v))
  have t6 := norm_add_le (X - (-u)) (Y - (u+v))
  nlinarith [mul_nonneg (mul_nonneg hμ0 hμ0) (sub_nonneg.2 hμ)]

end Cls
end Oka

end PA

section PB

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka

section Newton
variable {k : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Z : (Fin k → ℂ) → A}

/-- linear splitting on a scale of domains -/
def Split (T : AInv A) (J : NonUnitalSubalgebra ℂ A) (Z : (Fin k → ℂ) → A)
    (Dp Dm D0 : ℝ → Set (Fin k → ℂ)) (C : ℝ) : Prop :=
  ∀ η' η : ℝ, 0 ≤ η' → η' < η → η ≤ 1 → ∀ (b : (Fin k → ℂ) → A) (M : ℝ), LC T J Z (D0 η) b →
    (∀ z ∈ D0 η, ‖b z‖ ≤ M) → ∃ u v : (Fin k → ℂ) → A, LC T J Z (Dp η') u ∧ LC T J Z (Dm η') v ∧
      (∀ z ∈ D0 η', b z = u z + v z) ∧ (∀ z ∈ Dp η', ‖u z‖ ≤ C / (η - η')^2 * M) ∧
      (∀ z ∈ Dm η', ‖v z‖ ≤ C / (η - η')^2 * M)

noncomputable def eta (n : ℕ) : ℝ := 1/2 + (1/2)^(n+1)

theorem newton (hJ : IsClosed (J : Set A)) (hT : ∀ b ∈ J, T.t b ∈ J)
    {Dp Dm D0 : ℝ → Set (Fin k → ℂ)} (hop : ∀ η, IsOpen (Dp η)) (hom : ∀ η, IsOpen (Dm η))
    (ho0 : ∀ η, IsOpen (D0 η)) (hmp : Monotone Dp) (hmm : Monotone Dm) (hm0 : Monotone D0)
    (h0p' : ∀ η, 0 ≤ η → D0 η ⊆ Dp η) (h0m' : ∀ η, 0 ≤ η → D0 η ⊆ Dm η) {C : ℝ} (hC : 1 ≤ C)
    (hs : Split T J Z Dp Dm D0 C) :
    ∃ ε > 0, ∀ c : (Fin k → ℂ) → A, GC T J Z (D0 1) c → (∀ z ∈ D0 1, ‖c z - 1‖ ≤ ε) →
      ∃ a β : (Fin k → ℂ) → A, GC T J Z (Dp (1/2)) a ∧ GC T J Z (Dm (1/2)) β ∧
        ∀ z ∈ D0 (1/2), c z = a z * β z := by
  have hC0 : 0 < C := by linarith
  set ε : ℝ := 1 / (4000000 * C^2) with hε
  have hε0 : 0 < ε := by positivity
  have hεC : 4000000 * C^2 * ε = 1 := by rw [hε]; field_simp
  have hCε : C * ε ≤ 1/4000000 := by
    have : C * (C * ε) = 1/4000000 := by linear_combination hεC / 4000000
    nlinarith [mul_pos hC0 hε0]
  have hε1 : ε ≤ 1/4000000 := by nlinarith
  refine ⟨ε, hε0, fun c hc hcε => ?_⟩
  set N := ‖(1:A)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have eta0 : eta 0 = 1 := by norm_num [eta]
  have etapos : ∀ n, 1/2 ≤ eta n := fun n => by unfold eta; have : (0:ℝ) < (1/2)^(n+1) := by positivity
                                                linarith
  have etale : ∀ n, eta n ≤ 1 := fun n => by
    unfold eta
    have : ((1/2:ℝ))^(n+1) ≤ (1/2)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have h0p : ∀ n, D0 (eta n) ⊆ Dp (eta n) := fun n => h0p' _ (by linarith [etapos n])
  have h0m : ∀ n, D0 (eta n) ⊆ Dm (eta n) := fun n => h0m' _ (by linarith [etapos n])
  have etagap : ∀ n, eta n - eta (n+1) = (1/2)^(n+2) := fun n => by unfold eta; ring
  let P : ℕ → ((Fin k → ℂ) → A) × ((Fin k → ℂ) → A) × ((Fin k → ℂ) → A) → Prop := fun n s =>
    GC T J Z (Dp (eta n)) s.1 ∧ GC T J Z (D0 (eta n)) s.2.1 ∧ GC T J Z (Dm (eta n)) s.2.2 ∧
    (∀ z ∈ D0 (eta n), c z = s.1 z * s.2.1 z * s.2.2 z) ∧
    (∀ z ∈ D0 (eta n), ‖s.2.1 z - 1‖ ≤ ε * (1/64)^n) ∧
    (∀ z ∈ Dp (eta n), ‖s.1 z‖ ≤ N * (2 - (1/2)^n)) ∧ (∀ z ∈ Dm (eta n), ‖s.2.2 z‖ ≤ N * (2 - (1/2)^n))
  let R : ℕ → ((Fin k → ℂ) → A) × ((Fin k → ℂ) → A) × ((Fin k → ℂ) → A) →
      ((Fin k → ℂ) → A) × ((Fin k → ℂ) → A) × ((Fin k → ℂ) → A) → Prop := fun n s s' =>
    (∀ z ∈ Dp (eta (n+1)), ‖s'.1 z - s.1 z‖ ≤ N * (1/2)^(n+1)) ∧
    (∀ z ∈ Dm (eta (n+1)), ‖s'.2.2 z - s.2.2 z‖ ≤ N * (1/2)^(n+1))
  have hstep : ∀ n s, P n s → ∃ s', P (n+1) s' ∧ R n s s' := by
    rintro n ⟨a, c', β⟩ ⟨ha, hc', hβ, hfac, hcn, han, hβn⟩
    simp only at ha hc' hβ hfac hcn han hβn
    have h64 : ((1/64:ℝ))^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h64' : (0:ℝ) < (1/64)^n := by positivity
    have hcs : ∀ z ∈ D0 (eta n), ‖1 - c' z‖ ≤ ε * (1/64)^n := fun z hz => by
      rw [norm_sub_rev]; exact hcn z hz
    have hεn : ε * (1/64)^n ≤ 1/4000000 := by nlinarith
    have hcq : ∀ z ∈ D0 (eta n), ‖1 - c' z‖ ≤ 1/4 := fun z hz => (hcs z hz).trans (by linarith)
    have hb := hc'.lg hJ (ho0 _) hcq
    have hle : eta (n+1) < eta n := by
      have := etagap n; have : (0:ℝ) < (1/2)^(n+2) := by positivity
      linarith
    obtain ⟨u, v, hu, hv, huv, hun, hvn⟩ := hs (eta (n+1)) (eta n) (by linarith [etapos (n+1)]) hle (etale n)
      _ (2 * (ε * (1/64)^n)) hb fun z hz => (norm_lg_le ((hcq z hz).trans (by norm_num))).trans (by
        have := hcs z hz; linarith)
    set μ : ℝ := 32 * (C * ε) * (1/16)^n with hμ
    have hμe : C / (eta n - eta (n+1))^2 * (2 * (ε * (1/64)^n)) = μ := by
      rw [etagap, hμ, ← pow_mul, show ((1/2:ℝ))^((n+2)*2) = (1/4)^n * (1/16) by
        rw [show (n+2)*2 = 2*n + 4 by ring, pow_add, pow_mul]; norm_num]
      rw [show ((1/64:ℝ))^n = (1/16)^n * (1/4)^n by rw [← mul_pow]; norm_num]
      have : ((1/4:ℝ))^n ≠ 0 := by positivity
      field_simp; ring
    rw [hμe] at hun hvn
    have h16 : ((1/16:ℝ))^n ≤ (1/2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h2 : ((1/2:ℝ))^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h160 : (0:ℝ) < (1/16)^n := by positivity
    have hμ1 : μ ≤ 1/8 * (1/2)^n := by
      rw [hμ]
      have : 32 * (C * ε) ≤ 1/8 := by linarith
      exact mul_le_mul this h16 h160.le (by norm_num)
    have hμ0 : 0 ≤ μ := by positivity
    have hμh : μ ≤ 1/2 := by linarith
    have hsub0 := hm0 hle.le
    have hsubp := hmp hle.le
    have hsubm := hmm hle.le
    have hexpu : ∀ w : A, ‖w‖ ≤ μ → ‖NormedSpace.exp w - 1‖ ≤ 1/4 * (1/2)^n := fun w hw =>
      (norm_exp_sub_one_le (by linarith)).trans (by linarith)
    have h2n : (0:ℝ) < (1/2)^n := by positivity
    have hstepN : N * (2 - (1/2)^n) * (1/4 * (1/2)^n) ≤ N * (1/2)^(n+1) := by
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      nlinarith
    have hNe : N * (2 - (1/2)^n) + N * (1/2)^(n+1) = N * (2 - (1/2)^(n+1)) := by ring
    have hN2 : 0 ≤ N * (2 - (1/2)^n) := mul_nonneg hN0 (by linarith)
    have hda : ∀ z ∈ Dp (eta (n+1)), ‖a z * NormedSpace.exp (u z) - a z‖ ≤ N * (1/2)^(n+1) := fun z hz => by
      rw [show a z * NormedSpace.exp (u z) - a z = a z * (NormedSpace.exp (u z) - 1) by noncomm_ring]
      exact ((norm_mul_le _ _).trans (mul_le_mul (han z (hsubp hz)) (hexpu _ (hun z hz))
        (norm_nonneg _) hN2)).trans hstepN
    have hdb : ∀ z ∈ Dm (eta (n+1)), ‖NormedSpace.exp (v z) * β z - β z‖ ≤ N * (1/2)^(n+1) := fun z hz => by
      rw [show NormedSpace.exp (v z) * β z - β z = (NormedSpace.exp (v z) - 1) * β z by noncomm_ring]
      refine ((norm_mul_le _ _).trans (mul_le_mul (hexpu _ (hvn z hz)) (hβn z (hsubm hz))
        (norm_nonneg _) (by positivity))).trans ?_
      rw [mul_comm]; exact hstepN
    refine ⟨⟨fun z => a z * NormedSpace.exp (u z), fun z => NormedSpace.exp (-u z) * c' z * NormedSpace.exp (-v z),
      fun z => NormedSpace.exp (v z) * β z⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hda, hdb⟩
    · exact (ha.mono hsubp).mul (hu.exp hJ)
    · exact (((hu.neg.exp hJ).mono (h0p _)).mul (hc'.mono hsub0)).mul ((hv.neg.exp hJ).mono (h0m _))
    · exact (hv.exp hJ).mul (hβ.mono hsubm)
    · intro z hz
      have e1 : ∀ w : A, NormedSpace.exp w * NormedSpace.exp (-w) = 1 := fun w => by
        rw [← banachExp_add_of_commute (Commute.neg_right (Commute.refl w))]; simp
      have e2 : ∀ w : A, NormedSpace.exp (-w) * NormedSpace.exp w = 1 := fun w => by
        rw [← banachExp_add_of_commute (Commute.neg_left (Commute.refl w))]; simp
      calc c z = a z * c' z * β z := hfac z (hsub0 hz)
        _ = a z * (NormedSpace.exp (u z) * NormedSpace.exp (-u z)) * c' z *
            (NormedSpace.exp (-v z) * NormedSpace.exp (v z)) * β z := by rw [e1, e2, mul_one, mul_one]
        _ = _ := by noncomm_ring
    · intro z hz
      have e : c' z = NormedSpace.exp (u z + v z) := by
        rw [← huv z hz, exp_lg ((hcq z (hsub0 hz)).trans_lt (by norm_num))]
      simp only [e]
      refine (newton_quad (hun z (h0p _ hz)) (hvn z (h0m _ hz)) hμh).trans ?_
      have h256 : ((1/16:ℝ))^n * (1/16)^n ≤ (1/64)^n := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have e4 : 42 * μ^2 = 42 * 1024 * (C^2 * ε) * ε * ((1/16)^n * (1/16)^n) := by rw [hμ]; ring
      have e5 : C^2 * ε = 1/4000000 := by linear_combination hεC / 4000000
      rw [e4, e5, pow_succ]
      nlinarith
    · intro z hz
      have h1 := hda z hz
      have h2 := han z (hsubp hz)
      calc _ = ‖a z + (a z * NormedSpace.exp (u z) - a z)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans ((add_le_add h2 h1).trans hNe.le)
    · intro z hz
      have h1 := hdb z hz
      have h2 := hβn z (hsubm hz)
      calc _ = ‖β z + (NormedSpace.exp (v z) * β z - β z)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans ((add_le_add h2 h1).trans hNe.le)
  obtain ⟨s, -, hs⟩ := dep_choice P R (fun _ => 1, c, fun _ => 1) (by
    refine ⟨GC.one, by rw [eta0]; exact hc, GC.one, fun z _ => by simp, fun z hz => ?_, fun z _ => ?_, fun z _ => ?_⟩
    · rw [eta0] at hz; simpa using hcε z hz
    · norm_num [hN]
    · norm_num [hN]) hstep
  have hsp : ∀ n, Dp (1/2) ⊆ Dp (eta n) := fun n => hmp (etapos n)
  have hsm : ∀ n, Dm (1/2) ⊆ Dm (eta n) := fun n => hmm (etapos n)
  have hs0 : ∀ n, D0 (1/2) ⊆ D0 (eta n) := fun n => hm0 (etapos n)
  obtain ⟨a, ha, -⟩ := geom_limit (G := fun n => (s n).1) (S := Dp (1/2)) (B := N * (1/2)) (r := 1/2)
    (by norm_num) (by norm_num) fun n z hz => ((hs n).2.1 z (hsp (n+1) hz)).trans (le_of_eq (by ring))
  obtain ⟨β, hβ, -⟩ := geom_limit (G := fun n => (s n).2.2) (S := Dm (1/2)) (B := N * (1/2)) (r := 1/2)
    (by norm_num) (by norm_num) fun n z hz => ((hs n).2.2 z (hsm (n+1) hz)).trans (le_of_eq (by ring))
  refine ⟨a, β, GC.limit hJ (hop _) (fun n => ((hs n).1.1).mono (hsp n)) ha,
    GC.limit hJ (hom _) (fun n => ((hs n).1.2.2.1).mono (hsm n)) hβ, fun z hz => ?_⟩
  have h1 := ha.tendsto_at (h0p' _ (by norm_num) hz)
  have h2 := hβ.tendsto_at (h0m' _ (by norm_num) hz)
  have h3 : Tendsto (fun n => (s n).2.1 z) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hs n).1.2.2.2.2.1 z (hs0 n hz)) ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/64:ℝ)) (by norm_num) (by norm_num)).const_mul ε
    simpa using this
  have h4 := (h1.mul h3).mul h2
  rw [mul_one] at h4
  refine tendsto_nhds_unique (Tendsto.congr (fun n => ?_) tendsto_const_nhds) h4
  exact (hs n).1.2.2.2.1 z (hs0 n hz)

end Newton
end Oka

end PB

section PC

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka

section Sub
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem split_rect_S {m : ℕ} {ϱ : Fin (m+1) → ℝ} {f : (Fin (m+1) → ℂ) → E} {a b r δ M : ℝ} {S : Submodule ℂ E}
    (hS : IsClosed (S : Set E)) (hδ : 0 < δ) (hab : a + 4*δ < b) (hr : 4*δ < r)
    (hf : DifferentiableOn ℂ f (Dom (ORect a b (-r) r) ϱ))
    (hfS : ∀ z ∈ Dom (ORect a b (-r) r) ϱ, f z ∈ S)
    (hM : ∀ z ∈ Dom (ORect a b (-r) r) ϱ, ‖f z‖ ≤ M) :
    ∃ u v : (Fin (m+1) → ℂ) → E, DifferentiableOn ℂ u (Dom {ζ | ζ.re < b-2*δ ∧ |ζ.im| < r-2*δ} ϱ) ∧
      DifferentiableOn ℂ v (Dom {ζ | a+2*δ < ζ.re ∧ |ζ.im| < r-2*δ} ϱ) ∧
      (∀ z ∈ Dom {ζ | a+2*δ < ζ.re ∧ ζ.re < b-2*δ ∧ |ζ.im| < r-2*δ} ϱ, f z = u z + v z) ∧
      (∀ z ∈ Dom {ζ | ζ.re < b-2*δ ∧ |ζ.im| < r-2*δ} ϱ, ‖u z‖ ≤ ((b-a)+2*r)/δ*M) ∧
      (∀ z ∈ Dom {ζ | a+2*δ < ζ.re ∧ |ζ.im| < r-2*δ} ϱ, ‖v z‖ ≤ ((b-a)+2*r)/δ*M) ∧
      (∀ z, u z ∈ S) ∧ ∀ z, v z ∈ S := by
  haveI : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨g, hg, hgf⟩ := differentiableOn_codRestrict hS (isOpen_Dom (isOpen_ORect a b (-r) r) ϱ) hf hfS
  obtain ⟨u, v, hu, hv, huv, hub, hvb⟩ := split_rect hδ hab hr hg fun z hz => by
    have := hM z hz; rw [← hgf z hz] at this; exact this
  refine ⟨fun z => u z, fun z => v z, S.subtypeL.differentiable.comp_differentiableOn hu,
    S.subtypeL.differentiable.comp_differentiableOn hv, fun z hz => ?_, hub, hvb, fun z => (u z).2, fun z => (v z).2⟩
  have h1 : z ∈ Dom (ORect a b (-r) r) ϱ := by
    refine Dom_mono ?_ (fun _ _ => le_rfl) hz
    rintro ζ ⟨h1, h2, h3⟩
    rw [abs_lt] at h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [← hgf z h1, huv z hz]; rfl

theorem division_S {k : ℕ} {O : Set ℂ} (hO : IsOpen O) {ϱ : Fin (k+2) → ℝ} {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ < ϱ 1) {P : ℝ} {S : Submodule ℂ E} (hS : IsClosed (S : Set E))
    (hP : ∀ z ∈ Dom O ϱ, ‖pp z‖ ≤ P) (hPℓ : P + 1 ≤ ℓ^2)
    {w : (Fin (k+2) → ℂ) → E} (hw : DifferentiableOn ℂ w (Dom O ϱ)) (hwS : ∀ z ∈ Dom O ϱ, w z ∈ S)
    (hw0 : ∀ z ∈ Dom O ϱ, qf z = 1 → w z = 0) {M : ℝ} (hM : ∀ z ∈ Dom O ϱ, ‖w z‖ ≤ M) :
    ∃ W : (Fin (k+2) → ℂ) → E, DifferentiableOn ℂ W (Dom O (Function.update ϱ 1 (ℓ - δ))) ∧
      (∀ z ∈ Dom O (Function.update ϱ 1 (ℓ - δ)), w z = (qf z - 1) • W z ∧ ‖W z‖ ≤ ℓ / δ * M) ∧
      ∀ z, W z ∈ S := by
  haveI : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨g, hg, hgf⟩ := differentiableOn_codRestrict hS (isOpen_Dom hO ϱ) hw hwS
  obtain ⟨W, hW, hWe⟩ := division hO hδ hℓ0 hℓ hP hPℓ hg (fun z hz hq => by
    apply Subtype.ext; rw [hgf z hz, hw0 z hz hq]; rfl) (M := M) fun z hz => by
      have := hM z hz; rw [← hgf z hz] at this; exact this
  refine ⟨fun z => W z, S.subtypeL.differentiable.comp_differentiableOn hW, fun z hz => ⟨?_, (hWe z hz).2⟩,
    fun z => (W z).2⟩
  have h1 : z ∈ Dom O ϱ := Dom_mono subset_rfl (fun j hj => by
    by_cases h : j = 1
    · subst h; simp; linarith
    · simp [Function.update_of_ne h]) hz
  rw [← hgf z h1, (hWe z hz).1]; rfl
end Sub

section Box
variable {k : ℕ}

/-- right half box -/
def Op (r d η : ℝ) : Set ℂ := {ζ | -(d*(1+η)) < ζ.re ∧ ζ.re < r + η ∧ |ζ.im| < r + η}
/-- left half box -/
def Om (r d η : ℝ) : Set ℂ := {ζ | -(r+η) < ζ.re ∧ ζ.re < d*(1+η) ∧ |ζ.im| < r + η}
/-- strip -/
def Oz (r d η : ℝ) : Set ℂ := ORect (-(d*(1+η))) (d*(1+η)) (-(r+η)) (r+η)

theorem isOpen_Op (r d η : ℝ) : IsOpen (Op r d η) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))
theorem isOpen_Om (r d η : ℝ) : IsOpen (Om r d η) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))
theorem isOpen_Oz (r d η : ℝ) : IsOpen (Oz r d η) := isOpen_ORect _ _ _ _

/-- box over a planar domain -/
def bx (O : ℝ → Set ℂ) (ϱ : Fin (k+2) → ℝ) (η : ℝ) : Set (Fin (k+2) → ℂ) := Dom (O η) fun j => ϱ j + η

theorem isOpen_bx {O : ℝ → Set ℂ} (hO : ∀ η, IsOpen (O η)) (ϱ : Fin (k+2) → ℝ) (η : ℝ) :
    IsOpen (bx O ϱ η) := isOpen_Dom (hO η) _

theorem bx_mono {O : ℝ → Set ℂ} (hO : Monotone O) (ϱ : Fin (k+2) → ℝ) : Monotone (bx O ϱ) :=
  fun _ _ h => Dom_mono (hO h) fun _ _ => by linarith

theorem Op_mono {r d : ℝ} (hd : 0 ≤ d) : Monotone (Op r d) := fun a b h ζ hz => by
  have := mul_le_mul_of_nonneg_left h hd
  exact ⟨by nlinarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
theorem Om_mono {r d : ℝ} (hd : 0 ≤ d) : Monotone (Om r d) := fun a b h ζ hz => by
  have := mul_le_mul_of_nonneg_left h hd
  exact ⟨by linarith [hz.1], by nlinarith [hz.2.1], by linarith [hz.2.2]⟩
theorem Oz_mono {r d : ℝ} (hd : 0 ≤ d) : Monotone (Oz r d) := fun a b h ζ hz => by
  have := mul_le_mul_of_nonneg_left h hd
  obtain ⟨h1, h2, h3, h4⟩ := hz
  exact ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩

/-- the radii are chosen so that division by `q - 1` is possible -/
structure Good (r : ℝ) (ϱ : Fin (k+2) → ℝ) : Prop where
  r1 : 1 ≤ r
  pos : ∀ j, 1 ≤ ϱ j
  hp : ∀ z : Fin (k+2) → ℂ, |(z 0).re| ≤ r+1 → |(z 0).im| ≤ r+1 →
    (∀ j, j ≠ 0 → j ≠ 1 → ‖z j‖ ≤ ϱ j + 1) → ‖pp z‖ + 1 ≤ ϱ 1 ^ 2

/-- the closed hull of all boxes -/
def Hull (r : ℝ) (ϱ : Fin (k+2) → ℝ) : Set (Fin (k+2) → ℂ) :=
  CDom (CRect (-(r+1)) (r+1) (-(r+1)) (r+1)) fun j => ϱ j + 1

theorem isCompact_Hull (r : ℝ) (ϱ : Fin (k+2) → ℝ) : IsCompact (Hull r ϱ) :=
  isCompact_CDom (isCompact_CRect _ _ _ _) _

theorem Op_sub {r d η : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hd1 : d ≤ 1/4) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    Op r d η ⊆ CRect (-(r+1)) (r+1) (-(r+1)) (r+1) := by
  rintro ζ ⟨a1, a2, a3⟩
  rw [abs_lt] at a3
  exact ⟨by nlinarith, by linarith, by linarith, by linarith⟩
theorem Om_sub {r d η : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hd1 : d ≤ 1/4) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    Om r d η ⊆ CRect (-(r+1)) (r+1) (-(r+1)) (r+1) := by
  rintro ζ ⟨a1, a2, a3⟩
  rw [abs_lt] at a3
  exact ⟨by linarith, by nlinarith, by linarith, by linarith⟩
theorem Oz_sub_Op {r d η : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hd1 : d ≤ 1/4) (h0 : 0 ≤ η) :
    Oz r d η ⊆ Op r d η := by
  rintro ζ ⟨a1, a2, a3, a4⟩
  exact ⟨a1, by nlinarith, abs_lt.2 ⟨a3, a4⟩⟩
theorem Oz_sub_Om {r d η : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hd1 : d ≤ 1/4) (h0 : 0 ≤ η) :
    Oz r d η ⊆ Om r d η := by
  rintro ζ ⟨a1, a2, a3, a4⟩
  exact ⟨by nlinarith, a2, abs_lt.2 ⟨a3, a4⟩⟩

theorem bx_sub_Hull {O : ℝ → Set ℂ} {r : ℝ} {ϱ : Fin (k+2) → ℝ} {η : ℝ} (h1 : η ≤ 1)
    (hO : O η ⊆ CRect (-(r+1)) (r+1) (-(r+1)) (r+1)) : bx O ϱ η ⊆ Hull r ϱ :=
  fun z hz => ⟨hO hz.1, fun j hj => by have := hz.2 j hj; linarith⟩

theorem Good.pp_le {r : ℝ} {ϱ : Fin (k+2) → ℝ} (hg : Good r ϱ) {z : Fin (k+2) → ℂ} (hz : z ∈ Hull r ϱ) :
    ‖pp z‖ ≤ ϱ 1 ^ 2 - 1 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, h⟩ := hz
  have := hg.hp z (abs_le.2 ⟨a1, a2⟩) (abs_le.2 ⟨a3, a4⟩) fun j hj _ => h j hj
  linarith

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Z : (Fin (k+2) → ℂ) → A}

/-- decomposition `b = Prj b + (q-1) W` on a slightly smaller box -/
theorem decomp (hJ : IsClosed (J : Set A)) (hZd : Differentiable ℂ Z)
    (hPr : ∀ z, ∀ b ∈ J, Prj T (Z z) b ∈ J) {r : ℝ} {ϱ : Fin (k+2) → ℝ} (hg : Good r ϱ)
    {O : Set ℂ} (hO : IsOpen O) (hOs : O ⊆ CRect (-(r+1)) (r+1) (-(r+1)) (r+1))
    {η η' : ℝ} (h0 : 0 ≤ η') (hlt : η' < η) (h1 : η ≤ 1) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ z ∈ Hull r ϱ, ‖1 - Z z * T.t (Z z)‖ ≤ S)
    {b : (Fin (k+2) → ℂ) → A} {M : ℝ} (hb : LC T J Z (Dom O fun j => ϱ j + η) b)
    (hM : ∀ z ∈ Dom O fun j => ϱ j + η, ‖b z‖ ≤ M) :
    ∃ W : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ W (Dom O fun j => ϱ j + η') ∧ (∀ z, W z ∈ Lie T J) ∧
      ∀ z ∈ Dom O fun j => ϱ j + η', b z = Prj T (Z z) (b z) + (qf z - 1) • W z ∧
        ‖W z‖ ≤ 2 * (ϱ 1 + 1) / (η - η') * ((1 + S^2) * M) := by
  have hH : Dom O (fun j => ϱ j + η) ⊆ Hull r ϱ := fun z hz =>
    ⟨hOs hz.1, fun j hj => by have := hz.2 j hj; linarith⟩
  have hE : Differentiable ℂ (fun z => 1 - Z z * T.t (Z z)) :=
    (differentiable_const _).sub (hZd.mul (T.t.differentiable.comp hZd))
  have hϱ := hg.pos 1
  obtain ⟨W, hWd, hW, hWS⟩ := division_S (δ := (η - η')/2) (ℓ := ϱ 1 + (η + η')/2)
    (ϱ := fun j => ϱ j + η) (P := ϱ 1 ^ 2 - 1) (w := fun z => b z - Prj T (Z z) (b z))
    (M := (1 + S^2) * M) hO (by linarith) (by linarith) (by linarith) (isClosed_Lie (T := T) hJ)
    (fun z hz => hg.pp_le (hH hz)) (by nlinarith)
    (hb.d.sub ((hE.differentiableOn.mul hb.d).mul hE.differentiableOn))
    (fun z hz => (Lie T J).sub_mem (hb.m z hz) (Prj_mem_Lie (hPr z) (hb.m z hz)))
    (fun z hz hq => by rw [Prj_eq (hb.m z hz) (hb.z z hz hq), sub_self])
    (fun z hz => by
      have a1 := hS z (hH hz); have a2 := hM z hz
      have a3 : ‖Prj T (Z z) (b z)‖ ≤ S * M * S := by
        unfold Prj
        have hM0 : 0 ≤ M := (norm_nonneg _).trans a2
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul a1 a2 (norm_nonneg _) hS0)) a1 (norm_nonneg _) (by positivity))
      calc _ ≤ M + S * M * S := (norm_sub_le _ _).trans (add_le_add a2 a3)
        _ = _ := by ring)
  have hsub : Dom O (fun j => ϱ j + η') ⊆ Dom O (Function.update (fun j => ϱ j + η) 1
      (ϱ 1 + (η + η')/2 - (η - η')/2)) := Dom_mono subset_rfl fun j hj => by
    by_cases h : j = 1
    · subst h; simp; linarith
    · simp only [Function.update_of_ne h]; linarith
  refine ⟨W, hWd.mono hsub, hWS, fun z hz => ⟨?_, ?_⟩⟩
  · rw [← (hW z (hsub hz)).1]; abel
  · refine (hW z (hsub hz)).2.trans ?_
    have hzb : z ∈ Dom O fun j => ϱ j + η := Dom_mono subset_rfl (fun j _ => by linarith) hz
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hzb)
    have : (ϱ 1 + (η + η')/2) / ((η - η')/2) ≤ 2 * (ϱ 1 + 1) / (η - η') := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)

theorem Prj_norm_le {Z c : A} {S M : ℝ} (hS0 : 0 ≤ S) (hS : ‖1 - Z * T.t Z‖ ≤ S) (hc : ‖c‖ ≤ M) :
    ‖Prj T Z c‖ ≤ S^2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hc
  unfold Prj
  calc _ ≤ S * M * S := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul hS hc (norm_nonneg _) hS0)) hS (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem LC_mk {Ω : Set (Fin (k+2) → ℂ)} (hZd : Differentiable ℂ Z)
    (hZ : ∀ z, qf z = 1 → Z z * T.t (Z z) * Z z = Z z)
    (hPr : ∀ z, ∀ b ∈ J, Prj T (Z z) b ∈ J) {b W : (Fin (k+2) → ℂ) → A}
    (hb : DifferentiableOn ℂ b Ω) (hbL : ∀ z, b z ∈ Lie T J) (hW : DifferentiableOn ℂ W Ω)
    (hWL : ∀ z, W z ∈ Lie T J) : LC T J Z Ω fun z => Prj T (Z z) (b z) + (qf z - 1) • W z := by
  have hE : Differentiable ℂ (fun z => 1 - Z z * T.t (Z z)) :=
    (differentiable_const _).sub (hZd.mul (T.t.differentiable.comp hZd))
  refine ⟨?_, ?_, ?_⟩
  · exact ((hE.differentiableOn.mul hb).mul hE.differentiableOn).add
      ((differentiable_qf.sub (differentiable_const _)).differentiableOn.smul hW)
  · intro z _
    exact (Lie T J).add_mem (Prj_mem_Lie (hPr z) (hbL z)) ((Lie T J).smul_mem _ (hWL z))
  · intro z _ hq
    rw [add_mul, Prj_mul (hZ z hq), hq, sub_self, zero_smul, zero_mul, add_zero]

theorem box_split (hJ : IsClosed (J : Set A)) (hZd : Differentiable ℂ Z)
    (hZ : ∀ z, qf z = 1 → Z z * T.t (Z z) * Z z = Z z)
    (hPr : ∀ z, ∀ b ∈ J, Prj T (Z z) b ∈ J) {r d : ℝ} {ϱ : Fin (k+2) → ℝ} (hg : Good r ϱ)
    (hd : 0 < d) (hd1 : d ≤ 1/4) :
    ∃ C, 1 ≤ C ∧ Split T J Z (bx (Op r d) ϱ) (bx (Om r d) ϱ) (bx (Oz r d) ϱ) C := by
  have hE : Differentiable ℂ (fun z => 1 - Z z * T.t (Z z)) :=
    (differentiable_const _).sub (hZd.mul (T.t.differentiable.comp hZd))
  obtain ⟨S0, hS0⟩ := (isCompact_Hull r ϱ).exists_bound_of_continuousOn hE.continuous.continuousOn
  obtain ⟨B0, hB0⟩ := (isCompact_Hull r ϱ).exists_bound_of_continuousOn
    ((differentiable_qf (k := k+2)).continuous.sub (continuous_const (y := (1:ℂ)))).continuousOn
  set S := |S0| with hSd
  set B := |B0| with hBd
  have hS : ∀ z ∈ Hull r ϱ, ‖1 - Z z * T.t (Z z)‖ ≤ S := fun z hz => (hS0 z hz).trans (le_abs_self _)
  have hB : ∀ z ∈ Hull r ϱ, ‖qf z - 1‖ ≤ B := fun z hz => (hB0 z hz).trans (le_abs_self _)
  have hSn : 0 ≤ S := abs_nonneg _
  have hBn : 0 ≤ B := abs_nonneg _
  have hr := hg.r1
  have hϱ := hg.pos 1
  set K := (4*d + 2*(r+1)) * 2 / d with hK
  have hKn : 0 ≤ K := by positivity
  set D := 2 * (ϱ 1 + 1) * (1 + S^2) with hDd
  have hDn : 0 ≤ D := by positivity
  refine ⟨S^2 * K + B * (K * D) + 1, by nlinarith [mul_nonneg (sq_nonneg S) hKn, mul_nonneg hBn (mul_nonneg hKn hDn)], ?_⟩
  intro η' η h0 hlt h1 b M hb hM
  have hgap : 0 < η - η' := by linarith
  have hη0 : 0 ≤ η := by linarith
  obtain ⟨W, hWd, hWL, hW⟩ := decomp hJ hZd hPr hg (isOpen_Oz r d η)
    ((Oz_sub_Op hr hd hd1 hη0).trans (Op_sub hr hd hd1 hη0 h1)) h0 hlt h1 hSn hS hb hM
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg _).trans (hM 0 ⟨?_, fun j _ => ?_⟩)
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im] <;> nlinarith
    · have := hg.pos j; simp only [Pi.zero_apply, norm_zero]; linarith
  set M' := D / (η - η') * M with hM'
  have hWM : ∀ z ∈ Dom (Oz r d η) fun j => ϱ j + η', ‖W z‖ ≤ M' := fun z hz =>
    (hW z hz).2.trans (le_of_eq (by rw [hM', hDd]; ring))
  have hsb : Dom (Oz r d η) (fun j => ϱ j + η') ⊆ bx (Oz r d) ϱ η := Dom_mono subset_rfl fun j _ => by linarith
  set δ := d * (η - η') / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hab : -(d*(1+η)) + 4*δ < d*(1+η) := by rw [hδ]; nlinarith
  have hrδ : 4*δ < r + η := by rw [hδ]; nlinarith
  obtain ⟨b1, b2, hb1, hb2, hb12, hb1M, hb2M, hb1L, hb2L⟩ := split_rect_S (isClosed_Lie (T := T) hJ) hδ0 hab hrδ
    (hb.d.mono hsb) (fun z hz => hb.m z (hsb hz)) (fun z hz => hM z (hsb hz))
  obtain ⟨W1, W2, hW1, hW2, hW12, hW1M, hW2M, hW1L, hW2L⟩ := split_rect_S (isClosed_Lie (T := T) hJ) hδ0 hab hrδ
    hWd (fun z _ => hWL z) hWM
  have hcm : ∀ z ∈ bx (Om r d) ϱ η', z ∈ Dom {ζ : ℂ | ζ.re < d*(1+η) - 2*δ ∧ |ζ.im| < r+η-2*δ} fun j => ϱ j + η' := by
    refine fun z hz => ⟨⟨?_, ?_⟩, hz.2⟩
    · have := hz.1.2.1; rw [hδ]; linarith
    · have := hz.1.2.2; rw [hδ]; nlinarith
  have hcp : ∀ z ∈ bx (Op r d) ϱ η', z ∈ Dom {ζ : ℂ | -(d*(1+η)) + 2*δ < ζ.re ∧ |ζ.im| < r+η-2*δ} fun j => ϱ j + η' := by
    refine fun z hz => ⟨⟨?_, ?_⟩, hz.2⟩
    · have := hz.1.1; rw [hδ]; linarith
    · have := hz.1.2.2; rw [hδ]; nlinarith
  have hKb : ∀ x, 0 ≤ x → (d*(1+η) - -(d*(1+η)) + 2*(r+η)) / δ * x ≤ K / (η - η') * x := by
    intro x hx
    refine mul_le_mul_of_nonneg_right ?_ hx
    rw [hδ, hK, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : d*(1+η) - -(d*(1+η)) + 2*(r+η) ≤ 4*d + 2*(r+1) := by nlinarith
    calc _ ≤ (4*d + 2*(r+1)) * (d * (η - η')) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have hM'0 : 0 ≤ M' := by positivity
  have hbd : ∀ z ∈ Hull r ϱ, ∀ x y : A, ‖x‖ ≤ K / (η - η') * M → ‖y‖ ≤ K / (η - η') * M' →
      ‖Prj T (Z z) x + (qf z - 1) • y‖ ≤ (S^2 * K + B * (K * D) + 1) / (η - η')^2 * M := by
    intro z hz x y hx hy
    have e1 := Prj_norm_le (T := T) hSn (hS z hz) hx
    have e2 : ‖(qf z - 1) • y‖ ≤ B * (K / (η - η') * M') := by
      rw [norm_smul]; exact mul_le_mul (hB z hz) hy (norm_nonneg _) hBn
    refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
    have e3 : S^2 * (K / (η - η') * M) ≤ S^2 * K / (η - η')^2 * M := by
      rw [show S^2 * (K / (η - η') * M) = S^2 * K / (η - η') * M by ring]
      refine mul_le_mul_of_nonneg_right ?_ hM0
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith
    have e4 : B * (K / (η - η') * M') = B * (K * D) / (η - η')^2 * M := by
      rw [hM']; field_simp
    have e5 : 0 ≤ 1 / (η - η')^2 * M := by positivity
    rw [e4]
    calc _ ≤ S^2 * K / (η - η')^2 * M + B * (K * D) / (η - η')^2 * M + 1 / (η - η')^2 * M := by linarith
      _ = _ := by ring
  refine ⟨fun z => Prj T (Z z) (b2 z) + (qf z - 1) • W2 z, fun z => Prj T (Z z) (b1 z) + (qf z - 1) • W1 z,
    LC_mk hZd hZ hPr (hb2.mono hcp) hb2L (hW2.mono hcp) hW2L,
    LC_mk hZd hZ hPr (hb1.mono hcm) hb1L (hW1.mono hcm) hW1L, ?_, ?_, ?_⟩
  · intro z hz
    have hz1 : z ∈ Dom {ζ : ℂ | -(d*(1+η)) + 2*δ < ζ.re ∧ ζ.re < d*(1+η) - 2*δ ∧ |ζ.im| < r+η-2*δ}
        fun j => ϱ j + η' := by
      have a1 := hcp z (Dom_mono (Oz_sub_Op hr hd hd1 h0) (fun _ _ => le_rfl) hz)
      have a2 := hcm z (Dom_mono (Oz_sub_Om hr hd hd1 h0) (fun _ _ => le_rfl) hz)
      exact ⟨⟨a1.1.1, a2.1.1, a1.1.2⟩, hz.2⟩
    have hz2 : z ∈ Dom (Oz r d η) fun j => ϱ j + η' := Dom_mono (Oz_mono hd.le hlt.le) (fun _ _ => le_rfl) hz
    conv_lhs => rw [(hW z hz2).1, hb12 z hz1, hW12 z hz1]
    simp only [Prj, smul_add, mul_add, add_mul]; abel
  · intro z hz
    exact hbd z (bx_sub_Hull (hlt.le.trans h1) (Op_sub hr hd hd1 h0 (hlt.le.trans h1)) hz) _ _
      ((hb2M z (hcp z hz)).trans (hKb M hM0)) ((hW2M z (hcp z hz)).trans (hKb M' hM'0))
  · intro z hz
    exact hbd z (bx_sub_Hull (hlt.le.trans h1) (Om_sub hr hd hd1 h0 (hlt.le.trans h1)) hz) _ _
      ((hb1M z (hcm z hz)).trans (hKb M hM0)) ((hW1M z (hcm z hz)).trans (hKb M' hM'0))

end Box
end Oka

end PC

section PD

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section RungeLin
variable {k : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Z : (Fin (k+2) → ℂ) → A}

theorem runge_zeta_S {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : ℕ} {ϱ ϱ' : Fin (m+1) → ℝ} {f : (Fin (m+1) → ℂ) → E} {a b r δ ε : ℝ} {S : Submodule ℂ E}
    (hS : IsClosed (S : Set E)) (hδ : 0 < δ) (hab : a + 4*δ < b) (hr : 4*δ < r)
    (hϱ : ∀ j, j ≠ 0 → ϱ' j < ϱ j)
    (hf : DifferentiableOn ℂ f (Dom (ORect a b (-r) r) ϱ))
    (hfS : ∀ z ∈ Dom (ORect a b (-r) r) ϱ, f z ∈ S) (hε : 0 < ε) :
    ∃ g : (Fin (m+1) → ℂ) → E, DifferentiableOn ℂ g (Dom univ ϱ) ∧ (∀ z, g z ∈ S) ∧
      ∀ z ∈ Dom {ζ | a+2*δ < ζ.re ∧ ζ.re < b-2*δ ∧ |ζ.im| < r-2*δ} ϱ', ‖f z - g z‖ ≤ ε := by
  haveI : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨g, hg, hgf⟩ := differentiableOn_codRestrict hS (isOpen_Dom (isOpen_ORect a b (-r) r) ϱ) hf hfS
  obtain ⟨u, hu, hub⟩ := runge_zeta hδ hab hr hϱ hg hε
  refine ⟨fun z => u z, S.subtypeL.differentiable.comp_differentiableOn hu, fun z => (u z).2, fun z hz => ?_⟩
  have h1 : z ∈ Dom (ORect a b (-r) r) ϱ := by
    refine Dom_mono ?_ (fun j hj => (hϱ j hj).le) hz
    rintro ζ ⟨h1, h2, h3⟩
    rw [abs_lt] at h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [← hgf z h1]; exact hub z hz

/-- approximation property of infinitesimal classes -/
def RLin (T : AInv A) (J : NonUnitalSubalgebra ℂ A) (Z : (Fin (k+2) → ℂ) → A)
    (Ω1 Ω2 Ω3 : Set (Fin (k+2) → ℂ)) : Prop :=
  ∀ b : (Fin (k+2) → ℂ) → A, ∀ M ε : ℝ, 0 < ε → LC T J Z Ω1 b → (∀ z ∈ Ω1, ‖b z‖ ≤ M) →
    ∃ g, LC T J Z Ω3 g ∧ ∀ z ∈ Ω2, ‖g z - b z‖ ≤ ε

theorem LC_err {S B ε : ℝ} {z : Fin (k+2) → ℂ} {b W b' W' : A} (hS0 : 0 ≤ S) (hB0 : 0 ≤ B)
    (hS : ‖1 - Z z * T.t (Z z)‖ ≤ S) (hB : ‖qf z - 1‖ ≤ B)
    (h1 : ‖b - b'‖ ≤ ε / (S^2 + B + 1)) (h2 : ‖W - W'‖ ≤ ε / (S^2 + B + 1))
    (hb : b = Prj T (Z z) b + (qf z - 1) • W) :
    ‖Prj T (Z z) b' + (qf z - 1) • W' - b‖ ≤ ε := by
  have hε0 : 0 ≤ ε / (S^2 + B + 1) := (norm_nonneg _).trans h1
  have hε : 0 ≤ ε := by
    have : ε = ε / (S^2 + B + 1) * (S^2+B+1) := by field_simp
    rw [this]; positivity
  have e : Prj T (Z z) b' + (qf z - 1) • W' - b = Prj T (Z z) (b' - b) + (qf z - 1) • (W' - W) := by
    have hp : Prj T (Z z) (b' - b) = Prj T (Z z) b' - Prj T (Z z) b := by
      simp only [Prj, mul_sub, sub_mul]; abel
    calc _ = Prj T (Z z) b' + (qf z - 1) • W' - (Prj T (Z z) b + (qf z - 1) • W) := by rw [← hb]
      _ = _ := by rw [hp, smul_sub]; abel
  rw [e]
  have e1 := Prj_norm_le (T := T) (c := b' - b) (M := ε / (S^2 + B + 1)) hS0 hS (by rw [norm_sub_rev]; exact h1)
  have e2 : ‖(qf z - 1) • (W' - W)‖ ≤ B * (ε / (S^2 + B + 1)) := by
    rw [norm_smul]; exact mul_le_mul hB (by rw [norm_sub_rev]; exact h2) (norm_nonneg _) hB0
  calc _ ≤ S^2 * (ε / (S^2 + B + 1)) + B * (ε / (S^2 + B + 1)) := (norm_add_le _ _).trans (add_le_add e1 e2)
    _ = ε * ((S^2 + B) / (S^2 + B + 1)) := by ring
    _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hε
        rw [div_le_one (by positivity)]; linarith
    _ = ε := mul_one _

theorem hull_bounds (hZd : Differentiable ℂ Z) {K : Set (Fin (k+2) → ℂ)} (hK : IsCompact K) :
    ∃ S B : ℝ, 0 ≤ S ∧ 0 ≤ B ∧ (∀ z ∈ K, ‖1 - Z z * T.t (Z z)‖ ≤ S) ∧ ∀ z ∈ K, ‖qf z - 1‖ ≤ B := by
  have hE : Differentiable ℂ (fun z => 1 - Z z * T.t (Z z)) :=
    (differentiable_const _).sub (hZd.mul (T.t.differentiable.comp hZd))
  obtain ⟨S0, hS0⟩ := hK.exists_bound_of_continuousOn hE.continuous.continuousOn
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn
    ((differentiable_qf (k := k+2)).continuous.sub (continuous_const (y := (1:ℂ)))).continuousOn
  exact ⟨|S0|, |B0|, abs_nonneg _, abs_nonneg _, fun z hz => (hS0 z hz).trans (le_abs_self _),
    fun z hz => (hB0 z hz).trans (le_abs_self _)⟩

theorem box_runge (hJ : IsClosed (J : Set A)) (hZd : Differentiable ℂ Z)
    (hZ : ∀ z, qf z = 1 → Z z * T.t (Z z) * Z z = Z z)
    (hPr : ∀ z, ∀ b ∈ J, Prj T (Z z) b ∈ J) {r d : ℝ} {ϱ : Fin (k+2) → ℝ} (hg : Good r ϱ)
    (hd : 0 < d) (hd1 : d ≤ 1/4) {η η' : ℝ} (h0 : 0 ≤ η') (hlt : η' < η) (h1 : η ≤ 1) :
    RLin T J Z (bx (Oz r d) ϱ η) (bx (Oz r d) ϱ η') (Dom univ fun j => ϱ j + η') := by
  intro b M ε hε hb hM
  obtain ⟨S, B, hSn, hBn, hS, hB⟩ := hull_bounds (T := T) hZd (isCompact_Hull r ϱ)
  have hr := hg.r1
  have hη0 : 0 ≤ η := by linarith
  set η1 := (η + η')/2 with hη1
  have hOs := (Oz_sub_Op (η := η) hr hd hd1 hη0).trans (Op_sub hr hd hd1 hη0 h1)
  obtain ⟨W, hWd, hWL, hW⟩ := decomp hJ hZd hPr hg (isOpen_Oz r d η) hOs
    (show 0 ≤ η1 by linarith) (show η1 < η by linarith) h1 hSn hS hb hM
  have hsb : Dom (Oz r d η) (fun j => ϱ j + η1) ⊆ bx (Oz r d) ϱ η := Dom_mono subset_rfl fun j _ => by linarith
  set δ := d * (η - η') / 2 with hδ
  have hδ0 : 0 < δ := by have : 0 < η - η' := by linarith
                         positivity
  have hab : -(d*(1+η)) + 4*δ < d*(1+η) := by rw [hδ]; nlinarith
  have hrδ : 4*δ < r + η := by rw [hδ]; nlinarith
  have hε' : 0 < ε / (S^2 + B + 1) := by positivity
  obtain ⟨b', hb'd, hb'L, hb'⟩ := runge_zeta_S (ϱ' := fun j => ϱ j + η') (isClosed_Lie (T := T) hJ) hδ0 hab hrδ
    (fun j _ => by linarith) (hb.d.mono hsb) (fun z hz => hb.m z (hsb hz)) hε'
  obtain ⟨W', hW'd, hW'L, hW'⟩ := runge_zeta_S (ϱ' := fun j => ϱ j + η') (isClosed_Lie (T := T) hJ) hδ0 hab hrδ
    (fun j _ => by linarith) hWd (fun z _ => hWL z) hε'
  have hsu : Dom univ (fun j => ϱ j + η') ⊆ Dom univ (fun j => ϱ j + η1) :=
    Dom_mono subset_rfl fun j _ => by linarith
  refine ⟨_, LC_mk hZd hZ hPr (hb'd.mono hsu) hb'L (hW'd.mono hsu) hW'L, fun z hz => ?_⟩
  have hz1 : z ∈ Dom {ζ : ℂ | -(d*(1+η)) + 2*δ < ζ.re ∧ ζ.re < d*(1+η) - 2*δ ∧ |ζ.im| < r+η-2*δ}
      fun j => ϱ j + η' := by
    obtain ⟨⟨a1, a2, a3, a4⟩, h⟩ := hz
    refine ⟨⟨by rw [hδ]; linarith, by rw [hδ]; linarith, ?_⟩, h⟩
    have : |(z 0).im| < r + η' := abs_lt.2 ⟨a3, a4⟩
    rw [hδ]; nlinarith
  have hz2 : z ∈ Dom (Oz r d η) fun j => ϱ j + η1 :=
    Dom_mono (Oz_mono hd.le hlt.le) (fun j _ => by linarith) hz
  have hzH : z ∈ Hull r ϱ := bx_sub_Hull h1 hOs (hsb hz2)
  exact LC_err hSn hBn (hS z hzH) (hB z hzH) (hb' z hz1) (hW' z hz1) (hW z hz2).1

/-- time independent constraint for paths -/
theorem cst_constraint {Z : (Fin (k+2) → ℂ) → A}
    (hZ : ∀ z, qf z = 1 → Z z * T.t (Z z) * Z z = Z z) :
    ∀ z, qf z = 1 → cst (Z z) * (T.cm unitInterval).t (cst (Z z)) * cst (Z z) = cst (Z z) := by
  intro z hq; ext s; exact hZ z hq

theorem cst_Prj {Z : (Fin (k+2) → ℂ) → A} (hPr : ∀ z, ∀ b ∈ J, Prj T (Z z) b ∈ J) :
    ∀ z, ∀ b ∈ Jc J, Prj (T.cm unitInterval) (cst (Z z)) b ∈ Jc J := by
  intro z b hb
  refine ⟨fun x hx => ?_, fun x => hPr z _ (hb.2 x)⟩
  change Prj T (Z z) (b x) = 0
  rw [hb.1 x hx]; simp [Prj]

theorem cst_diff {Z : (Fin (k+2) → ℂ) → A} (hZd : Differentiable ℂ Z) :
    Differentiable ℂ fun z => cst (Z z) := (cstL (A := A)).differentiable.comp hZd

/-- approximation of group valued paths -/
theorem runge_group (hJ : IsClosed (J : Set A)) (hT : ∀ b ∈ J, T.t b ∈ J)
    {Ω0 Ω1 Ω2 Ω3 C : Set (Fin (k+2) → ℂ)} (hΩ1 : IsOpen Ω1) (hC : IsCompact C) (h10 : Ω1 ⊆ C)
    (hC0 : C ⊆ Ω0) (h21 : Ω2 ⊆ Ω1)
    (hR : RLin (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) Ω1 Ω2 Ω3)
    {c : (Fin (k+2) → ℂ) → C(unitInterval, A)} (hc : GC (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) Ω0 c) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, GC (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) Ω3 g ∧ ∀ z ∈ Ω2, ‖g z - c z‖ ≤ ε := by
  have hJc : IsClosed (Jc J : Set C(unitInterval, A)) := isClosed_JX hJ _ _
  obtain ⟨m, hm, hfine⟩ := exists_fine (T := T) (J := J)
    (hC.image_of_continuousOn (hc.d.continuousOn.mono hC0))
    (by rintro _ ⟨x, hx, rfl⟩; exact hc.m x (hC0 hx)) (show (0:ℝ) < 1/4 by norm_num)
  have hs : ∀ x ∈ Ω1, ∀ j, ‖1 - incr T m j (c x)‖ ≤ 1/4 := fun x hx j =>
    hfine _ (mem_image_of_mem _ (h10 hx)) j
  obtain ⟨δ, hδ, hap⟩ := pexp_approx (A := C(unitInterval, A)) m 1 hε
  have hb1 : ∀ x ∈ Ω1, ∀ j, ‖lg (incr T m j (c x))‖ ≤ 1 := fun x hx j =>
    (norm_lg_le ((hs x hx j).trans (by norm_num))).trans (by linarith [hs x hx j])
  have hex : ∀ j, ∃ g, LC (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) Ω3 g ∧
      ∀ z ∈ Ω2, ‖g z - lg (incr T m j (c z))‖ ≤ δ := by
    intro j
    refine hR _ 1 δ hδ ⟨?_, ?_, ?_⟩ fun x hx => hb1 x hx j
    · exact differentiableOn_lg hΩ1 ((differentiableOn_incr T hc.d m j).mono (h10.trans hC0))
        fun z hz => (hs z hz j).trans_lt (by norm_num)
    · exact fun z hz => lg_mem_Lie hJc (incr_mem_Grp hT (hc.m z (hC0 (h10 hz))) m j) (hs z hz j)
    · exact fun z hz hq => lg_incr_mul (hc.m z (hC0 (h10 hz))) (hc.z z (hC0 (h10 hz)) hq)
        ((hs z hz j).trans_lt (by norm_num))
  choose g hg hgc using hex
  refine ⟨fun z => pexp (fun j => g j z) m, ⟨pexp_differentiableOn m fun j _ => (hg j).d,
    fun z hz => pexp_mem_Grp hJc m fun j _ => (hg j).m z hz,
    fun z hz hq => pexp_mul_eq m fun j _ => (hg j).z z hz hq⟩, fun z hz => ?_⟩
  have h1 := hap (fun j => lg (incr T m j (c z))) (fun j => g j z)
    (fun j _ => hb1 z (h21 hz) j) (fun j _ => hgc j z hz)
  rwa [pexp_incr (hc.m z (hC0 (h10 (h21 hz)))) hm
    fun j _ => (hs z (h21 hz) j).trans_lt (by norm_num)] at h1

/-- multiplicative Cousin problem for contractible cocycles -/
theorem cr_raw (hJ : IsClosed (J : Set A)) (hT : ∀ b ∈ J, T.t b ∈ J) (hZd : Differentiable ℂ Z)
    (hZ : ∀ z, qf z = 1 → Z z * T.t (Z z) * Z z = Z z)
    (hPr : ∀ z, ∀ b ∈ J, Prj T (Z z) b ∈ J) {r d : ℝ} {ϱ : Fin (k+2) → ℝ} (hg : Good r ϱ)
    (hd : 0 < d) (hd1 : d ≤ 1/4) {c : (Fin (k+2) → ℂ) → C(unitInterval, A)}
    (hc : GC (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) (bx (Oz r d) ϱ 1) c) :
    ∃ a β, GC (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) (bx (Op r d) ϱ (1/4)) a ∧
      GC (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) (bx (Om r d) ϱ (1/4)) β ∧
      ∀ z ∈ bx (Oz r d) ϱ (1/4), c z = a z * β z := by
  have hr := hg.r1
  have hJc : IsClosed (Jc J : Set C(unitInterval, A)) := isClosed_JX hJ _ _
  have hTc := stable_JX hT unitInterval {0}
  obtain ⟨C, hC1, hsp⟩ := box_split hJc (cst_diff hZd) (cst_constraint hZ) (cst_Prj hPr) hg hd hd1
  have hsp' : Split (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) (fun η => bx (Op r d) ϱ (η/2))
      (fun η => bx (Om r d) ϱ (η/2)) (fun η => bx (Oz r d) ϱ (η/2)) (4*C) := by
    intro η' η h0 hlt h1 b M hb hM
    obtain ⟨u, v, hu, hv, huv, hub, hvb⟩ := hsp (η'/2) (η/2) (by linarith) (by linarith) (by linarith) b M hb hM
    have e : C / (η/2 - η'/2)^2 = 4*C / (η - η')^2 := by
      have : η - η' ≠ 0 := by linarith
      rw [show η/2 - η'/2 = (η-η')/2 by ring]; field_simp; ring
    rw [e] at hub hvb
    exact ⟨u, v, hu, hv, huv, hub, hvb⟩
  have hhalf : Monotone fun η : ℝ => η/2 := fun a b h => by simp only []; linarith
  -- newton on the scale
  have hmpp := (bx_mono (Op_mono (r := r) hd.le) ϱ).comp hhalf
  have hmpm := (bx_mono (Om_mono (r := r) hd.le) ϱ).comp hhalf
  have hmp0 := (bx_mono (Oz_mono (r := r) hd.le) ϱ).comp hhalf
  obtain ⟨ε, hε, hnew⟩ := newton hJc hTc (fun η => isOpen_bx (isOpen_Op r d) ϱ (η/2))
    (fun η => isOpen_bx (isOpen_Om r d) ϱ (η/2)) (fun η => isOpen_bx (isOpen_Oz r d) ϱ (η/2)) hmpp hmpm hmp0
    (fun η h => Dom_mono (Oz_sub_Op hr hd hd1 (by linarith)) fun _ _ => le_rfl)
    (fun η h => Dom_mono (Oz_sub_Om hr hd hd1 (by linarith)) fun _ _ => le_rfl)
    (by linarith : 1 ≤ 4*C) hsp'
  rw [show (1/2:ℝ)/2 = 1/4 by norm_num] at hnew
  set K := CDom (CRect (-(d*(1+3/4))) (d*(1+3/4)) (-(r+3/4)) (r+3/4)) (fun j => ϱ j + 3/4) with hK
  have hKc : IsCompact K := isCompact_CDom (isCompact_CRect _ _ _ _) _
  have hK0 : K ⊆ bx (Oz r d) ϱ 1 := CDom_subset_Dom
    (CRect_subset_ORect (by nlinarith) (by nlinarith) (by linarith) (by linarith)) fun j _ => by linarith
  have h1K : bx (Oz r d) ϱ (3/4) ⊆ K := fun z hz => ⟨ORect_subset_CRect _ _ _ _ hz.1, fun j hj => (hz.2 j hj).le⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hc.d.continuousOn.mono hK0)
  have hmz := bx_mono (Oz_mono (r := r) hd.le) ϱ
  obtain ⟨g, hgG, hgc⟩ := runge_group hJ hT (isOpen_bx (isOpen_Oz r d) ϱ (3/4)) hKc h1K hK0
    (hmz (by norm_num : (1/2:ℝ) ≤ 3/4))
    (box_runge hJc (cst_diff hZd) (cst_constraint hZ) (cst_Prj hPr) hg hd hd1 (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (by norm_num)) hc (show 0 < min 1 (ε / (|M| + 2)) by positivity)
  have hu12 : bx (Oz r d) ϱ (1/2) ⊆ Dom univ fun j => ϱ j + 1/2 := Dom_mono (subset_univ _) fun _ _ => le_rfl
  obtain ⟨a, β, ha, hβ, hab⟩ := hnew (fun z => c z * (T.cm unitInterval).t (g z))
    ((hc.mono (hmz (by norm_num))).mul ((hgG.inv hTc).mono hu12)) fun z hz => by
      have hzK : z ∈ K := h1K (hmz (by norm_num) hz)
      have e : c z * (T.cm unitInterval).t (g z) - 1 = (c z - g z) * (T.cm unitInterval).t (g z) := by
        rw [sub_mul, (hgG.m z (hu12 hz)).2.1]
      have h1 := hgc z hz
      have h2 : ‖g z‖ ≤ |M| + 1 := by
        calc _ = ‖c z + (g z - c z)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
          _ ≤ |M| + 1 := add_le_add ((hM z hzK).trans (le_abs_self _)) (h1.trans (min_le_left _ _))
      rw [e]
      calc _ ≤ ε / (|M| + 2) * (|M| + 1) := by
            refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
            · rw [norm_sub_rev]; exact h1.trans (min_le_right _ _)
            · rw [AInv.norm']; exact h2
        _ ≤ ε / (|M| + 2) * (|M| + 2) := by gcongr; linarith
        _ = ε := by field_simp
  have hu14 : bx (Om r d) ϱ (1/4) ⊆ Dom univ fun j => ϱ j + 1/2 :=
    Dom_mono (subset_univ _) fun _ _ => by linarith
  refine ⟨a, fun z => β z * g z, ha, hβ.mul (hgG.mono hu14), fun z hz => ?_⟩
  rw [← mul_assoc, ← hab z hz, mul_assoc, (hgG.m z (hu12 (hmz (by norm_num) hz))).1, mul_one]

end RungeLin
end Oka

end PD

section PE

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section Glue
variable {k : ℕ}

/-- the real unit ball -/
def RB (k : ℕ) : Set (Fin k → ℂ) := {x | (∀ i, (x i).im = 0) ∧ ∑ i, (x i).re ^ 2 ≤ 1}

theorem RB_norm {x : Fin k → ℂ} (hx : x ∈ RB k) (i : Fin k) : ‖x i‖ ≤ 1 := by
  have h1 : (x i).re ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun i => (x i).re ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hx.2
  have h2 : x i = ((x i).re : ℂ) := Complex.ext rfl (by simpa using hx.1 i)
  rw [h2, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem isCompact_RB (k : ℕ) : IsCompact (RB k) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter ?_ (isClosed_le (continuous_finset_sum _ fun i _ =>
      (Complex.continuous_re.comp (continuous_apply i)).pow 2) continuous_const)
    have e : {x : Fin k → ℂ | ∀ i, (x i).im = 0} = ⋂ i, {x | (x i).im = 0} := by ext; simp
    show IsClosed {x : Fin k → ℂ | ∀ i, (x i).im = 0}
    rw [e]
    exact isClosed_iInter fun i => isClosed_eq (Complex.continuous_im.comp (continuous_apply i)) continuous_const
  · refine isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => ?_⟩
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (RB_norm hx)

theorem RB_re {x : Fin k → ℂ} (hx : x ∈ RB k) (i : Fin k) : |(x i).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (RB_norm hx i)

/-- the square -/
def Sq (r : ℝ) : Set ℂ := {ζ | |ζ.re| < r ∧ |ζ.im| < r}

theorem isOpen_Sq (r : ℝ) : IsOpen (Sq r) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem RB_mem_box {O : ℝ → Set ℂ} {x : Fin (k+2) → ℂ} {η : ℝ} {ϱ : Fin (k+2) → ℝ} (hx : x ∈ RB (k+2))
    (hϱ : ∀ j, 1 ≤ ϱ j) (hη : 0 < η) (h : x 0 ∈ O η) : x ∈ bx O ϱ η :=
  ⟨h, fun j _ => by have := RB_norm hx j; have := hϱ j; linarith⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Z : (Fin (k+2) → ℂ) → A}

theorem exp_smul_zero' {t : ℝ} (ht : t = 0) (x : A) : NormedSpace.exp ((t : ℂ) • x) = 1 := by
  rw [ht]; simp

theorem exp_smul_one' {t : ℝ} (ht : t = 1) (x : A) :
    NormedSpace.exp ((t : ℂ) • x) = NormedSpace.exp x := by
  rw [ht]; simp

theorem continuousOn_smul' {X : Type*} [TopologicalSpace X] {φ : X → ℝ} (hφ : Continuous φ) {f : X → A}
    {s : Set X} (hf : ContinuousOn f s) : ContinuousOn (fun x => ((φ x : ℝ) : ℂ) • f x) s :=
  (Complex.continuous_ofReal.comp hφ).continuousOn.smul hf

theorem norm_one_add_mul {x y : A} {a b : ℝ} (hx : ‖x - 1‖ ≤ a) (hy : ‖y - 1‖ ≤ b) :
    ‖x * y - 1‖ ≤ a + b + a * b := by
  have e : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by noncomm_ring
  have ha : 0 ≤ a := (norm_nonneg _).trans hx
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy))
    ((norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ha)))

theorem glue (hJ : IsClosed (J : Set A)) (hT : ∀ b ∈ J, T.t b ∈ J) (hZd : Differentiable ℂ Z)
    (hZ : ∀ z, qf z = 1 → Z z * T.t (Z z) * Z z = Z z)
    (hPr : ∀ z, ∀ b ∈ J, Prj T (Z z) b ∈ J) {r d : ℝ} {ϱ : Fin (k+2) → ℝ} (hg : Good r ϱ)
    (hd : 0 < d) (hd1 : d ≤ 1/4) {c : (Fin (k+2) → ℂ) → C(unitInterval, A)}
    (hc : GC (T.cm unitInterval) (Jc J) (fun z => cst (Z z)) (bx (Oz r d) ϱ 1) c)
    {Xp Xm : (Fin (k+2) → ℂ) → A} (hpd : DifferentiableOn ℂ Xp (bx (Op r d) ϱ 1))
    (hpG : ∀ z ∈ bx (Op r d) ϱ 1, Xp z ∈ Grp T J) (hmd : DifferentiableOn ℂ Xm (bx (Om r d) ϱ 1))
    (hmG : ∀ z ∈ bx (Om r d) ϱ 1, Xm z ∈ Grp T J)
    (hXc : ∀ z ∈ bx (Oz r d) ϱ 1, Xp z * c z 1 = Xm z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/4)
    (hpε : ∀ x ∈ RB (k+2), -d ≤ (x 0).re → ‖Xp x - 1‖ ≤ ε)
    (hmε : ∀ x ∈ RB (k+2), (x 0).re ≤ d → ‖Xm x - 1‖ ≤ ε)
    (hcε : ∀ x ∈ RB (k+2), |(x 0).re| ≤ d → ‖c x - 1‖ ≤ ε) :
    ∃ X : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ X (Dom (Sq r) ϱ) ∧ (∀ z ∈ Dom (Sq r) ϱ, X z ∈ Grp T J) ∧
      (∀ z ∈ Dom (Sq r) ϱ, qf z = 1 → z ∈ bx (Op r d) ϱ (1/4) → X z * Z z = Xp z * Z z) ∧
      (∀ z ∈ Dom (Sq r) ϱ, qf z = 1 → z ∈ bx (Om r d) ϱ (1/4) → X z * Z z = Xm z * Z z) ∧
      ∀ x ∈ RB (k+2), ‖X x - 1‖ ≤ 11 * ε := by
  classical
  have hr := hg.r1
  have hϱ := hg.pos
  have hJc : IsClosed (Jc J : Set C(unitInterval, A)) := isClosed_JX hJ _ _
  have hTc := stable_JX hT unitInterval {0}
  obtain ⟨a, β, ha, hβ, hab⟩ := cr_raw hJ hT hZd hZ hPr hg hd hd1 hc
  set τ := (T.cm unitInterval).t with hτ
  have hmp := bx_mono (Op_mono (r := r) hd.le) ϱ
  have hmm := bx_mono (Om_mono (r := r) hd.le) ϱ
  have hmz := bx_mono (Oz_mono (r := r) hd.le) ϱ
  have hzp : bx (Oz r d) ϱ (1/4) ⊆ bx (Op r d) ϱ (1/4) :=
    Dom_mono (Oz_sub_Op hr hd hd1 (by norm_num)) fun _ _ => le_rfl
  have hzm : bx (Oz r d) ϱ (1/4) ⊆ bx (Om r d) ϱ (1/4) :=
    Dom_mono (Oz_sub_Om hr hd hd1 (by norm_num)) fun _ _ => le_rfl
  have hRBp : ∀ x ∈ RB (k+2), -d ≤ (x 0).re → x ∈ bx (Op r d) ϱ (1/4) := fun x hx h =>
    RB_mem_box hx hϱ (by norm_num) ⟨by nlinarith, by have := (abs_le.1 (RB_re hx 0)).2; linarith, by
      rw [hx.1 0, abs_zero]; linarith⟩
  have hRBm : ∀ x ∈ RB (k+2), (x 0).re ≤ d → x ∈ bx (Om r d) ϱ (1/4) := fun x hx h =>
    RB_mem_box hx hϱ (by norm_num) ⟨by have := (abs_le.1 (RB_re hx 0)).1; linarith, by nlinarith, by
      rw [hx.1 0, abs_zero]; linarith⟩
  have hRBz : ∀ x ∈ RB (k+2), |(x 0).re| ≤ d → x ∈ bx (Oz r d) ϱ (1/4) := fun x hx h =>
    RB_mem_box hx hϱ (by norm_num) ⟨by have := (abs_le.1 h).1; nlinarith, by have := (abs_le.1 h).2; nlinarith,
      by rw [hx.1 0]; linarith, by rw [hx.1 0]; linarith⟩
  have hre : Continuous fun x : Fin (k+2) → ℂ => (x 0).re := Complex.continuous_re.comp (continuous_apply 0)
  set KA := RB (k+2) ∩ {x | d/2 ≤ (x 0).re} with hKA
  set KB := RB (k+2) ∩ {x | -(d/2) ≤ (x 0).re ∧ (x 0).re ≤ d/2} with hKB
  set KC := RB (k+2) ∩ {x | (x 0).re ≤ -(d/2)} with hKC
  have cKA : IsClosed KA := (isCompact_RB _).isClosed.inter (isClosed_le continuous_const hre)
  have cKB : IsClosed KB := (isCompact_RB _).isClosed.inter
    ((isClosed_le continuous_const hre).inter (isClosed_le hre continuous_const))
  have cKC : IsClosed KC := (isCompact_RB _).isClosed.inter (isClosed_le hre continuous_const)
  have hcov : RB (k+2) = (KA ∪ KB) ∪ KC := by
    ext x; constructor
    · intro hx
      rcases le_total (d/2) (x 0).re with h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · rcases le_total (-(d/2)) (x 0).re with h' | h'
        · exact Or.inl (Or.inr ⟨hx, h', h⟩)
        · exact Or.inr ⟨hx, h'⟩
    · rintro ((h | h) | h) <;> exact h.1
  have hKBd : ∀ x ∈ KB, |(x 0).re| ≤ d := fun x hx => abs_le.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  set L : (Fin (k+2) → ℂ) → C(unitInterval, A) := fun x => ((1/2 - (x 0).re / d : ℝ) : ℂ) • lg (c x) with hL
  have hc1 : ∀ x ∈ RB (k+2), |(x 0).re| ≤ d → ‖1 - c x‖ ≤ ε := fun x hx h => by
    rw [norm_sub_rev]; exact hcε x hx h
  have hzc : ∀ x ∈ RB (k+2), |(x 0).re| ≤ d → x ∈ bx (Oz r d) ϱ 1 := fun x hx h =>
    hmz (by norm_num) (hRBz x hx h)
  set H0 : (Fin (k+2) → ℂ) → C(unitInterval, A) := fun x => if d/2 ≤ (x 0).re then τ (a x) else
    if (x 0).re ≤ -(d/2) then β x else τ (a x) * NormedSpace.exp (L x) with hH0
  have hHA : ∀ x ∈ KA, H0 x = τ (a x) := fun x hx => if_pos hx.2
  have hHC : ∀ x ∈ KC, H0 x = β x := fun x hx =>
    (if_neg (by have := hx.2; simp only [mem_setOf_eq] at this; linarith)).trans (if_pos hx.2)
  have hHB : ∀ x ∈ KB, H0 x = τ (a x) * NormedSpace.exp (L x) := fun x hx => by
    obtain ⟨hx1, hx2, hx3⟩ := hx
    simp only [hH0]
    split_ifs with h1 h2
    · have : (x 0).re = d/2 := le_antisymm hx3 h1
      have e : (1/2 - (x 0).re / d : ℝ) = 0 := by rw [this]; field_simp; ring
      have h3 : NormedSpace.exp (L x) = 1 := exp_smul_zero' (A := C(unitInterval, A)) e (lg (c x))
      rw [h3, mul_one]
    · have : (x 0).re = -(d/2) := le_antisymm h2 hx2
      have e : (1/2 - (x 0).re / d : ℝ) = 1 := by rw [this]; field_simp; ring
      have hd' : |(x 0).re| ≤ d := abs_le.2 ⟨by linarith, by linarith⟩
      have hz := hRBz x hx1 hd'
      have h3 : NormedSpace.exp (L x) = NormedSpace.exp (lg (c x)) := exp_smul_one' (A := C(unitInterval, A)) e (lg (c x))
      rw [h3, exp_lg ((hc1 x hx1 hd').trans_lt (by linarith)), hab x hz, ← mul_assoc, (ha.m x (hzp hz)).1, one_mul]
    · rfl
  have hLc : ContinuousOn L KB := by
    refine continuousOn_smul' (A := C(unitInterval, A)) (f := fun x => lg (c x)) (φ := fun x : Fin (k+2) → ℂ => 1/2 - (x 0).re / d) (continuous_const.sub (hre.div_const d)) ?_
    refine continuousOn_lg (A := C(unitInterval, A)) (r := 1/4) (hc.d.continuousOn.mono fun x hx => hzc x hx.1 (hKBd x hx)) (by norm_num)
      fun x hx => (hc1 x hx.1 (hKBd x hx)).trans hε1
  have hLL : ∀ x ∈ KB, L x ∈ Lie (T.cm unitInterval) (Jc J) := fun x hx => (Lie (T.cm unitInterval) (Jc J)).smul_mem _
    (lg_mem_Lie hJc (hc.m x (hzc x hx.1 (hKBd x hx))) ((hc1 x hx.1 (hKBd x hx)).trans hε1))
  have hLn : ∀ x ∈ KB, ‖L x‖ ≤ 2 * ε := fun x hx => by
    have h1 := hc1 x hx.1 (hKBd x hx)
    have h2 : |1/2 - (x 0).re / d| ≤ 1 := by
      have e1 : (x 0).re / d ≤ 1/2 := by rw [div_le_iff₀ hd]; linarith [hx.2.2]
      have e2 : -(1/2) ≤ (x 0).re / d := by rw [le_div_iff₀ hd]; linarith [hx.2.1]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [hL, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 1 * (2 * ‖1 - c x‖) := mul_le_mul h2 (norm_lg_le (h1.trans (by linarith))) (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  have hKAp : ∀ x ∈ KA, x ∈ bx (Op r d) ϱ (1/4) := fun x hx => hRBp x hx.1 (by
    have := hx.2; simp only [mem_setOf_eq] at this; linarith)
  have hKBp : ∀ x ∈ KB, x ∈ bx (Op r d) ϱ (1/4) := fun x hx => hRBp x hx.1 (by linarith [hx.2.1])
  have hKCm : ∀ x ∈ KC, x ∈ bx (Om r d) ϱ (1/4) := fun x hx => hRBm x hx.1 (by
    have := hx.2; simp only [mem_setOf_eq] at this; linarith)
  have hτa : ContinuousOn (fun x => τ (a x)) (bx (Op r d) ϱ (1/4)) := τ.continuous.comp_continuousOn ha.d.continuousOn
  have hH0c : ContinuousOn H0 (RB (k+2)) := by
    rw [hcov]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ cKA cKB) ?_ (cKA.union cKB) cKC
    · exact (hτa.mono hKAp).congr hHA
    · exact ((hτa.mono hKBp).mul (differentiable_exp.continuous.comp_continuousOn hLc)).congr hHB
    · exact (hβ.d.continuousOn.mono hKCm).congr hHC
  have hTa := ha.inv hTc
  have hH0G : ∀ x ∈ RB (k+2), H0 x ∈ Gc T J := by
    intro x hx; rw [hcov] at hx
    rcases hx with (h | h) | h
    · rw [hHA x h]; exact hTa.m x (hKAp x h)
    · rw [hHB x h]; exact mul_mem_Grp (hTa.m x (hKBp x h)) (exp_mem_Grp hJc (hLL x h))
    · rw [hHC x h]; exact hβ.m x (hKCm x h)
  have hH0Z : ∀ x ∈ RB (k+2), qf x = 1 → H0 x * cst (Z x) = cst (Z x) := by
    intro x hx hq; rw [hcov] at hx
    rcases hx with (h | h) | h
    · rw [hHA x h]; exact hTa.z x (hKAp x h) hq
    · have hz := hzc x h.1 (hKBd x h)
      have h1 : L x * cst (Z x) = 0 := by
        rw [hL, smul_mul_assoc, lg_mul_eq_zero ((hc1 x h.1 (hKBd x h)).trans_lt (by linarith)) (hc.z x hz hq), smul_zero]
      rw [hHB x h, mul_assoc, exp_mul_eq h1]; exact hTa.z x (hKBp x h) hq
    · rw [hHC x h]; exact hβ.z x (hKCm x h) hq
  -- bounds
  have hcK1 : IsCompact (KA ∪ KB) := (isCompact_RB _).of_isClosed_subset (cKA.union cKB)
    (by rw [hcov]; exact subset_union_left)
  have hcK2 : IsCompact KC := (isCompact_RB _).of_isClosed_subset cKC inter_subset_left
  obtain ⟨M1, hM1⟩ := hcK1.exists_bound_of_continuousOn (ha.d.continuousOn.mono (union_subset hKAp hKBp))
  obtain ⟨M2, hM2⟩ := hcK2.exists_bound_of_continuousOn (hβ.d.continuousOn.mono hKCm)
  set M := |M1| + |M2| + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨H, hHd, hHG, hHZ, hHc⟩ := kernel_approx hJ hT (Ω := univ) hZd.differentiableOn (fun z _ => hZ z)
    (fun z _ => hPr z) (isCompact_RB (k+2)) (subset_univ _) (fun x hx => hx.1) hH0c hH0G hH0Z
    (show 0 < ε / M by positivity)
  have hHd' : Differentiable ℂ H := differentiableOn_univ.1 hHd
  have hMε : ∀ y : ℝ, y ≤ M → y * (ε / M) ≤ ε := fun y hy => by
    calc _ ≤ M * (ε / M) := by gcongr
      _ = ε := by field_simp
  -- evaluation at the end point
  have hev : ∀ {f : (Fin (k+2) → ℂ) → C(unitInterval, A)} {Ω : Set (Fin (k+2) → ℂ)}, DifferentiableOn ℂ f Ω →
      DifferentiableOn ℂ (fun z => f z 1) Ω := fun {f Ω} hf =>
    (ContinuousMap.evalCLM ℂ (1 : unitInterval) : C(unitInterval, A) →L[ℂ] A).differentiable.comp_differentiableOn hf
  have hev1 : ∀ f : C(unitInterval, A), ‖f 1 - 1‖ ≤ ‖f - 1‖ := fun f => (f - 1).norm_coe_le_norm 1
  set f1 : (Fin (k+2) → ℂ) → A := fun z => Xp z * (a z * H z) 1 with hf1
  set f2 : (Fin (k+2) → ℂ) → A := fun z => Xm z * (τ (β z) * H z) 1 with hf2
  have hf1d : DifferentiableOn ℂ f1 (bx (Op r d) ϱ (1/4)) :=
    (hpd.mono (hmp (by norm_num))).mul (hev (ha.d.mul hHd'.differentiableOn))
  have hf2d : DifferentiableOn ℂ f2 (bx (Om r d) ϱ (1/4)) :=
    (hmd.mono (hmm (by norm_num))).mul (hev ((hβ.inv hTc).d.mul hHd'.differentiableOn))
  have hf12 : ∀ z ∈ bx (Op r d) ϱ (1/4), z ∈ bx (Om r d) ϱ (1/4) → f1 z = f2 z := by
    intro z h1 h2
    have hz : z ∈ bx (Oz r d) ϱ (1/4) := ⟨⟨h1.1.1, h2.1.2.1, (abs_lt.1 h1.1.2.2).1, (abs_lt.1 h1.1.2.2).2⟩, h1.2⟩
    have e1 := hab z hz
    have e2 : c z * τ (β z) = a z := by rw [e1, mul_assoc, (hβ.m z h2).2.1, mul_one]
    simp only [hf1, hf2]
    rw [← hXc z (hmz (by norm_num) hz), ← e2]
    change Xp z * (c z 1 * (τ (β z)) 1 * H z 1) = Xp z * c z 1 * ((τ (β z)) 1 * H z 1)
    simp only [mul_assoc]
  have hGev : ∀ f ∈ Gc T J, f 1 ∈ Grp T J := fun f hf => (mem_Grp_cm.1 hf).2 1
  have hf1G : ∀ z ∈ bx (Op r d) ϱ (1/4), f1 z ∈ Grp T J := fun z hz =>
    mul_mem_Grp (hpG z (hmp (by norm_num) hz)) (hGev _ (mul_mem_Grp (ha.m z hz) (hHG z trivial)))
  have hf2G : ∀ z ∈ bx (Om r d) ϱ (1/4), f2 z ∈ Grp T J := fun z hz =>
    mul_mem_Grp (hmG z (hmm (by norm_num) hz)) (hGev _ (mul_mem_Grp ((hβ.inv hTc).m z hz) (hHG z trivial)))
  have hevZ : ∀ (f : C(unitInterval, A)) (W : A), f * cst W = cst W → f 1 * W = W := fun f W h =>
    congrArg (fun g : C(unitInterval, A) => g 1) h
  have hf1Z : ∀ z ∈ bx (Op r d) ϱ (1/4), qf z = 1 → f1 z * Z z = Xp z * Z z := fun z hz hq => by
    simp only [hf1]
    rw [mul_assoc, hevZ _ _ (by rw [mul_assoc, hHZ z trivial hq, ha.z z hz hq])]
  have hf2Z : ∀ z ∈ bx (Om r d) ϱ (1/4), qf z = 1 → f2 z * Z z = Xm z * Z z := fun z hz hq => by
    simp only [hf2]
    rw [mul_assoc, hevZ _ _ (by rw [mul_assoc, hHZ z trivial hq]; exact (hβ.inv hTc).z z hz hq)]
  have hcase : ∀ z ∈ Dom (Sq r) ϱ, z ∈ bx (Op r d) ϱ (1/4) ∨ z ∈ bx (Om r d) ϱ (1/4) := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    rw [abs_lt] at h1
    rcases le_total 0 (z 0).re with h | h
    · exact Or.inl ⟨⟨by nlinarith, by linarith, by linarith⟩, fun j hj => by have := h3 j hj; linarith⟩
    · exact Or.inr ⟨⟨by linarith, by nlinarith, by linarith⟩, fun j hj => by have := h3 j hj; linarith⟩
  set X : (Fin (k+2) → ℂ) → A := fun z => if z ∈ bx (Op r d) ϱ (1/4) then f1 z else f2 z with hX
  have hXp : ∀ z ∈ bx (Op r d) ϱ (1/4), X z = f1 z := fun z hz => by simp only [hX]; rw [if_pos hz]
  have hXm : ∀ z ∈ bx (Om r d) ϱ (1/4), X z = f2 z := fun z hz => by
    simp only [hX]; split_ifs with h
    · exact hf12 z h hz
    · rfl
  refine ⟨X, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases hcase z hz with h | h
    · have ho := (isOpen_bx (isOpen_Op r d) ϱ (1/4)).mem_nhds h
      exact (hf1d.differentiableAt ho).congr_of_eventuallyEq (by filter_upwards [ho] with w hw using hXp w hw)
    · have ho := (isOpen_bx (isOpen_Om r d) ϱ (1/4)).mem_nhds h
      exact (hf2d.differentiableAt ho).congr_of_eventuallyEq (by filter_upwards [ho] with w hw using hXm w hw)
  · intro z hz
    rcases hcase z hz with h | h
    · rw [hXp z h]; exact hf1G z h
    · rw [hXm z h]; exact hf2G z h
  · intro z _ hq h; rw [hXp z h]; exact hf1Z z h hq
  · intro z _ hq h; rw [hXm z h]; exact hf2Z z h hq
  · intro x hx
    have hfin : ∀ (Y : A) (f : C(unitInterval, A)), ‖Y - 1‖ ≤ ε → ‖f - 1‖ ≤ 5 * ε → ‖Y * f 1 - 1‖ ≤ 11 * ε := by
      intro Y f h1 h2
      refine (norm_one_add_mul h1 ((hev1 f).trans h2)).trans ?_
      nlinarith
    have hHx := hHc x hx
    have hx' := hx
    rw [hcov] at hx
    rcases hx with (h | h) | h
    · have hp := hKAp x h
      rw [hXp x hp]
      refine hfin _ _ (hpε x hx' (by have := h.2; simp only [mem_setOf_eq] at this; linarith)) ?_
      have e : a x * H x - 1 = a x * (H x - H0 x) := by rw [mul_sub, hHA x h, (ha.m x hp).2.1]
      rw [e]
      refine (norm_mul_le _ _).trans ((mul_le_mul (hM1 x (Or.inl h)) hHx (norm_nonneg _)
        ((norm_nonneg _).trans (hM1 x (Or.inl h)))).trans ?_)
      refine (hMε M1 ?_).trans (by linarith)
      have := le_abs_self M1; have := abs_nonneg M2; linarith
    · have hp := hKBp x h
      rw [hXp x hp]
      refine hfin _ _ (hpε x hx' (by have := h.2.1; linarith)) ?_
      have e : a x * H x - 1 = a x * (H x - H0 x) + (NormedSpace.exp (L x) - 1) := by
        rw [mul_sub, hHB x h, ← mul_assoc, (ha.m x hp).2.1, one_mul]; abel
      rw [e]
      have h1 : ‖NormedSpace.exp (L x) - 1‖ ≤ 4 * ε :=
        (norm_exp_sub_one_le ((hLn x h).trans (by linarith))).trans (by linarith [hLn x h])
      have h2 : ‖a x * (H x - H0 x)‖ ≤ ε := by
        refine (norm_mul_le _ _).trans ((mul_le_mul (hM1 x (Or.inr h)) hHx (norm_nonneg _)
          ((norm_nonneg _).trans (hM1 x (Or.inr h)))).trans ?_)
        refine hMε M1 ?_
        have := le_abs_self M1; have := abs_nonneg M2; linarith
      exact (norm_add_le _ _).trans (by linarith)
    · have hp := hKCm x h
      rw [hXm x hp]
      refine hfin _ _ (hmε x hx' (by have := h.2; simp only [mem_setOf_eq] at this; linarith)) ?_
      have e : τ (β x) * H x - 1 = τ (β x) * (H x - H0 x) := by rw [mul_sub, hHC x h, (hβ.m x hp).1]
      rw [e]
      have h3 : ‖τ (β x)‖ ≤ M2 := by rw [hτ, AInv.norm']; exact hM2 x h
      refine (norm_mul_le _ _).trans ((mul_le_mul h3 hHx (norm_nonneg _) ((norm_nonneg _).trans h3)).trans ?_)
      refine (hMε M2 ?_).trans (by linarith)
      have := le_abs_self M2; have := abs_nonneg M1; linarith

end Glue
end Oka

end PE

section PF

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section Geom
variable {k : ℕ}

theorem diff_div {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℂ} {x : V} (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g x) (h : g x ≠ 0) : DifferentiableAt ℂ (fun x => f x / g x) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (DifferentiableAt.comp (g := fun w : ℂ => w⁻¹) x (differentiableAt_inv h) hg)

theorem RB_iff {x : Fin k → ℂ} : x ∈ RB k ↔ ∃ y : Fin k → ℝ, (x = fun i => (y i : ℂ)) ∧ ∑ i, y i ^ 2 ≤ 1 := by
  constructor
  · intro h
    exact ⟨fun i => (x i).re, funext fun i => Complex.ext rfl (by simpa using h.1 i), h.2⟩
  · rintro ⟨y, rfl, h⟩
    exact ⟨fun i => by simp, by simpa using h⟩

theorem qf_cons (a : ℂ) (w : Fin k → ℂ) : qf (Fin.cons a w : Fin (k+1) → ℂ) = a ^ 2 + qf w := by
  simp [qf, Fin.sum_univ_succ]

theorem qf_succ (z : Fin (k+1) → ℂ) : qf z = z 0 ^ 2 + qf (fun j => z j.succ) := by
  simp [qf, Fin.sum_univ_succ]

theorem qf_mul (a : ℂ) (w : Fin k → ℂ) : qf (fun j => w j * a) = qf w * a ^ 2 := by
  simp [qf, mul_pow, Finset.sum_mul]

/-- denominators of the contraction to the pole -/
noncomputable def cD (t : ℝ) (ζ : ℂ) : ℂ := (1 + t ^ 2) + (1 - t ^ 2) * ζ

/-- contraction to the pole -/
noncomputable def ct (t : ℝ) (z : Fin (k+1) → ℂ) : Fin (k+1) → ℂ :=
  Fin.cons (((1 - t ^ 2) + (1 + t ^ 2) * z 0) / cD t (z 0)) (fun j => z j.succ * (2 * t / cD t (z 0)))

theorem cD_re {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ζ : ℂ} (h : -(2/3) < ζ.re) : 1/3 ≤ (cD t ζ).re := by
  have e : (cD t ζ).re = (1 + t^2) + (1 - t^2) * ζ.re := by
    have : cD t ζ = ((1 + t^2 : ℝ) : ℂ) + ((1 - t^2 : ℝ) : ℂ) * ζ := by simp [cD]
    rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  rw [e]
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1), sq_nonneg t, mul_nonneg (show 0 ≤ 1 - t^2 by nlinarith) (show 0 ≤ ζ.re + 2/3 by linarith)]

theorem cD_norm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ζ : ℂ} (h : -(2/3) < ζ.re) : 1/3 ≤ ‖cD t ζ‖ :=
  (cD_re ht0 ht1 h).trans (Complex.re_le_norm _)

theorem cD_ne {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ζ : ℂ} (h : -(2/3) < ζ.re) : cD t ζ ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (cD_norm ht0 ht1 h))

theorem qf_ct {t : ℝ} {z : Fin (k+1) → ℂ} (hD : cD t (z 0) ≠ 0) (hq : qf z = 1) : qf (ct t z) = 1 := by
  rw [qf_succ] at hq
  have h2 : qf (fun j => z j.succ) = 1 - z 0 ^ 2 := by rw [← hq]; ring
  rw [ct, qf_cons, qf_mul, h2]
  field_simp
  simp only [cD]; ring

theorem ct_one (z : Fin (k+1) → ℂ) : ct 1 z = z := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [ct, cD, Fin.cons_zero]; push_cast; norm_num
  · simp only [ct, cD, Fin.cons_succ]; push_cast; norm_num

theorem ct_zero {z : Fin (k+1) → ℂ} (h : cD 0 (z 0) ≠ 0) : ct 0 z = Fin.cons 1 (fun _ => 0) := by
  have h' : (1 : ℂ) + z 0 ≠ 0 := by simpa [cD] using h
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [ct, cD, Fin.cons_zero]; push_cast; norm_num; exact h'
  · simp only [ct, cD, Fin.cons_succ]; push_cast; norm_num

theorem ct_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : Fin (k+1) → ℂ} (h : -(2/3) < (z 0).re) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ j, ‖z j‖ ≤ B) (j : Fin (k+1)) : ‖ct t z j‖ ≤ 9 * B := by
  have hD := cD_norm ht0 ht1 h
  have hD0 : 0 < ‖cD t (z 0)‖ := lt_of_lt_of_le (by norm_num) hD
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [ct, Fin.cons_zero, norm_div]
    rw [div_le_iff₀ hD0]
    have h1 : ‖(1 - (t:ℂ) ^ 2) + (1 + (t:ℂ) ^ 2) * z 0‖ ≤ 1 + 2 * B := by
      have e1 : (1 - (t:ℂ) ^ 2) = ((1 - t^2 : ℝ) : ℂ) := by simp
      have e2 : (1 + (t:ℂ) ^ 2) = ((1 + t^2 : ℝ) : ℂ) := by simp
      rw [e1, e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
      have := hz 0
      have h3 : (1 + t^2) * ‖z 0‖ ≤ 2 * B := mul_le_mul (by linarith) this (norm_nonneg _) (by norm_num)
      nlinarith [sq_nonneg t]
    nlinarith
  · simp only [ct, Fin.cons_succ, norm_div, norm_mul]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    have h3 : ‖(2:ℂ)‖ * t / ‖cD t (z 0)‖ ≤ 6 := by
      rw [div_le_iff₀ hD0, Complex.norm_ofNat]; nlinarith
    calc _ ≤ B * 6 := mul_le_mul (hz _) h3 (by positivity) (by linarith)
      _ ≤ _ := by linarith

theorem ct_RB {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : Fin (k+1) → ℂ} (hx : x ∈ RB (k+1)) (h : -(2/3) < (x 0).re) :
    ct t x ∈ RB (k+1) := by
  obtain ⟨y, rfl, hy⟩ := RB_iff.1 hx
  have h' : -(2/3) < y 0 := by simpa using h
  set D : ℝ := (1 + t^2) + (1 - t^2) * y 0 with hD
  have hDp : 0 < D := by
    have := cD_re ht0 ht1 h
    have e : (cD t ((fun i => (y i : ℂ)) 0)) = (D : ℂ) := by simp [cD, hD]
    rw [e, Complex.ofReal_re] at this
    linarith
  refine RB_iff.2 ⟨Fin.cons (((1 - t^2) + (1 + t^2) * y 0) / D) (fun j => y j.succ * (2 * t / D)), ?_, ?_⟩
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [ct, cD, hD]
    · simp [ct, cD, hD]
  · rw [Fin.sum_univ_succ] at hy ⊢
    simp only [Fin.cons_zero, Fin.cons_succ, mul_pow, ← Finset.sum_mul]
    have h2 : (∑ i : Fin k, y i.succ ^ 2) * (2 * t / D) ^ 2 ≤ (1 - y 0 ^ 2) * (2 * t / D)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
    field_simp
    rw [hD]; ring

theorem ct_continuousAt {p : (Fin (k+1) → ℂ) × ℝ} (h : cD p.2 (p.1 0) ≠ 0) :
    ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ => ct p.2 p.1) p := by
  have c0 : ∀ j, Continuous fun p : (Fin (k+1) → ℂ) × ℝ => p.1 j := fun j => (continuous_apply j).comp continuous_fst
  have ct' : Continuous fun p : (Fin (k+1) → ℂ) × ℝ => (p.2 : ℂ) := Complex.continuous_ofReal.comp continuous_snd
  have cd : Continuous fun p : (Fin (k+1) → ℂ) × ℝ => cD p.2 (p.1 0) := by
    simp only [cD]
    exact (continuous_const.add (ct'.pow 2)).add ((continuous_const.sub (ct'.pow 2)).mul (c0 0))
  refine continuousAt_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [ct, Fin.cons_zero]
    exact ((continuous_const.sub (ct'.pow 2)).add ((continuous_const.add (ct'.pow 2)).mul (c0 0))).continuousAt.div
      cd.continuousAt h
  · simp only [ct, Fin.cons_succ]
    exact (c0 _).continuousAt.mul ((continuous_const.mul ct').continuousAt.div cd.continuousAt h)

theorem ct_differentiableAt {t : ℝ} {z : Fin (k+1) → ℂ} (h : cD t (z 0) ≠ 0) : DifferentiableAt ℂ (ct t) z := by
  have c0 : ∀ j, Differentiable ℂ fun p : (Fin (k+1) → ℂ) => p j := fun j => differentiable_apply j
  have cd : Differentiable ℂ fun p : (Fin (k+1) → ℂ) => cD t (p 0) := by
    simp only [cD]; exact ((c0 0).const_mul _).const_add _
  refine differentiableAt_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [ct, Fin.cons_zero]
    exact diff_div (((c0 0).const_mul _).const_add _).differentiableAt cd.differentiableAt h
  · simp only [ct, Fin.cons_succ]
    exact (c0 _).differentiableAt.mul (diff_div (differentiableAt_const _) cd.differentiableAt h)

/-- square root -/
noncomputable def csq (w : ℂ) : ℂ := w ^ (((2 : ℕ) : ℂ)⁻¹)

theorem csq_sq (w : ℂ) : csq w ^ 2 = w := Complex.cpow_nat_inv_pow w two_ne_zero

theorem norm_csq_sq (w : ℂ) : ‖csq w‖ ^ 2 = ‖w‖ := by rw [← norm_pow, csq_sq]

theorem csq_ne {w : ℂ} (h : w ≠ 0) : csq w ≠ 0 := fun h' => h (by rw [← csq_sq w, h']; simp)

theorem csq_one : csq 1 = 1 := Complex.one_cpow _

theorem csq_differentiableAt {w : ℂ} (h : w ∈ Complex.slitPlane) : DifferentiableAt ℂ csq w :=
  (hasStrictDerivAt_id w).hasDerivAt.cpow_const h |>.differentiableAt

theorem csq_ofReal {x : ℝ} (hx : 0 ≤ x) : csq (x : ℂ) = ((√x : ℝ) : ℂ) := by
  rw [csq, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; norm_num

/-- the quantity under the root -/
noncomputable def rad (s : ℝ) (ζ : ℂ) : ℂ := 1 - (s * ζ) ^ 2

theorem rad_re {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {ζ : ℂ} (h : |ζ.re| ≤ 1/2) : 3/4 ≤ (rad s ζ).re := by
  have e : (rad s ζ).re = 1 - (s * ζ.re)^2 + (s * ζ.im)^2 := by
    simp [rad, pow_two]; ring
  rw [e]
  have h1 : ζ.re ^ 2 ≤ 1/4 := by rw [← sq_abs]; nlinarith [abs_nonneg ζ.re]
  have h2 : s^2 ≤ 1 := by nlinarith
  have : (s * ζ.re)^2 ≤ 1/4 := by rw [mul_pow]; nlinarith [sq_nonneg s, sq_nonneg ζ.re]
  nlinarith [sq_nonneg (s * ζ.im)]

theorem rad_slit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {ζ : ℂ} (h : |ζ.re| ≤ 1/2) : rad s ζ ∈ Complex.slitPlane :=
  Or.inl (lt_of_lt_of_le (by norm_num) (rad_re hs0 hs1 h))

theorem rad_ne {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {ζ : ℂ} (h : |ζ.re| ≤ 1/2) : csq (rad s ζ) ≠ 0 :=
  csq_ne (Complex.slitPlane_ne_zero (rad_slit hs0 hs1 h))

theorem rad_norm_ge {ζ : ℂ} (h : |ζ.re| ≤ 1/2) : 3/4 ≤ ‖csq (rad 1 ζ)‖ := by
  have h1 := norm_csq_sq (rad 1 ζ)
  have h2 := (rad_re zero_le_one le_rfl h).trans (Complex.re_le_norm _)
  by_contra h3
  push Not at h3
  nlinarith [norm_nonneg (csq (rad 1 ζ))]

theorem rad_norm_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ζ : ℂ) : ‖csq (rad s ζ)‖ ≤ 1 + ‖ζ‖ := by
  have h1 := norm_csq_sq (rad s ζ)
  have h2 : ‖rad s ζ‖ ≤ 1 + ‖ζ‖ ^ 2 := by
    rw [rad]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    have : s * ‖ζ‖ ≤ ‖ζ‖ := by nlinarith [norm_nonneg ζ]
    have h3 : 0 ≤ s * ‖ζ‖ := by positivity
    nlinarith
  by_contra h3
  push Not at h3
  nlinarith [norm_nonneg ζ]

/-- the contraction of the band to the equator -/
noncomputable def rt (s : ℝ) (z : Fin (k+1) → ℂ) : Fin (k+1) → ℂ :=
  Fin.cons (s * z 0) (fun j => z j.succ * (csq (rad s (z 0)) / csq (rad 1 (z 0))))

/-- the projection to the equator -/
noncomputable def eqp (z : Fin (k+1) → ℂ) : Fin k → ℂ := fun j => z j.succ * (1 / csq (rad 1 (z 0)))

theorem rt_zero (z : Fin (k+1) → ℂ) : rt 0 z = Fin.cons 0 (eqp z) := by
  have : csq (rad 0 (z 0)) = 1 := by rw [rad]; simp [csq_one]
  rw [rt, this]; simp only [Complex.ofReal_zero, zero_mul]; rfl

theorem rt_one {z : Fin (k+1) → ℂ} (h : |(z 0).re| ≤ 1/2) : rt 1 z = z := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [rt]
  · simp only [rt, Fin.cons_succ]; rw [div_self (rad_ne zero_le_one le_rfl h), mul_one]

theorem qf_eqp {z : Fin (k+1) → ℂ} (h : |(z 0).re| ≤ 1/2) (hq : qf z = 1) : qf (eqp z) = 1 := by
  rw [qf_succ] at hq
  have h2 : qf (fun j => z j.succ) = 1 - z 0 ^ 2 := by rw [← hq]; ring
  have h3 := rad_ne zero_le_one le_rfl h
  show qf (fun j => z j.succ * (1 / csq (rad 1 (z 0)))) = 1
  rw [qf_mul, h2, div_pow, csq_sq]
  have h4 : rad 1 (z 0) ≠ 0 := Complex.slitPlane_ne_zero (rad_slit zero_le_one le_rfl h)
  have h5 : rad 1 (z 0) = 1 - z 0 ^ 2 := by simp [rad]
  rw [← h5]; field_simp

theorem qf_rt {s : ℝ} {z : Fin (k+1) → ℂ} (h : |(z 0).re| ≤ 1/2) (hq : qf z = 1) : qf (rt s z) = 1 := by
  rw [qf_succ] at hq
  have h2 : qf (fun j => z j.succ) = 1 - z 0 ^ 2 := by rw [← hq]; ring
  have h4 : rad 1 (z 0) ≠ 0 := Complex.slitPlane_ne_zero (rad_slit zero_le_one le_rfl h)
  have h5 : 1 - z 0 ^ 2 = rad 1 (z 0) := by simp [rad]
  rw [rt, qf_cons, qf_mul, h2, div_pow, csq_sq, csq_sq, h5]
  field_simp
  rw [rad]; ring

theorem eqp_bound {z : Fin (k+1) → ℂ} (h : |(z 0).re| ≤ 1/2) {B : ℝ} (hB : 1 ≤ B) (hz : ∀ j, ‖z j‖ ≤ B) (j : Fin k) :
    ‖eqp z j‖ ≤ 4 * B ^ 2 := by
  have h1 := rad_norm_ge h
  rw [eqp, norm_mul, norm_div, norm_one]
  have h2 : 1 / ‖csq (rad 1 (z 0))‖ ≤ 4/3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc _ ≤ B * (4/3) := mul_le_mul (hz _) h2 (by positivity) (by linarith)
    _ ≤ _ := by nlinarith

theorem rt_bound {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : Fin (k+1) → ℂ} (h : |(z 0).re| ≤ 1/2) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ j, ‖z j‖ ≤ B) (j : Fin (k+1)) : ‖rt s z j‖ ≤ 4 * B ^ 2 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [rt, Fin.cons_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [hz 0, norm_nonneg (z 0)]
  · have h1 := rad_norm_ge h
    have h3 := rad_norm_le hs0 hs1 (z 0)
    have h4 := hz 0
    simp only [rt, Fin.cons_succ]
    rw [norm_mul, norm_div]
    have h2 : ‖csq (rad s (z 0))‖ / ‖csq (rad 1 (z 0))‖ ≤ 4 * B := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc _ ≤ B * (4 * B) := mul_le_mul (hz _) h2 (by positivity) (by linarith)
      _ ≤ _ := by nlinarith

theorem eqp_RB {x : Fin (k+1) → ℂ} (hx : x ∈ RB (k+1)) (h : |(x 0).re| ≤ 1/2) : eqp x ∈ RB k := by
  obtain ⟨y, rfl, hy⟩ := RB_iff.1 hx
  have h0 : |y 0| ≤ 1/2 := by simpa using h
  have h1 : y 0 ^ 2 ≤ 1/4 := by rw [← sq_abs]; nlinarith [abs_nonneg (y 0)]
  have e : csq (rad 1 (y 0 : ℂ)) = ((√(1 - y 0 ^ 2) : ℝ) : ℂ) := by
    rw [← csq_ofReal (by linarith)]; simp [rad]
  refine RB_iff.2 ⟨fun j => y j.succ * (1 / √(1 - y 0 ^ 2)), ?_, ?_⟩
  · funext j
    simp only [eqp]; rw [e]; push_cast; rfl
  · rw [Fin.sum_univ_succ] at hy
    simp only [mul_pow, ← Finset.sum_mul]
    rw [div_pow, Real.sq_sqrt (by linarith), one_pow, mul_one_div, div_le_one (by linarith)]
    linarith

theorem rt_RB {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {x : Fin (k+1) → ℂ} (hx : x ∈ RB (k+1)) (h : |(x 0).re| ≤ 1/2) :
    rt s x ∈ RB (k+1) := by
  obtain ⟨y, rfl, hy⟩ := RB_iff.1 hx
  have h0 : |y 0| ≤ 1/2 := by simpa using h
  have h1 : y 0 ^ 2 ≤ 1/4 := by rw [← sq_abs]; nlinarith [abs_nonneg (y 0)]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h2 : (s * y 0) ^ 2 ≤ 1/4 := by rw [mul_pow]; nlinarith [sq_nonneg s, sq_nonneg (y 0)]
  have e : csq (rad 1 (y 0 : ℂ)) = ((√(1 - y 0 ^ 2) : ℝ) : ℂ) := by
    rw [← csq_ofReal (by linarith)]; simp [rad]
  have e' : csq (rad s (y 0 : ℂ)) = ((√(1 - (s * y 0) ^ 2) : ℝ) : ℂ) := by
    rw [← csq_ofReal (by linarith)]; simp [rad]
  refine RB_iff.2 ⟨Fin.cons (s * y 0) fun j => y j.succ * (√(1 - (s * y 0) ^ 2) / √(1 - y 0 ^ 2)), ?_, ?_⟩
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [rt]
    · simp only [rt, Fin.cons_succ]; rw [e, e']; push_cast; rfl
  · rw [Fin.sum_univ_succ] at hy ⊢
    simp only [Fin.cons_zero, Fin.cons_succ, mul_pow, ← Finset.sum_mul]
    rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have h3 : (∑ i : Fin k, y i.succ ^ 2) * ((1 - (s * y 0)^2) / (1 - y 0 ^ 2)) ≤
        (1 - y 0 ^ 2) * ((1 - (s * y 0)^2) / (1 - y 0 ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) (by linarith))
    rw [mul_div_cancel₀ _ (by linarith : (1 - y 0 ^ 2) ≠ 0)] at h3
    rw [← mul_pow]; linarith

theorem rad_continuous : Continuous fun p : ℂ × ℝ => rad p.2 p.1 := by
  simp only [rad]
  exact continuous_const.sub (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).pow 2)

theorem rt_continuousAt {p : (Fin (k+1) → ℂ) × ℝ} (h : |(p.1 0).re| ≤ 1/2) (h0 : 0 ≤ p.2) (h1 : p.2 ≤ 1) :
    ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ => rt p.2 p.1) p := by
  have c0 : ∀ j, Continuous fun p : (Fin (k+1) → ℂ) × ℝ => p.1 j := fun j => (continuous_apply j).comp continuous_fst
  have ct' : Continuous fun p : (Fin (k+1) → ℂ) × ℝ => (p.2 : ℂ) := Complex.continuous_ofReal.comp continuous_snd
  have r1 : ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ => csq (rad p.2 (p.1 0))) p :=
    ContinuousAt.comp (g := csq) (f := fun p : (Fin (k+1) → ℂ) × ℝ => rad p.2 (p.1 0))
      (csq_differentiableAt (rad_slit h0 h1 h)).continuousAt
      (rad_continuous.comp ((c0 0).prodMk continuous_snd)).continuousAt
  have r2 : ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ => csq (rad 1 (p.1 0))) p :=
    ContinuousAt.comp (g := csq) (f := fun p : (Fin (k+1) → ℂ) × ℝ => rad 1 (p.1 0))
      (csq_differentiableAt (rad_slit zero_le_one le_rfl h)).continuousAt
      (rad_continuous.comp ((c0 0).prodMk continuous_const)).continuousAt
  refine continuousAt_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [rt, Fin.cons_zero]
    exact (ct'.mul (c0 0)).continuousAt
  · simp only [rt, Fin.cons_succ]
    exact (c0 _).continuousAt.mul (r1.div r2 (rad_ne zero_le_one le_rfl h))

theorem rad_differentiable (s : ℝ) : Differentiable ℂ (rad s) := by
  have : Differentiable ℂ fun ζ : ℂ => (1:ℂ) - (s * ζ) ^ 2 := by fun_prop
  exact this

theorem rt_differentiableAt {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {z : Fin (k+1) → ℂ} (h : |(z 0).re| ≤ 1/2) :
    DifferentiableAt ℂ (rt s) z := by
  have c0 : ∀ j, Differentiable ℂ fun p : (Fin (k+1) → ℂ) => p j := fun j => differentiable_apply j
  have r : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → DifferentiableAt ℂ (fun p : (Fin (k+1) → ℂ) => csq (rad s (p 0))) z :=
    fun s h0 h1 => DifferentiableAt.comp (g := csq) z (csq_differentiableAt (rad_slit h0 h1 h))
      ((rad_differentiable s).comp (c0 0)).differentiableAt
  refine differentiableAt_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [rt, Fin.cons_zero]
    exact ((c0 0).const_mul _).differentiableAt
  · simp only [rt, Fin.cons_succ]
    exact (c0 _).differentiableAt.mul (diff_div (r s h0 h1) (r 1 zero_le_one le_rfl) (rad_ne zero_le_one le_rfl h))

theorem eqp_differentiableAt {z : Fin (k+1) → ℂ} (h : |(z 0).re| ≤ 1/2) : DifferentiableAt ℂ eqp z := by
  have c0 : ∀ j, Differentiable ℂ fun p : (Fin (k+1) → ℂ) => p j := fun j => differentiable_apply j
  have r : DifferentiableAt ℂ (fun p : (Fin (k+1) → ℂ) => csq (rad 1 (p 0))) z :=
    DifferentiableAt.comp (g := csq) z (csq_differentiableAt (rad_slit zero_le_one le_rfl h))
      ((rad_differentiable 1).comp (c0 0)).differentiableAt
  refine differentiableAt_pi.2 fun j => ?_
  simp only [eqp]
  exact (c0 _).differentiableAt.mul (diff_div (differentiableAt_const _) r (rad_ne zero_le_one le_rfl h))

end Geom
end Oka

end PF

section PG

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


/-- open polydisc -/
def Pl (k : ℕ) (R : ℝ) : Set (Fin k → ℂ) := {z | ∀ i, ‖z i‖ < R}

theorem isOpen_Pl (k : ℕ) (R : ℝ) : IsOpen (Pl k R) := by
  have e : Pl k R = ⋂ i, {z | ‖z i‖ < R} := by ext; simp [Pl]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

theorem Pl_mono {k : ℕ} {R R' : ℝ} (h : R ≤ R') : Pl k R ⊆ Pl k R' := fun _ hz i => (hz i).trans_le h

theorem RB_sub_Pl {k : ℕ} {R : ℝ} (h : 1 < R) : RB k ⊆ Pl k R := fun _ hx i => (RB_norm hx i).trans_lt h

theorem smul_mem_Pl {k : ℕ} {R : ℝ} {z : Fin k → ℂ} (hz : z ∈ Pl k R) (s : unitInterval) : ((s : ℝ) : ℂ) • z ∈ Pl k R := fun i => by
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt (hz i)

theorem smul_mem_RB {k : ℕ} {x : Fin k → ℂ} (hx : x ∈ RB k) (s : unitInterval) : ((s : ℝ) : ℂ) • x ∈ RB k := by
  obtain ⟨y, rfl, hy⟩ := RB_iff.1 hx
  refine RB_iff.2 ⟨fun i => s * y i, by funext i; simp, ?_⟩
  simp only [mul_pow, ← Finset.mul_sum]
  have h1 : (s:ℝ)^2 ≤ 1 := by nlinarith [s.2.1, s.2.2]
  have h2 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [sq_nonneg (s:ℝ)]

theorem zero_mem_RB (k : ℕ) : (0 : Fin k → ℂ) ∈ RB k := ⟨fun i => by simp, by simp⟩

section Alg
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem small_mul {x y : A} {a b : ℝ} (ha : a ≤ 1) (hx : ‖x - 1‖ ≤ a) (hy : ‖y - 1‖ ≤ b) :
    ‖x * y - 1‖ ≤ a + 2 * b := by
  have hb : 0 ≤ b := (norm_nonneg _).trans hy
  have := norm_one_add_mul hx hy
  nlinarith

theorem small_t (T : AInv A) (x : A) : ‖T.t x - 1‖ = ‖x - 1‖ := by
  rw [← T.norm' (x - 1), map_sub, T.one']

theorem t_mul_const {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {h Z0 : A} (hh : h ∈ Grp T J) (hZ : h * Z0 = Z0) :
    T.t h * Z0 = Z0 := by
  conv_lhs => rw [← hZ]
  rw [← mul_assoc, hh.1, one_mul]

variable {T : AInv A} {J : NonUnitalSubalgebra ℂ A}

theorem Grp_mul_exp_neg {h : A} (hs : ‖1 - h‖ < 1) : h * NormedSpace.exp (-lg h) = 1 := by
  conv_lhs => rw [← exp_lg hs]
  rw [exp_lg hs]
  have := banachExp_add_of_commute (Commute.neg_right (Commute.refl (lg h)))
  rw [add_neg_cancel, NormedSpace.exp_zero, exp_lg hs] at this
  exact this.symm

/-- the radial path of a group valued function -/
theorem radial_path (hJ : IsClosed (J : Set A)) {k : ℕ} {R : ℝ} (hR : 1 < R) {κ : (Fin k → ℂ) → A}
    (hκ : DifferentiableOn ℂ κ (Pl k R)) (hκG : ∀ z ∈ Pl k R, κ z ∈ Grp T J) (h0 : ‖κ 0 - 1‖ ≤ 1/4) :
    ∃ p : (Fin k → ℂ) → C(unitInterval, A), DifferentiableOn ℂ p (Pl k R) ∧ (∀ z ∈ Pl k R, p z ∈ Gc T J) ∧
      (∀ z ∈ Pl k R, p z 1 = κ z) ∧
      (∀ Z0, (∀ z ∈ Pl k R, κ z * Z0 = Z0) → ∀ z ∈ Pl k R, p z * cst Z0 = cst Z0) ∧
      ∀ δ, δ ≤ 1/4 → (∀ x ∈ RB k, ‖κ x - 1‖ ≤ δ) → ∀ x ∈ RB k, ‖p x - 1‖ ≤ 6 * δ := by
  have h0m : (0 : Fin k → ℂ) ∈ Pl k R := RB_sub_Pl hR (zero_mem_RB k)
  have h0' : ‖1 - κ 0‖ ≤ 1/4 := by rw [norm_sub_rev]; exact h0
  set ℓ := lg (κ 0) with hℓ
  have hℓL : ℓ ∈ Lie T J := lg_mem_Lie hJ (hκG 0 h0m) h0'
  set γ : unitInterval → A := fun s => NormedSpace.exp ((-(1 - (s:ℝ)) : ℂ) • ℓ) with hγ
  have hγc : Continuous γ := by
    have : Continuous fun s : unitInterval => ((-(1 - (s:ℝ)) : ℂ) • ℓ) := by fun_prop
    exact differentiable_exp.continuous.comp this
  have hγG : ∀ s, γ s ∈ Grp T J := fun s => exp_mem_Grp hJ ((Lie T J).smul_mem _ hℓL)
  have hsm : ContinuousOn (fun p : (Fin k → ℂ) × unitInterval => ((p.2 : ℝ) : ℂ) • p.1) (Pl k R ×ˢ univ) := by
    have : Continuous fun p : (Fin k → ℂ) × unitInterval => ((p.2 : ℝ) : ℂ) • p.1 := by fun_prop
    exact this.continuousOn
  obtain ⟨p, hpd, hp⟩ := exists_family (X := unitInterval) (isOpen_Pl k R) (G := fun z s => κ (((s:ℝ):ℂ) • z) * γ s)
    ((hκ.continuousOn.comp hsm fun p hp => smul_mem_Pl hp.1 p.2).mul (hγc.comp continuous_snd).continuousOn)
    (fun s => (hκ.comp ((differentiable_id.const_smul (((s:ℝ):ℂ))).differentiableOn)
      fun z hz => smul_mem_Pl hz s).mul_const _)
  have hG : ∀ z ∈ Pl k R, ∀ s, p z s ∈ Grp T J := fun z hz s => by
    rw [hp z hz]; exact mul_mem_Grp (hκG _ (smul_mem_Pl hz s)) (hγG s)
  refine ⟨p, hpd, fun z hz => mem_Grp_cm.2 ⟨?_, hG z hz⟩, ?_, ?_, ?_⟩
  · rintro _ rfl
    rw [hp z hz]
    have e : γ 0 = NormedSpace.exp (-ℓ) := by simp [hγ]
    rw [e]; simp only [Icc.coe_zero, Complex.ofReal_zero, zero_smul]
    exact Grp_mul_exp_neg (h0'.trans_lt (by norm_num))
  · intro z hz
    rw [hp z hz]; simp [hγ]
  · intro Z0 hZ0 z hz
    ext s
    change p z s * Z0 = Z0
    rw [hp z hz, mul_assoc]
    have : ((-(1 - (s:ℝ)) : ℂ) • ℓ) * Z0 = 0 := by
      rw [smul_mul_assoc, hℓ, lg_mul_eq_zero (h0'.trans_lt (by norm_num)) (hZ0 0 h0m), smul_zero]
    rw [hγ]; simp only []
    rw [exp_mul_eq this, hZ0 _ (smul_mem_Pl hz s)]
  · intro δ hδ hb x hx
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hb x hx)
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    change ‖p x s - 1‖ ≤ _
    have hxP : x ∈ Pl k R := RB_sub_Pl hR hx
    rw [hp x hxP]
    have h1 := hb _ (smul_mem_RB hx s)
    have h2 : ‖ℓ‖ ≤ 2 * δ := by
      have h3 := hb 0 (zero_mem_RB k)
      have h4 : ‖1 - κ 0‖ ≤ δ := by rw [norm_sub_rev]; exact h3
      exact (norm_lg_le (h0'.trans (by norm_num))).trans (by linarith)
    have h3 : ‖((-(1 - (s:ℝ)) : ℂ) • ℓ)‖ ≤ 2 * δ := by
      have e : (-(1 - (s:ℝ)) : ℂ) = ((-(1 - (s:ℝ)) : ℝ) : ℂ) := by simp
      rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [s.2.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])).trans h2
    have h4 : ‖γ s - 1‖ ≤ 4 * δ := (norm_exp_sub_one_le (h3.trans (by linarith))).trans (by linarith)
    have := norm_one_add_mul h1 h4
    nlinarith

end Alg

universe u

/-- the extension property on the quadric of dimension `k` -/
def EP (k : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, ∃ R' : ℝ, R ≤ R' ∧ 1 < R' ∧
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : AInv A) (J : NonUnitalSubalgebra ℂ A),
    IsClosed (J : Set A) → (∀ b ∈ J, T.t b ∈ J) → ∀ f : (Fin k → ℂ) → A, DifferentiableOn ℂ f (Pl k R') →
    (∀ z ∈ Pl k R', f z - 1 ∈ J) → (∀ z ∈ Pl k R', qf z = 1 → f z ∈ Grp T J) → (∀ x ∈ RB k, ‖f x - 1‖ ≤ δ) →
    ∃ h : (Fin k → ℂ) → A, DifferentiableOn ℂ h (Pl k R) ∧ (∀ z ∈ Pl k R, h z ∈ Grp T J) ∧
      (∀ z ∈ Pl k R, qf z = 1 → h z = f z) ∧ ∀ x ∈ RB k, ‖h x - 1‖ ≤ ε

/-- paths of group valued functions which are `1` on the quadric -/
theorem equator_path {k : ℕ} (hE : EP.{u} k) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, ∃ R' : ℝ, R ≤ R' ∧ 1 < R' ∧
    ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : AInv A) (J : NonUnitalSubalgebra ℂ A),
    IsClosed (J : Set A) → (∀ b ∈ J, T.t b ∈ J) → ∀ κ : (Fin k → ℂ) → A, DifferentiableOn ℂ κ (Pl k R') →
    (∀ z ∈ Pl k R', κ z ∈ Grp T J) → (∀ z ∈ Pl k R', qf z = 1 → κ z = 1) → (∀ x ∈ RB k, ‖κ x - 1‖ ≤ δ) →
    ∃ C : (Fin k → ℂ) → C(unitInterval, A), DifferentiableOn ℂ C (Pl k R) ∧ (∀ z ∈ Pl k R, C z ∈ Gc T J) ∧
      (∀ z ∈ Pl k R, C z 1 = κ z) ∧ (∀ z ∈ Pl k R, qf z = 1 → C z = 1) ∧ ∀ x ∈ RB k, ‖C x - 1‖ ≤ ε := by
  obtain ⟨δ₁, hδ₁, hE1⟩ := hE (ε/3) (by positivity)
  refine ⟨min (1/6) (min (δ₁/7) (ε/18)), by positivity, fun R => ?_⟩
  obtain ⟨R', hRR, hR1, hE2⟩ := hE1 R
  refine ⟨R', hRR, hR1, fun A _ _ _ T J hJ hT κ hκ hκG hκQ hκn => ?_⟩
  set δ := min (1/6) (min (δ₁/7) (ε/18)) with hδ
  have d1 : δ ≤ 1/6 := min_le_left _ _
  have d2 : δ ≤ δ₁/7 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ ε/18 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨p, hpd, hpG, hp1, -, hpn⟩ := radial_path hJ hR1 hκ hκG ((hκn 0 (zero_mem_RB k)).trans (by linarith))
  have hpn' := hpn δ (by linarith) hκn
  obtain ⟨q, hqd, hq⟩ := exists_family (X := unitInterval) (isOpen_Pl k R') (G := fun z s => ((s:ℝ):ℂ) • (κ z - 1))
    ((by fun_prop : Continuous fun p : (Fin k → ℂ) × unitInterval => ((p.2:ℝ):ℂ)).continuousOn.smul
      ((hκ.continuousOn.comp continuousOn_fst fun p hp => hp.1).sub continuousOn_const))
    (fun s => (hκ.sub_const 1).const_smul ((s:ℝ):ℂ))
  have a1 : ∀ z ∈ Pl k R', p z - q z - 1 ∈ JX J unitInterval {0, 1} := by
    intro z hz
    have h1 := mem_Grp_cm.1 (hpG z hz)
    refine mem_JX.2 ⟨?_, fun s => ?_⟩
    · rintro s (rfl | rfl)
      · change p z 0 - q z 0 - 1 = 0
        rw [h1.1 0 rfl, hq z hz]; simp
      · change p z 1 - q z 1 - 1 = 0
        rw [hp1 z hz, hq z hz]; simp
    · change p z s - q z s - 1 ∈ J
      rw [hq z hz, sub_right_comm]
      exact J.sub_mem (h1.2 s).2.2 (J.smul_mem _ (hκG z hz).2.2)
  have a2 : ∀ z ∈ Pl k R', qf z = 1 → p z - q z ∈ Grp (T.cm unitInterval) (JX J unitInterval {0, 1}) := by
    intro z hz hQ
    have h1 := mem_Grp_cm.1 (hpG z hz)
    have h2 : q z = 0 := by ext s; rw [hq z hz, hκQ z hz hQ]; simp
    rw [h2, sub_zero]
    refine mem_Grp_cm.2 ⟨?_, h1.2⟩
    rintro s (rfl | rfl)
    · exact h1.1 0 rfl
    · rw [hp1 z hz, hκQ z hz hQ]
  have a3 : ∀ x ∈ RB k, ‖p x - q x - 1‖ ≤ δ₁ := by
    intro x hx
    have hxP := RB_sub_Pl hR1 hx
    have h1 : ‖q x‖ ≤ δ := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
      rw [hq x hxP, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans (hκn x hx)
    have h2 := hpn' x hx
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨m, hmd, hmG, hmQ, hmn⟩ := hE2 C(unitInterval, A) (T.cm unitInterval) (JX J unitInterval {0, 1}) (isClosed_JX hJ _ _) (stable_JX hT _ _)
    (fun z => p z - q z) (hpd.sub hqd) a1 a2 a3
  refine ⟨fun z => p z * (T.cm unitInterval).t (m z), (hpd.mono (Pl_mono hRR)).mul
    ((T.cm unitInterval).t.differentiable.comp_differentiableOn hmd), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 := mem_Grp_cm.1 (hmG z hz)
    exact mul_mem_Grp (hpG z (Pl_mono hRR hz)) (inv_mem_Grp (stable_JX hT _ _)
      (mem_Grp_cm.2 ⟨fun x hx => h1.1 x (Or.inl hx), h1.2⟩))
  · intro z hz
    have h1 := (mem_Grp_cm.1 (hmG z hz)).1 1 (Or.inr rfl)
    change p z 1 * T.t (m z 1) = κ z
    rw [h1, T.one', mul_one, hp1 z (Pl_mono hRR hz)]
  · intro z hz hQ
    have hz' := Pl_mono hRR hz
    have h1 : q z = 0 := by
      ext s; rw [hq z hz', hκQ z hz' hQ]; simp
    have h2 : m z = p z := by rw [hmQ z hz hQ, h1, sub_zero]
    change p z * (T.cm unitInterval).t (m z) = 1
    rw [h2]; exact (hpG z hz').2.1
  · intro x hx
    have h1 := hpn' x hx
    have h2 := hmn x hx
    rw [← small_t (T.cm unitInterval)] at h2
    have := small_mul (by linarith) h1 h2
    linarith

end Oka

end PG

section PH

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka

universe u

/-- the strip -/
def StB (k : ℕ) (B : ℝ) : Set (Fin (k+1) → ℂ) := {z | |(z 0).re| < 1/2 ∧ ∀ j, ‖z j‖ < B}

theorem isOpen_StB (k : ℕ) (B : ℝ) : IsOpen (StB k B) :=
  (isOpen_lt (Complex.continuous_re.comp (continuous_apply 0)).abs continuous_const).inter (isOpen_Pl (k+1) B)

theorem StB_mono {k : ℕ} {B B' : ℝ} (h : B ≤ B') : StB k B ⊆ StB k B' := fun _ hz => ⟨hz.1, fun j => (hz.2 j).trans_le h⟩

theorem rt_mem_StB {k : ℕ} {B B' : ℝ} (hB : 1 ≤ B) (h : 4 * B ^ 2 < B') {z : Fin (k+1) → ℂ} (hz : z ∈ StB k B) (s : unitInterval) :
    rt s z ∈ StB k B' := by
  refine ⟨?_, fun j => (rt_bound s.2.1 s.2.2 hz.1.le hB (fun j => (hz.2 j).le) j).trans_lt h⟩
  have e : (rt (s:ℝ) z 0).re = s * (z 0).re := by simp [rt]
  rw [e, abs_mul, abs_of_nonneg s.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans_lt hz.1

theorem eqp_mem_Pl {k : ℕ} {B B' : ℝ} (hB : 1 ≤ B) (h : 4 * B ^ 2 < B') {z : Fin (k+1) → ℂ} (hz : z ∈ StB k B) :
    eqp z ∈ Pl k B' := fun j => (eqp_bound hz.1.le hB (fun j => (hz.2 j).le) j).trans_lt h

theorem cons_mem_StB {k : ℕ} {B : ℝ} (hB : 0 < B) {w : Fin k → ℂ} (hw : w ∈ Pl k B) :
    (Fin.cons 0 w : Fin (k+1) → ℂ) ∈ StB k B :=
  ⟨by simp, fun j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp [hB, hw _]⟩

theorem cons_mem_RB {k : ℕ} {w : Fin k → ℂ} (hw : w ∈ RB k) : (Fin.cons 0 w : Fin (k+1) → ℂ) ∈ RB (k+1) := by
  obtain ⟨y, rfl, hy⟩ := RB_iff.1 hw
  refine RB_iff.2 ⟨Fin.cons 0 y, ?_, ?_⟩
  · funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
  · rw [Fin.sum_univ_succ]; simpa using hy

theorem differentiable_cons {k : ℕ} : Differentiable ℂ fun w : Fin k → ℂ => (Fin.cons 0 w : Fin (k+1) → ℂ) := by
  refine differentiable_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; exact differentiable_const _
  · simp only [Fin.cons_succ]; exact differentiable_apply j

theorem cst_small {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {a : A} {δ : ℝ} (h : ‖a - 1‖ ≤ δ) : ‖cst a - 1‖ ≤ δ :=
  (ContinuousMap.norm_le _ ((norm_nonneg _).trans h)).2 fun _ => h

/-- paths on the strip -/
theorem strip_path {k : ℕ} (hE : EP.{u} k) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, ∃ B' : ℝ, B ≤ B' ∧ 1 < B' ∧
    ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : AInv A) (J : NonUnitalSubalgebra ℂ A),
    IsClosed (J : Set A) → (∀ b ∈ J, T.t b ∈ J) → ∀ (c' : (Fin (k+1) → ℂ) → A) (m : (Fin k → ℂ) → A),
    DifferentiableOn ℂ c' (StB k B') → (∀ z ∈ StB k B', c' z ∈ Grp T J) →
    DifferentiableOn ℂ m (Pl k B') → (∀ w ∈ Pl k B', m w ∈ Grp T J) →
    (∀ w ∈ Pl k B', qf w = 1 → c' (Fin.cons 0 w) = m w) →
    (∀ x ∈ RB (k+1), |(x 0).re| ≤ 1/4 → ‖c' x - 1‖ ≤ δ) → (∀ x ∈ RB k, ‖m x - 1‖ ≤ δ) →
    ∃ c : (Fin (k+1) → ℂ) → C(unitInterval, A), DifferentiableOn ℂ c (StB k B) ∧ (∀ z ∈ StB k B, c z ∈ Gc T J) ∧
      (∀ z ∈ StB k B, c z 1 = c' z) ∧
      (∀ Z0, (∀ z ∈ StB k B', qf z = 1 → c' z * Z0 = Z0) → (∀ w ∈ Pl k B', m w * Z0 = Z0) →
        ∀ z ∈ StB k B, qf z = 1 → c z * cst Z0 = cst Z0) ∧
      ∀ x ∈ RB (k+1), |(x 0).re| ≤ 1/4 → x ∈ StB k B → ‖c x - 1‖ ≤ ε := by
  obtain ⟨δ₁, hδ₁, hQ1⟩ := equator_path hE (show 0 < min (ε/4) (1/8) by positivity)
  refine ⟨min (1/30) (min (δ₁/3) (ε/30)), by positivity, fun B => ?_⟩
  set δ := min (1/30) (min (δ₁/3) (ε/30)) with hδ
  have d1 : δ ≤ 1/30 := min_le_left _ _
  have d2 : δ ≤ δ₁/3 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ ε/30 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := by positivity
  set B0 := max B 1 with hB0
  have hB01 : 1 ≤ B0 := le_max_right _ _
  have hBB : B ≤ B0 := le_max_left _ _
  obtain ⟨B', hRB, hB1, hQ2⟩ := hQ1 (4 * B0 ^ 2 + 1)
  have hlt : 4 * B0 ^ 2 < B' := by linarith
  refine ⟨B', hBB.trans (by nlinarith), hB1, fun A _ _ _ T J hJ hT c' m hc hcG hm hmG hcm hcn hmn => ?_⟩
  have hB'0 : 0 < B' := by linarith
  -- the equator part
  have hcons : ∀ w ∈ Pl k B', (Fin.cons 0 w : Fin (k+1) → ℂ) ∈ StB k B' := fun w hw => cons_mem_StB hB'0 hw
  have hc0d : DifferentiableOn ℂ (fun w : Fin k → ℂ => c' (Fin.cons 0 w)) (Pl k B') :=
    hc.comp differentiable_cons.differentiableOn hcons
  obtain ⟨C, hCd, hCG, hC1, hCQ, hCn⟩ := hQ2 A T J hJ hT (fun w => c' (Fin.cons 0 w) * T.t (m w))
    (hc0d.mul (T.t.differentiable.comp_differentiableOn hm))
    (fun w hw => mul_mem_Grp (hcG _ (hcons w hw)) (inv_mem_Grp hT (hmG w hw)))
    (fun w hw hq => by rw [hcm w hw hq]; exact (hmG w hw).2.1)
    (fun x hx => by
      have h1 := hcn _ (cons_mem_RB hx) (by simp)
      have h2 := hmn x hx
      rw [← small_t T] at h2
      exact (small_mul (by linarith) h1 h2).trans (by linarith))
  obtain ⟨p, hpd, hpG, hp1, hpZ, hpn⟩ := radial_path hJ hB1 hm hmG ((hmn 0 (zero_mem_RB k)).trans (by linarith))
  have hpn' := hpn δ (by linarith) hmn
  obtain ⟨F, hFd, hF⟩ := exists_family (X := unitInterval) (isOpen_StB k B0) (G := fun z s => c' (rt (s:ℝ) z))
    (by
      refine hc.continuousOn.comp ?_ fun p hp => rt_mem_StB hB01 hlt hp.1 p.2
      intro p hp
      have h1 := rt_continuousAt (p := (p.1, (p.2:ℝ))) hp.1.1.le p.2.2.1 p.2.2.2
      exact (ContinuousAt.comp (g := fun p : (Fin (k+1) → ℂ) × ℝ => rt p.2 p.1)
        (f := fun p : (Fin (k+1) → ℂ) × unitInterval => (p.1, (p.2:ℝ))) h1 (by fun_prop)).continuousWithinAt)
    (fun s => hc.comp (fun z hz => (rt_differentiableAt s.2.1 s.2.2 hz.1.le).differentiableWithinAt)
      fun z hz => rt_mem_StB hB01 hlt hz s)
  have hr0 : ∀ z ∈ StB k B0, rt 0 z ∈ StB k B' := fun z hz => by simpa using rt_mem_StB hB01 hlt hz 0
  have hm0 := StB_mono (k := k) hBB
  have hep : ∀ z ∈ StB k B0, eqp z ∈ Pl k (4 * B0^2 + 1) := fun z hz => eqp_mem_Pl hB01 (by linarith) hz
  have hep' : ∀ z ∈ StB k B0, eqp z ∈ Pl k B' := fun z hz => eqp_mem_Pl hB01 hlt hz
  have hepd : DifferentiableOn ℂ (eqp : (Fin (k+1) → ℂ) → _) (StB k B0) := fun z hz =>
    (eqp_differentiableAt hz.1.le).differentiableWithinAt
  have hr0d : DifferentiableOn ℂ (rt 0 : (Fin (k+1) → ℂ) → _) (StB k B0) := fun z hz =>
    (rt_differentiableAt le_rfl zero_le_one hz.1.le).differentiableWithinAt
  refine ⟨fun z => F z * cst (T.t (c' (rt 0 z))) * C (eqp z) * p (eqp z), ?_, ?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.mono ?_ hm0
    exact ((hFd.mul ((cstL (A := A)).differentiable.comp_differentiableOn
      (T.t.differentiable.comp_differentiableOn (hc.comp hr0d hr0)))).mul (hCd.comp hepd hep)).mul (hpd.comp hepd hep')
  · intro z hz
    have hz := hm0 hz
    have h1 := mem_Grp_cm.1 (hCG _ (hep z hz))
    have h2 := mem_Grp_cm.1 (hpG _ (hep' z hz))
    refine mem_Grp_cm.2 ⟨?_, fun s => ?_⟩
    · rintro _ rfl
      change F z 0 * T.t (c' (rt 0 z)) * C (eqp z) 0 * p (eqp z) 0 = 1
      rw [h1.1 0 rfl, h2.1 0 rfl, hF z hz]
      simp only [Icc.coe_zero, mul_one]
      exact (hcG _ (hr0 z hz)).2.1
    · change F z s * T.t (c' (rt 0 z)) * C (eqp z) s * p (eqp z) s ∈ _
      rw [hF z hz]
      exact mul_mem_Grp (mul_mem_Grp (mul_mem_Grp (hcG _ (rt_mem_StB hB01 hlt hz s)) (inv_mem_Grp hT (hcG _ (hr0 z hz))))
        (h1.2 s)) (h2.2 s)
  · intro z hz
    have hz := hm0 hz
    change F z 1 * T.t (c' (rt 0 z)) * C (eqp z) 1 * p (eqp z) 1 = c' z
    rw [hF z hz, hC1 _ (hep z hz), hp1 _ (hep' z hz)]
    simp only [Icc.coe_one]
    rw [rt_one hz.1.le, rt_zero, mul_assoc, mul_assoc _ _ (m _), (hmG _ (hep' z hz)).1, mul_one, mul_assoc,
      (hcG _ (hcons _ (hep' z hz))).1, mul_one]
  · intro Z0 h1 h2 z hz hq
    have hz := hm0 hz
    have e1 := hpZ Z0 h2 _ (hep' z hz)
    have e2 := hCQ _ (hep z hz) (qf_eqp hz.1.le hq)
    simp only [e2, mul_one]
    rw [mul_assoc, e1]
    ext s
    change F z s * T.t (c' (rt 0 z)) * Z0 = Z0
    rw [mul_assoc, t_mul_const (hcG _ (hr0 z hz)) (h1 _ (hr0 z hz) (qf_rt hz.1.le hq)), hF z hz]
    exact h1 _ (rt_mem_StB hB01 hlt hz s) (qf_rt hz.1.le hq)
  · intro x hx hx0 hxB
    have hxB := hm0 hxB
    have hrt : ∀ s : unitInterval, ‖c' (rt (s:ℝ) x) - 1‖ ≤ δ := fun s =>
      hcn _ (rt_RB s.2.1 s.2.2 hx (hx0.trans (by norm_num))) (by
        have e : (rt (s:ℝ) x 0).re = s * (x 0).re := by simp [rt]
        rw [e, abs_mul, abs_of_nonneg s.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans hx0)
    have h1 : ‖F x - 1‖ ≤ δ := (ContinuousMap.norm_le _ hδ0.le).2 fun s => by
      change ‖F x s - 1‖ ≤ _
      rw [hF x hxB]; exact hrt s
    have h2 : ‖cst (T.t (c' (rt 0 x))) - 1‖ ≤ δ := cst_small (by
      rw [small_t]; simpa using hrt 0)
    have hex := eqp_RB hx (hx0.trans (by norm_num))
    have h3 := hCn _ hex
    have h4 := hpn' _ hex
    have m1 := min_le_left (ε/4) (1/8)
    have m2 := min_le_right (ε/4) (1/8)
    have h5 := small_mul (by linarith) h1 h2
    have h6 := small_mul (by linarith) h5 h3
    have h7 := small_mul (by linarith) h6 h4
    linarith

end Oka

end PH

section PI

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


universe u

section Sy
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- symmetrised exponential of the logarithm -/
noncomputable def sy (T : AInv A) (h : A) : A := NormedSpace.exp ((1/2:ℂ) • (lg h - T.t (lg h)))

theorem sy_mem {T : AInv A} {J : NonUnitalSubalgebra ℂ A} (hJ : IsClosed (J : Set A)) (hT : ∀ b ∈ J, T.t b ∈ J)
    {h : A} (h1 : h - 1 ∈ J) : sy T h ∈ Grp T J := by
  have h2 := lg_mem_J hJ h1
  refine exp_mem_Grp hJ ⟨J.smul_mem _ (sub_mem h2 (hT _ h2)), ?_⟩
  rw [map_smul, map_sub, T.inv', ← smul_neg, neg_sub]

theorem sy_eq {T : AInv A} {J : NonUnitalSubalgebra ℂ A} (hJ : IsClosed (J : Set A))
    {h : A} (hh : h ∈ Grp T J) (hs : ‖h - 1‖ ≤ 1/4) : sy T h = h := by
  rw [norm_sub_rev] at hs
  have h2 := (lg_mem_Lie hJ hh hs).2
  rw [sy, h2, sub_neg_eq_add, ← two_smul ℂ (lg h), smul_smul]
  norm_num
  exact exp_lg (hs.trans_lt (by norm_num))

theorem sy_small (T : AInv A) {h : A} {a : ℝ} (hs : ‖h - 1‖ ≤ a) (ha : a ≤ 1/4) : ‖sy T h - 1‖ ≤ 4 * a := by
  rw [norm_sub_rev] at hs
  have h1 := norm_lg_le (h := h) (by linarith)
  have h2 : ‖(1/2:ℂ) • (lg h - T.t (lg h))‖ ≤ 2 * a := by
    rw [norm_smul]
    have h3 := norm_sub_le (lg h) (T.t (lg h))
    rw [T.norm'] at h3
    have h4 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    rw [h4]; linarith
  have := norm_exp_sub_one_le (h2.trans (by linarith))
  rw [sy]; linarith

theorem sy_continuousOn (T : AInv A) {X : Type*} [TopologicalSpace X] {f : X → A} {s : Set X}
    (hf : ContinuousOn f s) (hb : ∀ x ∈ s, ‖f x - 1‖ ≤ 1/4) : ContinuousOn (fun x => sy T (f x)) s := by
  have h1 := continuousOn_lg hf (r := 1/4) (by norm_num) (fun x hx => by rw [norm_sub_rev]; exact hb x hx)
  exact differentiable_exp.continuous.comp_continuousOn
    ((h1.sub (T.t.continuous.comp_continuousOn h1)).const_smul (1/2:ℂ))

theorem mul_sub_one_mem {J : NonUnitalSubalgebra ℂ A} {a b : A} (ha : a - 1 ∈ J) (hb : b - 1 ∈ J) : a * b - 1 ∈ J := by
  have e : a * b - 1 = (a-1)*(b-1) + (a-1) + (b-1) := by noncomm_ring
  rw [e]; exact add_mem (add_mem (mul_mem ha hb) ha) hb
end Sy

section Geo
variable {k : ℕ}

/-- radii of the boxes -/
noncomputable def rho (k : ℕ) (r : ℝ) : Fin (k+2) → ℝ := fun j => if j = 1 then (k+3)*(r+1) else r
/-- bound for all coordinates -/
noncomputable def BB (k : ℕ) (r : ℝ) : ℝ := (k+3)*(r+1)+1

theorem rho_le_BB {r : ℝ} (hr : 1 ≤ r) (j : Fin (k+2)) : rho k r j + 1 ≤ BB k r := by
  unfold rho BB
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  split_ifs
  · exact le_rfl
  · nlinarith

theorem le_rho {r : ℝ} (hr : 1 ≤ r) (j : Fin (k+2)) : r ≤ rho k r j := by
  unfold rho
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  split_ifs
  · nlinarith
  · exact le_rfl

theorem rho_mono {r r' : ℝ} (h : r ≤ r') (j : Fin (k+2)) : rho k r j ≤ rho k r' j := by
  unfold rho
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  split_ifs
  · nlinarith
  · exact h

theorem BB_mono {r r' : ℝ} (h : r ≤ r') : BB k r ≤ BB k r' := by
  unfold BB
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem BB_ge {r : ℝ} (hr : 1 ≤ r) : 2*(r+1) + 1 ≤ BB k r := by
  unfold BB
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem good_rho {r : ℝ} (hr : 1 ≤ r) : Good r (rho k r) := by
  refine ⟨hr, fun j => hr.trans (le_rho hr j), fun z h1 h2 h3 => ?_⟩
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : pp z = 1 - z 0 ^ 2 - ∑ j : Fin k, z j.succ.succ ^ 2 := by
    unfold pp qf
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one]; ring
  have h4 : ‖z 0‖^2 ≤ 2*(r+1)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have a2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    nlinarith
  have h5 : ‖∑ j : Fin k, z j.succ.succ ^ 2‖ ≤ k * (r+1)^2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset (Fin k)), ‖z j.succ.succ ^ 2‖ ≤ (r+1)^2 := by
      intro j _
      rw [norm_pow]
      have n1 : j.succ.succ ≠ 1 := by
        rw [← Fin.succ_zero_eq_one]; intro h; exact Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      have := h3 j.succ.succ (Fin.succ_ne_zero _) n1
      rw [rho, if_neg n1] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h6 : ‖pp z‖ ≤ 1 + 2*(r+1)^2 + k*(r+1)^2 := by
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (by simp) ?_)) h5)
    rwa [norm_pow]
  have h7 : rho k r 1 = (k+3)*(r+1) := by simp [rho]
  rw [h7]
  have h8 : 4 ≤ (r+1)^2 := by nlinarith
  nlinarith [mul_nonneg hk (sq_nonneg (r+1)), mul_nonneg (mul_nonneg hk hk) (sq_nonneg (r+1))]

/-- compact part of the quadric over the right half -/
noncomputable def Cp (k : ℕ) (r : ℝ) : Set (Fin (k+2) → ℂ) :=
  CDom (CRect (-(1/2)) (r+1) (-(r+1)) (r+1)) (fun j => rho k r j + 1) ∩ {z | qf z = 1}

theorem isCompact_Cp (r : ℝ) : IsCompact (Cp k r) :=
  (isCompact_CDom (isCompact_CRect _ _ _ _) _).inter_right (isClosed_eq differentiable_qf.continuous continuous_const)

/-- open neighbourhood on which the contraction is defined -/
def Up (k : ℕ) (B : ℝ) : Set (Fin (k+1) → ℂ) := {z | -(2/3) < (z 0).re ∧ ∀ j, ‖z j‖ < B}

theorem isOpen_Up (B : ℝ) : IsOpen (Up k B) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))).inter (isOpen_Pl (k+1) B)

theorem norm_le_of_box {ζ : ℂ} {r : ℝ} (h1 : |ζ.re| ≤ r) (h2 : |ζ.im| ≤ r) : ‖ζ‖ ≤ 2 * r :=
  (Complex.norm_le_abs_re_add_abs_im ζ).trans (by linarith)

theorem Cp_sub_Up {r : ℝ} (hr : 1 ≤ r) : Cp k r ⊆ Up (k+1) (BB k r + 1) := by
  rintro z ⟨⟨h1, h2⟩, -⟩
  obtain ⟨a1, a2, a3, a4⟩ := h1
  refine ⟨by linarith, fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj
    have := norm_le_of_box (ζ := z 0) (r := r+1) (abs_le.2 ⟨by linarith, a2⟩) (abs_le.2 ⟨a3, a4⟩)
    linarith [BB_ge (k := k) hr]
  · linarith [h2 j hj, rho_le_BB hr j]

theorem bx_update_Cp {r : ℝ} (hr : 1 ≤ r) {z : Fin (k+2) → ℂ} (hz : z ∈ bx (Op r (1/4)) (rho k r) 1) {t : ℂ}
    (ht : t^2 = pp z) : Function.update z 1 t ∈ Cp k r := by
  obtain ⟨⟨a1, a2, a3⟩, h2⟩ := hz
  have hb := abs_lt.1 a3
  refine ⟨⟨?_, fun j hj => ?_⟩, ?_⟩
  · rw [Function.update_of_ne (by simp)]
    exact ⟨by linarith, a2.le, hb.1.le, hb.2.le⟩
  · by_cases h1 : j = 1
    · subst h1
      rw [Function.update_self]
      have h3 := (good_rho (k := k) hr).hp z (abs_le.2 ⟨by linarith, a2.le⟩) a3.le (fun j hj _ => (h2 j hj).le)
      have h4 : ‖t‖^2 ≤ rho k r 1 ^2 := by rw [← norm_pow, ht]; linarith
      have := (abs_le_of_sq_le_sq h4 ((zero_le_one.trans hr).trans (le_rho hr 1)))
      linarith [(le_abs_self _).trans this]
    · rw [Function.update_of_ne h1]; exact (h2 j hj).le
  · have := qf_update_one z t
    change qf _ = 1
    rw [ht, sub_self, sub_eq_zero] at this; exact this

theorem RB_half_sub {r : ℝ} (hr : 1 ≤ r) : RB (k+2) ∩ {x | -(1/4) ≤ (x 0).re} ⊆ bx (Op r (1/4)) (rho k r) 1 := by
  rintro x ⟨hx, h1⟩
  have h1 : -(1/4) ≤ (x 0).re := h1
  refine RB_mem_box hx (fun j => hr.trans (le_rho hr j)) one_pos ⟨by linarith, ?_, ?_⟩
  · linarith [(abs_le.1 (RB_re hx 0)).2]
  · rw [hx.1 0, abs_zero]; linarith

theorem isCompact_RB_half : IsCompact (RB (k+2) ∩ {x | -(1/4) ≤ (x 0).re}) :=
  (isCompact_RB _).inter_right (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply 0)))

/-- the north pole -/
def nP (k : ℕ) : Fin (k+1) → ℂ := Fin.cons 1 fun _ => 0

theorem nP_RB : nP k ∈ RB (k+1) := by
  have := ct_RB (k := k) (t := 0) le_rfl zero_le_one (zero_mem_RB (k+1)) (by simp)
  rwa [ct_zero (by simp [cD])] at this

theorem qf_nP : qf (nP k) = 1 := by rw [nP, qf_cons]; simp [qf]

theorem ct_zero' {z : Fin (k+1) → ℂ} (h : -(2/3) < (z 0).re) : ct 0 z = nP k := ct_zero (cD_ne le_rfl zero_le_one h)

theorem ct_mem_Pl {z : Fin (k+1) → ℂ} {B : ℝ} (hB : 1 ≤ B) (hz : z ∈ Up k B) (s : unitInterval) : ct s z ∈ Pl (k+1) (9*B+1) := fun j => by
  linarith [ct_bound s.2.1 s.2.2 hz.1 hB (fun j => (hz.2 j).le) j]

/-- composing with the contraction -/
theorem ct_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : ℝ} (hB : 1 ≤ B)
    {f : (Fin (k+1) → ℂ) → E} (hf : DifferentiableOn ℂ f (Pl (k+1) (9*B+1))) :
    ContinuousOn (Function.uncurry fun (z : Fin (k+1) → ℂ) (s : unitInterval) => f (ct s z)) (Up k B ×ˢ univ) ∧
    ∀ s : unitInterval, DifferentiableOn ℂ (fun z => f (ct s z)) (Up k B) := by
  constructor
  · refine hf.continuousOn.comp (f := fun p : (Fin (k+1) → ℂ) × unitInterval => ct p.2 p.1) ?_ (fun p hp => ct_mem_Pl hB hp.1 p.2)
    intro p hp
    have h1 := ct_continuousAt (p := (p.1, (p.2:ℝ))) (cD_ne p.2.2.1 p.2.2.2 hp.1.1)
    exact (h1.comp (f := fun p : (Fin (k+1) → ℂ) × unitInterval => (p.1, (p.2:ℝ))) (by fun_prop)).continuousWithinAt
  · intro s
    exact hf.comp (fun z hz => (ct_differentiableAt (cD_ne s.2.1 s.2.2 hz.1)).differentiableWithinAt)
      (fun z hz => ct_mem_Pl hB hz s)

end Geo
section Side
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {k : ℕ}

theorem side (hJ : IsClosed (J : Set A)) (hT : ∀ b ∈ J, T.t b ∈ J) {r : ℝ} (hr : 1 ≤ r) {f : (Fin (k+2) → ℂ) → A}
    (hf : DifferentiableOn ℂ f (Pl (k+2) (9*(BB k r+1)+1))) (hf1 : ∀ z ∈ Pl (k+2) (9*(BB k r+1)+1), f z - 1 ∈ J)
    (hfG : ∀ z ∈ Pl (k+2) (9*(BB k r+1)+1), qf z = 1 → f z ∈ Grp T J) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1/100)
    (hs : ∀ x ∈ RB (k+2), ‖f x - 1‖ ≤ δ) :
    ∃ X : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ X (bx (Op r (1/4)) (rho k r) 1) ∧
      (∀ z ∈ bx (Op r (1/4)) (rho k r) 1, X z ∈ Grp T J) ∧
      (∀ z ∈ bx (Op r (1/4)) (rho k r) 1, qf z = 1 → X z = f z) ∧
      ∀ x ∈ RB (k+2), -(1/4) ≤ (x 0).re → ‖X x - 1‖ ≤ 30 * δ := by
  have hBB := BB_ge (k := k) hr
  have hB : 1 ≤ BB k r + 1 := by linarith
  set R' := 9*(BB k r+1)+1 with hR'
  have hR1 : 1 < R' := by rw [hR']; linarith
  have hNP : nP (k+1) ∈ Pl (k+2) R' := RB_sub_Pl hR1 nP_RB
  have hNG := hfG _ hNP qf_nP
  have hNG' := inv_mem_Grp hT hNG
  obtain ⟨hg1, hg2⟩ := ct_family hB hf
  obtain ⟨φ, hφd, hφ⟩ := exists_family (X := unitInterval) (isOpen_Up (k := k+1) (BB k r + 1))
    (G := fun z s => f (ct s z) * T.t (f (nP (k+1)))) (hg1.mul continuousOn_const) (fun s => (hg2 s).mul_const _)
  have hφ1 : ∀ z ∈ Up (k+1) (BB k r + 1), φ z - 1 ∈ Jc J := by
    intro z hz
    refine ⟨fun x hx => ?_, fun s => ?_⟩
    · obtain rfl : x = 0 := hx
      change φ z 0 - 1 = 0
      rw [hφ z hz, sub_eq_zero]
      change f (ct 0 z) * _ = 1
      rw [ct_zero' hz.1]; exact hNG.2.1
    · change φ z s - 1 ∈ J
      rw [hφ z hz]
      exact mul_sub_one_mem (hf1 _ (ct_mem_Pl hB hz s)) hNG'.2.2
  have hφG : ∀ z ∈ Up (k+1) (BB k r + 1), qf z = 1 → φ z ∈ Gc T J := by
    intro z hz hq
    refine mem_Grp_cm.2 ⟨fun x hx => sub_eq_zero.1 ((hφ1 z hz).1 x hx), fun s => ?_⟩
    rw [hφ z hz]
    exact mul_mem_Grp (hfG _ (ct_mem_Pl hB hz s) (qf_ct (cD_ne s.2.1 s.2.2 hz.1) hq)) hNG'
  have hKU : RB (k+2) ∩ {x | -(1/4) ≤ (x 0).re} ⊆ Up (k+1) (BB k r + 1) := by
    rintro x ⟨hx, h1⟩
    have h1 : -(1/4) ≤ (x 0).re := h1
    exact ⟨by linarith, fun j => by linarith [RB_norm hx j]⟩
  have hφs : ∀ x ∈ RB (k+2) ∩ {x | -(1/4) ≤ (x 0).re}, ‖φ x - 1‖ ≤ 3 * δ := by
    intro x hx
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    change ‖φ x s - 1‖ ≤ _
    rw [hφ x (hKU hx)]
    have h1 := hs _ (ct_RB s.2.1 s.2.2 hx.1 (hKU hx).1)
    have h2 : ‖T.t (f (nP (k+1))) - 1‖ ≤ δ := by rw [small_t]; exact hs _ nP_RB
    linarith [small_mul (by linarith) h1 h2]
  obtain ⟨X, hXd, hXG, hXZ, hX⟩ := one_side (Ω := bx (Op r (1/4)) (rho k r) 1) (J1 := J) (u := fun _ => 1) (Z0 := 1)
    (W0 := fun x => sy (T.cm unitInterval) (φ x)) (φ := φ) hJ hT
    (isOpen_bx (isOpen_Op r (1/4)) _ _) (isOpen_Up _) (isCompact_Cp r) (Cp_sub_Up hr) hφd
    (fun z hz => hφG z (Cp_sub_Up hr hz) hz.2) (fun z hz t ht => bx_update_Cp hr hz ht)
    (differentiableOn_const _) (fun _ _ => one_mem_Grp)
    (fun z hz s b hb => by change 1 * b * T.t 1 ∈ J; rw [T.one']; simpa using hb)
    (fun z hz s b hb => by change T.t 1 * b * 1 ∈ J; rw [T.one']; simpa using hb) hT
    (by rw [T.one']; simp) (fun b hb => by simp [Prj, T.one'])
    isCompact_RB_half (RB_half_sub hr) (fun x hx => hx.1.1)
    (sy_continuousOn (T.cm unitInterval) (hφd.continuousOn.mono hKU) (fun x hx => (hφs x hx).trans (by linarith)))
    (fun x hx => sy_mem (isClosed_JX hJ unitInterval {0}) (stable_JX hT unitInterval {0}) (hφ1 x (hKU hx)))
    (fun x hx hq => by
      rw [sy_eq (isClosed_JX hJ unitInterval {0}) (hφG x (hKU hx) hq) ((hφs x hx).trans (by linarith))]) hδ0
  refine ⟨fun z => X z 1 * f (nP (k+1)), ?_, ?_, ?_, ?_⟩
  · exact (((ContinuousMap.evalCLM ℂ (1:unitInterval)).differentiable.comp_differentiableOn hXd)).mul_const _
  · exact fun z hz => mul_mem_Grp ((mem_Grp_cm.1 (hXG z hz)).2 1) hNG
  · intro z hz hq
    have h1 := hXZ z hz hq
    have e1 : cst (1:A) = 1 := rfl
    rw [e1, mul_one, mul_one, mul_one] at h1
    have hz' : z ∈ Up (k+1) (BB k r + 1) := by
      have := Cp_sub_Up hr (bx_update_Cp hr hz (t := z 1) (sq_of_qf hq))
      rwa [Function.update_eq_self] at this
    change X z 1 * _ = _
    rw [h1, hφ z hz', mul_assoc, hNG.1, mul_one]
    change f (ct 1 z) = _
    rw [ct_one]
  · intro x hx hx0
    have h1 := hX x ⟨hx, hx0⟩
    have h2 := sy_small (T.cm unitInterval) (hφs x ⟨hx, hx0⟩) (by linarith)
    have h3 : ‖X x - 1‖ ≤ 13 * δ := by
      have := norm_add_le (X x - sy (T.cm unitInterval) (φ x)) (sy (T.cm unitInterval) (φ x) - 1)
      rw [sub_add_sub_cancel] at this
      linarith
    have h4 : ‖X x 1 - 1‖ ≤ 13 * δ := (ContinuousMap.norm_coe_le_norm (X x - 1) 1).trans h3
    linarith [small_mul (by linarith) h4 (hs _ nP_RB)]

/-- reflection of the height -/
def sg (z : Fin (k+1) → ℂ) : Fin (k+1) → ℂ := Function.update z 0 (- z 0)

theorem sg_zero (z : Fin (k+1) → ℂ) : sg z 0 = - z 0 := by simp [sg]
theorem sg_ne (z : Fin (k+1) → ℂ) {j : Fin (k+1)} (hj : j ≠ 0) : sg z j = z j := by simp [sg, hj]
theorem sg_sg (z : Fin (k+1) → ℂ) : sg (sg z) = z := by
  funext j
  by_cases hj : j = 0
  · subst hj; rw [sg_zero, sg_zero, neg_neg]
  · rw [sg_ne _ hj, sg_ne _ hj]
theorem norm_sg (z : Fin (k+1) → ℂ) (j : Fin (k+1)) : ‖sg z j‖ = ‖z j‖ := by
  by_cases hj : j = 0
  · subst hj; rw [sg_zero, norm_neg]
  · rw [sg_ne _ hj]
theorem qf_sg (z : Fin (k+1) → ℂ) : qf (sg z) = qf z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · subst hj; rw [sg_zero, neg_sq]
  · rw [sg_ne _ hj]
theorem sg_Pl {R : ℝ} {z : Fin (k+1) → ℂ} (hz : z ∈ Pl (k+1) R) : sg z ∈ Pl (k+1) R := fun j => by
  rw [norm_sg]; exact hz j
theorem sg_RB {z : Fin (k+1) → ℂ} (hz : z ∈ RB (k+1)) : sg z ∈ RB (k+1) := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj; rw [sg_zero, Complex.neg_im, hz.1 0, neg_zero]
    · rw [sg_ne _ hj]; exact hz.1 j
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hz.2
    by_cases hj : j = 0
    · subst hj; rw [sg_zero, Complex.neg_re, neg_sq]
    · rw [sg_ne _ hj]
theorem differentiable_sg : Differentiable ℂ (sg (k := k)) := by
  refine differentiable_pi.2 fun j => ?_
  by_cases hj : j = 0
  · subst hj; simp only [sg_zero]; fun_prop
  · simp only [sg_ne _ hj]; fun_prop
theorem sg_bx {r d η : ℝ} {ϱ : Fin (k+2) → ℝ} {z : Fin (k+2) → ℂ} (hz : z ∈ bx (Om r d) ϱ η) : sg z ∈ bx (Op r d) ϱ η := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hz
  refine ⟨?_, fun j hj => by rw [sg_ne _ hj]; exact h4 j hj⟩
  rw [sg_zero]
  exact ⟨by rw [Complex.neg_re]; linarith, by rw [Complex.neg_re]; linarith, by rw [Complex.neg_im, abs_neg]; exact h3⟩

theorem side' (hJ : IsClosed (J : Set A)) (hT : ∀ b ∈ J, T.t b ∈ J) {r : ℝ} (hr : 1 ≤ r) {f : (Fin (k+2) → ℂ) → A}
    (hf : DifferentiableOn ℂ f (Pl (k+2) (9*(BB k r+1)+1))) (hf1 : ∀ z ∈ Pl (k+2) (9*(BB k r+1)+1), f z - 1 ∈ J)
    (hfG : ∀ z ∈ Pl (k+2) (9*(BB k r+1)+1), qf z = 1 → f z ∈ Grp T J) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1/100)
    (hs : ∀ x ∈ RB (k+2), ‖f x - 1‖ ≤ δ) :
    ∃ X : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ X (bx (Om r (1/4)) (rho k r) 1) ∧
      (∀ z ∈ bx (Om r (1/4)) (rho k r) 1, X z ∈ Grp T J) ∧
      (∀ z ∈ bx (Om r (1/4)) (rho k r) 1, qf z = 1 → X z = f z) ∧
      ∀ x ∈ RB (k+2), (x 0).re ≤ 1/4 → ‖X x - 1‖ ≤ 30 * δ := by
  obtain ⟨X, h1, h2, h3, h4⟩ := side (f := fun z => f (sg z)) hJ hT hr
    (hf.comp differentiable_sg.differentiableOn fun z hz => sg_Pl hz)
    (fun z hz => hf1 _ (sg_Pl hz)) (fun z hz hq => hfG _ (sg_Pl hz) (by rw [qf_sg]; exact hq)) hδ0 hδ
    (fun x hx => hs _ (sg_RB hx))
  refine ⟨fun z => X (sg z), h1.comp differentiable_sg.differentiableOn fun z hz => sg_bx hz,
    fun z hz => h2 _ (sg_bx hz), fun z hz hq => ?_, fun x hx hx0 => h4 _ (sg_RB hx) ?_⟩
  · change X (sg z) = f z
    rw [h3 _ (sg_bx hz) (by rw [qf_sg]; exact hq), sg_sg]
  · rw [sg_zero, Complex.neg_re]; linarith
end Side

theorem Oz_sub_StB {k : ℕ} {r : ℝ} (hr : 1 ≤ r) : bx (Oz r (1/4)) (rho k r) 1 ⊆ StB (k+1) (BB k r + 1) := by
  rintro z ⟨⟨h1, h2, h3, h4⟩, h5⟩
  have a1 : |(z 0).re| < 1/2 := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨a1, fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj
    have := norm_le_of_box (ζ := z 0) (r := r+1) (by linarith) (abs_le.2 ⟨h3.le, h4.le⟩)
    linarith [BB_ge (k := k) hr]
  · linarith [h5 j hj, rho_le_BB hr j]

theorem StB_sub_Op {k : ℕ} {r B : ℝ} (hr : 1 ≤ r) (hB : B ≤ r) : StB (k+1) B ⊆ bx (Op r (1/4)) (rho k r) 1 := by
  rintro z ⟨h1, h2⟩
  have a1 := abs_lt.1 h1
  refine ⟨⟨by linarith, by linarith, ?_⟩, fun j _ => by linarith [h2 j, le_rho hr j]⟩
  linarith [Complex.abs_im_le_norm (z 0), h2 0]

theorem StB_sub_Om {k : ℕ} {r B : ℝ} (hr : 1 ≤ r) (hB : B ≤ r) : StB (k+1) B ⊆ bx (Om r (1/4)) (rho k r) 1 := by
  rintro z ⟨h1, h2⟩
  have a1 := abs_lt.1 h1
  refine ⟨⟨by linarith, by linarith, ?_⟩, fun j _ => by linarith [h2 j, le_rho hr j]⟩
  linarith [Complex.abs_im_le_norm (z 0), h2 0]

theorem bx_Op_mono_r {k : ℕ} {r r' : ℝ} (h : r ≤ r') : bx (Op r (1/4)) (rho k r) 1 ⊆ bx (Op r' (1/4)) (rho k r') 1 := by
  rintro z ⟨⟨h1, h2, h3⟩, h4⟩
  exact ⟨⟨h1, by linarith, by linarith⟩, fun j hj => by linarith [h4 j hj, rho_mono (k := k) h j]⟩

theorem bx_Om_mono_r {k : ℕ} {r r' : ℝ} (h : r ≤ r') : bx (Om r (1/4)) (rho k r) 1 ⊆ bx (Om r' (1/4)) (rho k r') 1 := by
  rintro z ⟨⟨h1, h2, h3⟩, h4⟩
  exact ⟨⟨by linarith, h2, by linarith⟩, fun j hj => by linarith [h4 j hj, rho_mono (k := k) h j]⟩

theorem Pl_sub_Sq {k : ℕ} {r : ℝ} (hr : 1 ≤ r) {z : Fin (k+2) → ℂ} (hz : z ∈ Pl (k+2) r) : z ∈ Dom (Sq r) (rho k r) :=
  ⟨⟨(Complex.abs_re_le_norm _).trans_lt (hz 0), (Complex.abs_im_le_norm _).trans_lt (hz 0)⟩,
    fun j _ => (hz j).trans_le (le_rho hr j)⟩

theorem Sq_cover {k : ℕ} {r : ℝ} {z : Fin (k+2) → ℂ} (hz : z ∈ Dom (Sq r) (rho k r)) :
    z ∈ bx (Op r (1/4)) (rho k r) (1/4) ∨ z ∈ bx (Om r (1/4)) (rho k r) (1/4) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  have a1 := abs_lt.1 h1
  rcases le_total 0 (z 0).re with h | h
  · exact Or.inl ⟨⟨by linarith, by linarith, by linarith⟩, fun j hj => by linarith [h3 j hj]⟩
  · exact Or.inr ⟨⟨by linarith, by linarith, by linarith⟩, fun j hj => by linarith [h3 j hj]⟩
end Oka

end PI

section PJ

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


universe u

theorem EP_step {k : ℕ} (hE : EP.{u} (k+1)) : EP.{u} (k+2) := by
  intro ε hε
  set ε₁ := min (ε/11) (1/4) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁1 : ε₁ ≤ 1/4 := min_le_right _ _
  have hε₁2 : 11 * ε₁ ≤ ε := by have := min_le_left (ε/11) (1/4 : ℝ); linarith
  obtain ⟨δ₁, hδ₁, hstrip⟩ := strip_path hE hε₁0
  set δ := min (1/100) (min (δ₁/90) (ε₁/30)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1/100 := min_le_left _ _
  have hδ2 : 90 * δ ≤ δ₁ := by have := (min_le_right (1/100) _).trans (min_le_left (δ₁/90) (ε₁/30)); linarith
  have hδ3 : 30 * δ ≤ ε₁ := by have := (min_le_right (1/100) _).trans (min_le_right (δ₁/90) (ε₁/30)); linarith
  refine ⟨δ, hδ0, fun R => ?_⟩
  set r := max R 1 with hr
  have hr1 : 1 ≤ r := le_max_right _ _
  obtain ⟨B', hB', hB1, hst⟩ := hstrip (BB k r + 1)
  set r₁ := max r B' with hr₁
  have hrr : r ≤ r₁ := le_max_left _ _
  have hBr : B' ≤ r₁ := le_max_right _ _
  have hr11 : 1 ≤ r₁ := hr1.trans hrr
  have hBB := BB_ge (k := k) hr11
  refine ⟨9*(BB k r₁+1)+1, by linarith [le_max_left R 1], by linarith, ?_⟩
  intro A _ _ _ T J hJ hT f hf hf1 hfG hs
  obtain ⟨Xp, hpd, hpG, hpf, hps⟩ := side hJ hT hr11 hf hf1 hfG hδ0 hδ1 hs
  obtain ⟨Xm, hmd, hmG, hmf, hms⟩ := side' hJ hT hr11 hf hf1 hfG hδ0 hδ1 hs
  have hSp := StB_sub_Op (k := k) hr11 hBr
  have hSm := StB_sub_Om (k := k) hr11 hBr
  obtain ⟨c, hcd, hcG, hc1, hcZ, hcs⟩ := hst A T J hJ hT (fun z => T.t (Xp z) * Xm z) (fun _ => 1)
    ((T.t.differentiable.comp_differentiableOn (hpd.mono hSp)).mul (hmd.mono hSm))
    (fun z hz => mul_mem_Grp (inv_mem_Grp hT (hpG z (hSp hz))) (hmG z (hSm hz)))
    (differentiableOn_const _) (fun _ _ => one_mem_Grp)
    (fun w hw hq => by
      have h1 := cons_mem_StB (by linarith) hw
      have h2 : qf (Fin.cons 0 w : Fin (k+1+1) → ℂ) = 1 := by rw [qf_cons, hq]; simp
      change T.t (Xp _) * Xm _ = 1
      rw [hpf _ (hSp h1) h2, ← hmf _ (hSm h1) h2]; exact (hmG _ (hSm h1)).1)
    (fun x hx h0 => by
      have a1 := abs_le.1 h0
      have h1 : ‖T.t (Xp x) - 1‖ ≤ 30 * δ := by rw [small_t]; exact hps x hx (by linarith)
      have h2 := small_mul (by linarith) h1 (hms x hx (by linarith))
      exact h2.trans (by linarith))
    (fun _ _ => by simpa using hδ₁.le)
  have hOz := Oz_sub_StB (k := k) hr1
  have e1 : cst (1:A) = 1 := rfl
  obtain ⟨X, hXd, hXG, hXp, hXm, hXs⟩ := glue (Z := fun _ => (1:A)) (r := r) (ϱ := rho k r) (d := 1/4) (c := c)
    (Xp := Xp) (Xm := Xm) (ε := ε₁) hJ hT (differentiable_const _)
    (fun _ _ => by rw [T.one']; simp) (fun _ b _ => by simp [Prj, T.one']) (good_rho hr1) (by norm_num) le_rfl
    ⟨hcd.mono hOz, fun z hz => hcG z (hOz hz), fun z hz hq => by
      refine hcZ 1 (fun z hz hq => ?_) (fun _ _ => one_mul _) z (hOz hz) hq
      change T.t (Xp _) * Xm _ * 1 = 1
      rw [hpf _ (hSp hz) hq, ← hmf _ (hSm hz) hq, mul_one]; exact (hmG _ (hSm hz)).1⟩
    (hpd.mono (bx_Op_mono_r hrr)) (fun z hz => hpG z (bx_Op_mono_r hrr hz))
    (hmd.mono (bx_Om_mono_r hrr)) (fun z hz => hmG z (bx_Om_mono_r hrr hz))
    (fun z hz => by
      have h1 := StB_mono hB' (hOz hz)
      rw [hc1 z (hOz hz), ← mul_assoc, (hpG z (hSp h1)).2.1, one_mul]) hε₁0 hε₁1
    (fun x hx h0 => (hps x hx h0).trans hδ3) (fun x hx h0 => (hms x hx h0).trans hδ3)
    (fun x hx h0 => hcs x hx h0 ⟨h0.trans_lt (by norm_num), fun j => by
      linarith [RB_norm hx j, BB_ge (k := k) hr1]⟩)
  refine ⟨X, hXd.mono fun z hz => Pl_sub_Sq hr1 (Pl_mono (le_max_left _ _) hz),
    fun z hz => hXG z (Pl_sub_Sq hr1 (Pl_mono (le_max_left _ _) hz)), fun z hz hq => ?_, fun x hx => (hXs x hx).trans hε₁2⟩
  have hz' := Pl_sub_Sq (k := k) hr1 (Pl_mono (le_max_left _ _) hz)
  rcases Sq_cover hz' with h | h
  · have h1 := hXp z hz' hq h
    rw [mul_one, mul_one] at h1
    rw [h1]
    exact hpf z (bx_Op_mono_r hrr (bx_mono (fun a b hab => Op_mono (by norm_num) hab) _ (by norm_num) h)) hq
  · have h1 := hXm z hz' hq h
    rw [mul_one, mul_one] at h1
    rw [h1]
    exact hmf z (bx_Om_mono_r hrr (bx_mono (fun a b hab => Om_mono (by norm_num) hab) _ (by norm_num) h)) hq

theorem EP_one : EP.{u} 1 := by
  intro ε hε
  set δ := min (ε/8) (1/8) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1/8 := min_le_right _ _
  have hδ2 : 8 * δ ≤ ε := by have := min_le_left (ε/8) (1/8 : ℝ); linarith
  refine ⟨δ, hδ0, fun R => ⟨max R 2, le_max_left _ _, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩⟩
  intro A _ _ _ T J hJ hT f hf hf1 hfG hs
  have hR1 : 1 < max R 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hP : ∀ a : ℝ, a^2 = 1 → (fun _ : Fin 1 => (a:ℂ)) ∈ RB 1 ∧ qf (fun _ : Fin 1 => (a:ℂ)) = 1 := by
    intro a ha
    refine ⟨RB_iff.2 ⟨fun _ => a, rfl, by simp [ha]⟩, ?_⟩
    simp only [qf, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
    exact_mod_cast ha
  obtain ⟨p1, p2⟩ := hP 1 (by norm_num)
  obtain ⟨m1, m2⟩ := hP (-1) (by norm_num)
  set a := f (fun _ => ((1:ℝ):ℂ)) with ha
  set b := f (fun _ => ((-1:ℝ):ℂ)) with hb
  have ha1 := hs _ p1
  have hb1 := hs _ m1
  have haG := hfG _ (RB_sub_Pl hR1 p1) p2
  have hbG := hfG _ (RB_sub_Pl hR1 m1) m2
  rw [← ha] at ha1 haG
  rw [← hb] at hb1 hbG
  rw [norm_sub_rev] at ha1 hb1
  have haL := lg_mem_Lie hJ haG (by linarith)
  have hbL := lg_mem_Lie hJ hbG (by linarith)
  have ha2 := norm_lg_le (h := a) (by linarith)
  have hb2 := norm_lg_le (h := b) (by linarith)
  refine ⟨fun z => NormedSpace.exp (((1+z 0)/2) • lg a + ((1-z 0)/2) • lg b), ?_, ?_, ?_, ?_⟩
  · refine Differentiable.differentiableOn ?_
    exact differentiable_exp.comp ((Differentiable.smul_const (by fun_prop) _).add (Differentiable.smul_const (by fun_prop) _))
  · exact fun z _ => exp_mem_Grp hJ ((Lie T J).add_mem ((Lie T J).smul_mem _ haL) ((Lie T J).smul_mem _ hbL))
  · intro z _ hq
    have h1 : (z 0 - 1) * (z 0 + 1) = 0 := by
      simp only [qf, Finset.univ_unique, Finset.sum_singleton] at hq
      have : z 0 ^ 2 = 1 := hq
      linear_combination this
    have hz : z = fun _ => z 0 := by funext i; rw [Subsingleton.elim i 0]
    rcases mul_eq_zero.1 h1 with h | h
    · have h : z 0 = ((1:ℝ):ℂ) := by rw [sub_eq_zero.1 h]; simp
      rw [hz, h, ← ha]
      norm_num
      exact exp_lg (by linarith)
    · have h : z 0 = ((-1:ℝ):ℂ) := by rw [eq_neg_of_add_eq_zero_left h]; simp
      rw [hz, h, ← hb]
      norm_num
      exact exp_lg (by linarith)
  · intro x hx
    have h0 := abs_le.1 (RB_re hx 0)
    have hn : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → x 0 = x 0 → ‖(s:ℂ)‖ ≤ 1 := fun s h1 h2 _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]; exact h2
    have hx0 : x 0 = ((x 0).re : ℂ) := by apply Complex.ext <;> simp [hx.1 0]
    have e1 : ‖(1+x 0)/2‖ ≤ 1 := by
      have := hn ((1+(x 0).re)/2) (by linarith) (by linarith) rfl
      rw [hx0]; push_cast at this; exact this
    have e2 : ‖(1-x 0)/2‖ ≤ 1 := by
      have := hn ((1-(x 0).re)/2) (by linarith) (by linarith) rfl
      rw [hx0]; push_cast at this; exact this
    have e3 : ‖((1+x 0)/2) • lg a + ((1-x 0)/2) • lg b‖ ≤ 4 * δ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      nlinarith [norm_nonneg (lg a), norm_nonneg (lg b)]
    have := norm_exp_sub_one_le (e3.trans (by linarith))
    linarith

theorem EP_all (k : ℕ) : EP.{u} (k+1) := by
  induction k with
  | zero => exact EP_one
  | succ k ih => exact EP_step ih

end Oka

end PJ

section PK

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section Pol
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- closed two sided ideal, stable under the involution -/
structure Idl (T : AInv A) (J : NonUnitalSubalgebra ℂ A) : Prop where
  c : IsClosed (J : Set A)
  s : ∀ b ∈ J, T.t b ∈ J
  l : ∀ a, ∀ b ∈ J, a * b ∈ J
  r : ∀ a, ∀ b ∈ J, b * a ∈ J

/-- unit vectors -/
def Un (T : AInv A) (E u : A) : Prop := T.t u * u = E ∧ u * E = u

/-- polar normalisation -/
noncomputable def po (T : AInv A) (B : A) : A := B * NormedSpace.exp (-((1/2:ℂ) • lg (T.t B * B)))
/-- matrix moving `u` to `v` -/
noncomputable def Bb (T : AInv A) (u v : A) : A := v * T.t u + (1 - v * T.t v) * (1 - u * T.t u)
/-- rotation moving `u` to `v` -/
noncomputable def rr (T : AInv A) (u v : A) : A := po T (Bb T u v)

variable {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {E u v : A}

theorem Un.E_t (h : Un T E u) : T.t E = E := by rw [← h.1, T.mul', T.inv']
theorem Un.E_E (h : Un T E u) : E * E = E := by
  nth_rewrite 1 [← h.1]; rw [mul_assoc, h.2, h.1]

theorem Un.proj (h : Un T E u) : (1 - u * T.t u) * u = 0 := by
  rw [sub_mul, one_mul, mul_assoc, h.1, h.2, sub_self]

theorem Bb_mul (hu : Un T E u) (hv : Un T E v) : Bb T u v * u = v := by
  rw [Bb, add_mul, mul_assoc, hu.1, hv.2, mul_assoc, hu.proj, mul_zero, add_zero]

theorem t_Bb : T.t (Bb T u v) = Bb T v u := by
  simp only [Bb, map_add, map_sub, T.mul', T.inv', T.one']

theorem Bb_self (hu : Un T E u) : Bb T u u = 1 := by
  have h1 : (1 - u * T.t u) * (1 - u * T.t u) = 1 - u * T.t u := by
    conv_lhs => rw [mul_sub, ← mul_assoc, hu.proj, zero_mul, sub_zero, mul_one]
  rw [Bb, h1]; abel

theorem S_bound [CompleteSpace A] {B : A} {a : ℝ} (ha : a ≤ 1/8) (h : ‖B - 1‖ ≤ a) : ‖1 - T.t B * B‖ ≤ 3 * a := by
  have h0 : 0 ≤ a := (norm_nonneg _).trans h
  have h1 : ‖T.t B - 1‖ ≤ a := by rw [← T.norm' (B - 1), map_sub, T.one'] at h; exact h
  have := norm_one_add_mul h1 h
  rw [norm_sub_rev]; nlinarith

theorem Bb_small {M : ℝ} (hu : Un T E u) (h1 : ‖u‖ ≤ M) (h2 : ‖v‖ ≤ M) :
    ‖Bb T u v - 1‖ ≤ (3 * M + 2 * M ^ 3) * ‖v - u‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h1
  have e : Bb T u v - 1 = (v - u) * T.t u + (- ((v - u) * T.t v + u * T.t (v - u)) + ((v - u) * T.t v + u * T.t (v - u)) * (u * T.t u)) := by
    rw [← Bb_self hu]; simp only [Bb, map_sub]; noncomm_ring
  have h3 : ‖T.t u‖ ≤ M := by rwa [T.norm']
  have h4 : ‖T.t v‖ ≤ M := by rwa [T.norm']
  have hd := norm_nonneg (v - u)
  have a1 : ‖(v - u) * T.t u‖ ≤ ‖v-u‖ * M := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h3 hd)
  have a2 : ‖(v - u) * T.t v + u * T.t (v - u)‖ ≤ 2 * M * ‖v - u‖ := by
    refine (norm_add_le _ _).trans ?_
    have b1 : ‖(v - u) * T.t v‖ ≤ ‖v-u‖ * M := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h4 hd)
    have b2 : ‖u * T.t (v - u)‖ ≤ M * ‖v-u‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [T.norm']; exact mul_le_mul_of_nonneg_right h1 hd
    linarith
  have a3 : ‖u * T.t u‖ ≤ M * M := (norm_mul_le _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) hM)
  have a4 : ‖((v - u) * T.t v + u * T.t (v - u)) * (u * T.t u)‖ ≤ 2 * M * ‖v - u‖ * (M * M) :=
    (norm_mul_le _ _).trans (mul_le_mul a2 a3 (norm_nonneg _) (by positivity))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (- ((v - u) * T.t v + u * T.t (v - u))) (((v - u) * T.t v + u * T.t (v - u)) * (u * T.t u))
  rw [norm_neg] at this
  nlinarith

section Cong
variable (hI : Idl T J) {a a' b b' : A}
include hI
theorem Idl.mul (h1 : a - a' ∈ J) (h2 : b - b' ∈ J) : a * b - a' * b' ∈ J := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by noncomm_ring
  rw [e]; exact J.add_mem (hI.r _ _ h1) (hI.l _ _ h2)
theorem Idl.pow (h1 : a - a' ∈ J) (n : ℕ) : a ^ n - a' ^ n ∈ J := by
  induction n with
  | zero => simp [J.zero_mem]
  | succ n ih => rw [pow_succ, pow_succ]; exact hI.mul ih h1
theorem Idl.tt (h1 : a - a' ∈ J) : T.t a - T.t a' ∈ J := by rw [← map_sub]; exact hI.s _ h1
omit hI in
theorem Idl.add (h1 : a - a' ∈ J) (h2 : b - b' ∈ J) : (a + b) - (a' + b') ∈ J := by
  rw [add_sub_add_comm]; exact J.add_mem h1 h2
omit hI in
theorem Idl.sub (h1 : a - a' ∈ J) (h2 : b - b' ∈ J) : (a - b) - (a' - b') ∈ J := by
  rw [sub_sub_sub_comm]; exact sub_mem h1 h2
omit hI in
theorem Idl.rfl' : a - a ∈ J := by rw [sub_self]; exact J.zero_mem
theorem Idl.Bb {u v u' v' : A} (h1 : u - u' ∈ J) (h2 : v - v' ∈ J) : Bb T u v - Bb T u' v' ∈ J :=
  Idl.add (hI.mul h2 (hI.tt h1)) (hI.mul (Idl.sub Idl.rfl' (hI.mul h2 (hI.tt h2))) (Idl.sub Idl.rfl' (hI.mul h1 (hI.tt h1))))
variable [CompleteSpace A]
theorem Idl.exp (h1 : a - a' ∈ J) : NormedSpace.exp a - NormedSpace.exp a' ∈ J := by
  refine hI.c.mem_of_tendsto ((exp_hasSum a).sub (exp_hasSum a')) (Eventually.of_forall fun s =>
    J.toSubmodule.sum_mem fun n _ => ?_)
  rw [← smul_sub]; exact J.smul_mem _ (hI.pow h1 n)
theorem Idl.lg (h1 : a - a' ∈ J) (h2 : ‖1 - a‖ < 1) (h3 : ‖1 - a'‖ < 1) : lg a - lg a' ∈ J := by
  refine hI.c.mem_of_tendsto ((summable_banachLog h2).hasSum.sub (summable_banachLog h3).hasSum) (Eventually.of_forall fun s =>
    J.toSubmodule.sum_mem fun n _ => ?_)
  rw [← neg_sub', ← smul_sub]
  exact J.neg_mem (J.smul_mem _ (hI.pow (Idl.sub Idl.rfl' h1) _))
theorem Idl.po {B B' : A} (h1 : B - B' ∈ J) (h2 : ‖1 - T.t B * B‖ < 1) (h3 : ‖1 - T.t B' * B'‖ < 1) :
    po T B - po T B' ∈ J := by
  refine hI.mul h1 (hI.exp ?_)
  rw [← neg_sub', ← smul_sub]
  exact J.neg_mem (J.smul_mem _ (hI.lg (hI.mul (hI.tt h1) h1) h2 h3))
end Cong

variable [CompleteSpace A]

theorem po_left {B : A} (h : ‖1 - T.t B * B‖ < 1) : T.t (po T B) * po T B = 1 := by
  set S := T.t B * B with hS
  have h1 : T.t S = S := by rw [hS, T.mul', T.inv']
  have h2 : T.t (lg S) = lg S := by
    have := T.lg' h
    rwa [h1] at this
  have h3 : T.t (NormedSpace.exp (-((1/2:ℂ) • lg S))) = NormedSpace.exp (-((1/2:ℂ) • lg S)) := by
    rw [T.exp', map_neg, map_smul, h2]
  have c1 : Commute (-((1/2:ℂ) • lg S)) (lg S) := ((Commute.refl (lg S)).smul_left _).neg_left
  rw [po, T.mul', ← hS, h3]
  calc _ = NormedSpace.exp (-((1/2:ℂ) • lg S)) * S * NormedSpace.exp (-((1/2:ℂ) • lg S)) := by rw [hS]; simp only [mul_assoc]
    _ = NormedSpace.exp (-((1/2:ℂ) • lg S)) * NormedSpace.exp (lg S) * NormedSpace.exp (-((1/2:ℂ) • lg S)) := by rw [exp_lg h]
    _ = 1 := by
      rw [← banachExp_add_of_commute c1, ← banachExp_add_of_commute]
      · rw [show -((1/2:ℂ) • lg S) + lg S + -((1/2:ℂ) • lg S) = 0 by module, NormedSpace.exp_zero]
      · exact (Commute.refl _).add_left c1.symm

theorem po_right {B : A} (h : ‖1 - T.t B * B‖ < 1) (hB : ‖1 - B‖ < 1) : po T B * T.t (po T B) = 1 := by
  have h1 : IsUnit B := by
    have := isUnit_one_sub_of_norm_lt_one hB
    rwa [sub_sub_cancel] at this
  have h2 : IsUnit (po T B) := h1.mul (banachExp_isUnit _)
  obtain ⟨w, hw⟩ := h2
  have h3 := left_inv_eq_right_inv (po_left h) (show po T B * ↑w⁻¹ = 1 by rw [← hw]; exact w.mul_inv)
  rw [h3, ← hw]; exact w.mul_inv

theorem po_small {B : A} {a : ℝ} (ha : a ≤ 1/8) (h : ‖B - 1‖ ≤ a) : ‖po T B - 1‖ ≤ 13 * a := by
  have h0 : 0 ≤ a := (norm_nonneg _).trans h
  have h1 := S_bound (T := T) ha h
  have h2 := norm_lg_le (h := T.t B * B) (by linarith)
  have h3 : ‖-((1/2:ℂ) • lg (T.t B * B))‖ ≤ 3 * a := by
    rw [norm_neg, norm_smul, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]; linarith
  have h4 := norm_exp_sub_one_le (h3.trans (by linarith))
  have h5 := norm_one_add_mul h (h4.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
  refine h5.trans ?_
  nlinarith

theorem rr_mul (hu : Un T E u) (hv : Un T E v) (h : ‖1 - T.t (Bb T u v) * Bb T u v‖ < 1) : rr T u v * u = v := by
  have h1 : T.t (Bb T u v) * Bb T u v * u = u := by rw [mul_assoc, Bb_mul hu hv, t_Bb, Bb_mul hv hu]
  have h2 := lg_mul_eq_zero h h1
  rw [rr, po, mul_assoc, exp_mul_eq (by rw [neg_mul, smul_mul_assoc, h2, smul_zero, neg_zero]), Bb_mul hu hv]

theorem rr_self (hu : Un T E u) : rr T u u = 1 := by
  have : lg (1:A) = 0 := by simp [lg, banachLog]
  rw [rr, Bb_self hu, po, T.one', one_mul, one_mul, this]; simp

theorem rr_mem (hI : Idl T J) (hu : Un T E u) (hs : ‖Bb T u v - 1‖ ≤ 1/8) (hJ : v - u ∈ J) :
    rr T u v ∈ Grp T J := by
  have h1 := S_bound (T := T) le_rfl hs
  refine ⟨po_left (h1.trans_lt (by norm_num)), po_right (h1.trans_lt (by norm_num)) ?_, ?_⟩
  · rw [norm_sub_rev]; exact hs.trans_lt (by norm_num)
  · rw [← rr_self hu]
    exact hI.po (hI.Bb Idl.rfl' hJ) (h1.trans_lt (by norm_num)) (by rw [Bb_self hu, T.one']; simp)

theorem rr_differentiableOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {Ω : Set V} (hΩ : IsOpen Ω)
    {u v : V → A} (hu : DifferentiableOn ℂ u Ω) (hv : DifferentiableOn ℂ v Ω)
    (h : ∀ z ∈ Ω, ‖1 - T.t (Bb T (u z) (v z)) * Bb T (u z) (v z)‖ < 1) :
    DifferentiableOn ℂ (fun z => rr T (u z) (v z)) Ω := by
  have htu := T.t.differentiable.comp_differentiableOn hu
  have htv := T.t.differentiable.comp_differentiableOn hv
  have h1 : DifferentiableOn ℂ (fun z => Bb T (u z) (v z)) Ω :=
    (hv.mul htu).add (((differentiableOn_const _).sub (hv.mul htv)).mul ((differentiableOn_const _).sub (hu.mul htu)))
  have h2 := T.t.differentiable.comp_differentiableOn h1
  exact h1.mul (differentiable_exp.comp_differentiableOn
    ((DifferentiableOn.const_smul (differentiableOn_lg hΩ (h2.mul h1) h) (1/2:ℂ)).neg))

end Pol
end Oka

end PK

section PL

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section PathLift
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {E : A}

theorem idl_JX (hI : Idl T J) (X : Type*) [TopologicalSpace X] [CompactSpace X] (X0 : Set X) :
    Idl (T.cm X) (JX J X X0) :=
  ⟨isClosed_JX hI.c X X0, stable_JX hI.s X X0,
   fun a b hb => ⟨fun x hx => by change a x * b x = 0; rw [hb.1 x hx, mul_zero], fun x => hI.l _ _ (hb.2 x)⟩,
   fun a b hb => ⟨fun x hx => by change b x * a x = 0; rw [hb.1 x hx, zero_mul], fun x => hI.r _ _ (hb.2 x)⟩⟩

theorem idl_top (T : AInv A) : Idl T ⊤ := ⟨isClosed_univ, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem un_cm {u : C(unitInterval, A)} : Un (T.cm unitInterval) (cst E) u ↔ ∀ s, Un T E (u s) := by
  constructor
  · exact fun h s => ⟨congrArg (fun f : C(unitInterval, A) => f s) h.1, congrArg (fun f : C(unitInterval, A) => f s) h.2⟩
  · exact fun h => ⟨by ext s; exact (h s).1, by ext s; exact (h s).2⟩

theorem un_kap {u : C(unitInterval, A)} (h : Un (T.cm unitInterval) (cst E) u) (σ : unitInterval) : Un (T.cm unitInterval) (cst E) (kap σ u) :=
  un_cm.2 fun s => un_cm.1 h _

theorem kap_zero' (u : C(unitInterval, A)) : kap 0 u = cst (u 0) := by
  ext s
  rw [kap_apply, show min s (0:unitInterval) = 0 from min_eq_right s.2.1]; rfl

/-- uniform fineness of partitions -/
theorem exists_fine' {K : Set C(unitInterval, A)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ h ∈ K, ∀ j, ‖kap (node m (j+1)) h - kap (node m j) h‖ ≤ ε := by
  have hu : UniformContinuousOn (fun p : unitInterval × C(unitInterval, A) => kap p.1 p.2) (univ ×ˢ K) :=
    (isCompact_univ.prod hK).uniformContinuousOn_of_continuous continuous_kap.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := (by positivity : (0:ℝ) < 1/δ).trans hm
    exact_mod_cast this
  refine ⟨m, hm0, fun g hg j => ?_⟩
  have h1 := h (node m j, g) ⟨mem_univ _, hg⟩ (node m (j+1), g) ⟨mem_univ _, hg⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    refine (dist_node m j hm0).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)] at hm ⊢; linarith)
  rw [dist_comm, dist_eq_norm] at h1
  exact h1.le

variable [CompleteSpace A]

/-- the lifted path -/
noncomputable def pr (T : AInv A) (u : C(unitInterval, A)) (m : ℕ) : ℕ → C(unitInterval, A)
  | 0 => 1
  | j+1 => rr (T.cm unitInterval) (kap (node m j) u) (kap (node m (j+1)) u) * pr T u m j

/-- fine partition -/
def Fine (T : AInv A) (u : C(unitInterval, A)) (m : ℕ) : Prop :=
  ∀ j, ‖Bb (T.cm unitInterval) (kap (node m j) u) (kap (node m (j+1)) u) - 1‖ ≤ 1/8

variable {u z : C(unitInterval, A)} {m : ℕ}

theorem Fine.lt (h : Fine T u m) (j : ℕ) : ‖1 - (T.cm unitInterval).t (Bb (T.cm unitInterval) (kap (node m j) u) (kap (node m (j+1)) u)) *
    Bb (T.cm unitInterval) (kap (node m j) u) (kap (node m (j+1)) u)‖ < 1 :=
  (S_bound le_rfl (h j)).trans_lt (by norm_num)

theorem pr_mul (hu : Un (T.cm unitInterval) (cst E) u) (h0 : u 0 = E) (hf : Fine T u m) (j : ℕ) :
    pr T u m j * cst E = kap (node m j) u := by
  induction j with
  | zero => rw [node_zero, kap_zero', h0, pr, one_mul]
  | succ j ih => rw [pr, mul_assoc, ih, rr_mul (un_kap hu _) (un_kap hu _) (hf.lt j)]

theorem pr_mem (hu : Un (T.cm unitInterval) (cst E) u) (hf : Fine T u m) (j : ℕ) : pr T u m j ∈ Gc T ⊤ := by
  induction j with
  | zero => exact one_mem_Grp
  | succ j ih =>
    refine mul_mem_Grp (rr_mem (idl_JX (idl_top T) unitInterval {0}) (un_kap hu _) (hf j) ⟨?_, fun _ => trivial⟩) ih
    rintro _ rfl
    change u (min 0 _) - u (min 0 _) = 0
    rw [show min (0:unitInterval) (node m (j+1)) = 0 from min_eq_left (node m (j+1)).2.1, show min (0:unitInterval) (node m j) = 0 from min_eq_left (node m j).2.1, sub_self]

theorem pr_congr (hI : Idl T J) (hz : Fine T z m) (hu : Fine T u m) (h : ∀ s, u s - z s ∈ J) (j : ℕ) (s : unitInterval) :
    pr T u m j s - pr T z m j s ∈ J := by
  have hI' := idl_JX hI unitInterval ∅
  suffices h : pr T u m j - pr T z m j ∈ JX J unitInterval ∅ from h.2 s
  have hk : ∀ σ, kap σ u - kap σ z ∈ JX J unitInterval ∅ := fun σ => ⟨fun _ h => h.elim, fun s => h _⟩
  induction j with
  | zero => exact Idl.rfl'
  | succ j ih => exact hI'.mul (hI'.po (hI'.Bb (hk _) (hk _)) (hu.lt j) (hz.lt j)) ih

/-- quotient of two lifted paths -/
theorem path_quot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (hI : Idl T J) {Ω C : Set V}
    (hΩ : IsOpen Ω) (hC : IsCompact C) (hCΩ : C ⊆ Ω) {u z : V → C(unitInterval, A)} (hu : DifferentiableOn ℂ u Ω)
    (hz : DifferentiableOn ℂ z Ω) (huU : ∀ p ∈ C, ∀ s, Un T E (u p s)) (hzU : ∀ p ∈ C, ∀ s, Un T E (z p s))
    (hu0 : ∀ p ∈ C, u p 0 = E) (hz0 : ∀ p ∈ C, z p 0 = E) (huz : ∀ p ∈ C, ∀ s, u p s - z p s ∈ J) :
    ∃ U : Set V, IsOpen U ∧ C ⊆ U ∧ ∃ φ : V → C(unitInterval, A), DifferentiableOn ℂ φ U ∧ ∀ p ∈ C, φ p ∈ Gc T J ∧ φ p * z p = u p := by
  have huc := hu.continuousOn.mono hCΩ
  have hzc := hz.continuousOn.mono hCΩ
  have hK : IsCompact (u '' C ∪ z '' C) := (hC.image_of_continuousOn huc).union (hC.image_of_continuousOn hzc)
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 < M ∧ ∀ h ∈ u '' C ∪ z '' C, ‖h‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    exact ⟨max M 1, by positivity, fun h hh => (hM h hh).trans (le_max_left _ _)⟩
  obtain ⟨m, hm, hfine⟩ := exists_fine' hK (show 0 < 1/8/(3*M+2*M^3) by positivity)
  have key : ∀ h ∈ u '' C ∪ z '' C, Un (T.cm unitInterval) (cst E) h → Fine T h m := by
    intro h hh hU j
    refine (Bb_small (un_kap hU _) ((norm_kap_le _ _).trans (hM h hh)) ((norm_kap_le _ _).trans (hM h hh))).trans ?_
    calc _ ≤ (3*M+2*M^3) * (1/8/(3*M+2*M^3)) := mul_le_mul_of_nonneg_left (hfine h hh j) (by positivity)
      _ = 1/8 := by field_simp
  have huF : ∀ p ∈ C, Fine T (u p) m := fun p hp => key _ (Or.inl ⟨p, hp, rfl⟩) (un_cm.2 (huU p hp))
  have hzF : ∀ p ∈ C, Fine T (z p) m := fun p hp => key _ (Or.inr ⟨p, hp, rfl⟩) (un_cm.2 (hzU p hp))
  -- domain of smoothness
  set S : (V → C(unitInterval, A)) → ℕ → V → ℝ := fun w j p => ‖1 - (T.cm unitInterval).t (Bb (T.cm unitInterval) (kap (node m j) (w p)) (kap (node m (j+1)) (w p))) *
    Bb (T.cm unitInterval) (kap (node m j) (w p)) (kap (node m (j+1)) (w p))‖ with hS
  have hSc : ∀ w : V → C(unitInterval, A), DifferentiableOn ℂ w Ω → ∀ j, ContinuousOn (S w j) Ω := by
    intro w hw j
    have a1 : ∀ σ, ContinuousOn (fun p => kap σ (w p)) Ω := fun σ => (kap σ).continuous.comp_continuousOn hw.continuousOn
    have a2 : ∀ σ, ContinuousOn (fun p => (T.cm unitInterval).t (kap σ (w p))) Ω := fun σ => (T.cm unitInterval).t.continuous.comp_continuousOn (a1 σ)
    have a3 : ContinuousOn (fun p => Bb (T.cm unitInterval) (kap (node m j) (w p)) (kap (node m (j+1)) (w p))) Ω :=
      ((a1 _).mul (a2 _)).add ((continuousOn_const.sub ((a1 _).mul (a2 _))).mul (continuousOn_const.sub ((a1 _).mul (a2 _))))
    exact (continuousOn_const.sub (((T.cm unitInterval).t.continuous.comp_continuousOn a3).mul a3)).norm
  set U : Set V := ⋂ j ∈ Finset.range m, (Ω ∩ S u j ⁻¹' Iio 1) ∩ (Ω ∩ S z j ⁻¹' Iio 1) with hU
  have hUo : IsOpen (Ω ∩ U) := hΩ.inter (isOpen_biInter_finset fun j _ =>
    ((hSc u hu j).isOpen_inter_preimage hΩ isOpen_Iio).inter ((hSc z hz j).isOpen_inter_preimage hΩ isOpen_Iio))
  have hUj : ∀ p ∈ Ω ∩ U, ∀ j < m, S u j p < 1 ∧ S z j p < 1 := by
    intro p hp j hj
    have := mem_iInter₂.1 hp.2 j (Finset.mem_range.2 hj)
    exact ⟨this.1.2, this.2.2⟩
  have hprd : ∀ w : V → C(unitInterval, A), DifferentiableOn ℂ w Ω → (∀ p ∈ Ω ∩ U, ∀ j < m, S w j p < 1) → ∀ j ≤ m,
      DifferentiableOn ℂ (fun p => pr T (w p) m j) (Ω ∩ U) := by
    intro w hw hlt j
    induction j with
    | zero => exact fun _ => differentiableOn_const _
    | succ j ih =>
      intro hj
      have hw' := hw.mono (inter_subset_left (t := U))
      exact (rr_differentiableOn hUo ((kap (A := A) _).differentiable.comp_differentiableOn hw')
        ((kap (A := A) _).differentiable.comp_differentiableOn hw') (fun p hp => hlt p hp j hj)).mul (ih (Nat.le_of_succ_le hj))
  refine ⟨Ω ∩ U, hUo, fun p hp => ⟨hCΩ hp, mem_iInter₂.2 fun j _ => ⟨⟨hCΩ hp, (huF p hp).lt j⟩, ⟨hCΩ hp, (hzF p hp).lt j⟩⟩⟩,
    fun p => pr T (u p) m m * (T.cm unitInterval).t (pr T (z p) m m), ?_, fun p hp => ?_⟩
  · exact (hprd u hu (fun p hp j hj => (hUj p hp j hj).1) m le_rfl).mul
      ((T.cm unitInterval).t.differentiable.comp_differentiableOn (hprd z hz (fun p hp j hj => (hUj p hp j hj).2) m le_rfl))
  · have u1 := pr_mem (un_cm.2 (huU p hp)) (huF p hp) m
    have z1 := pr_mem (un_cm.2 (hzU p hp)) (hzF p hp) m
    have u2 := pr_mul (un_cm.2 (huU p hp)) (hu0 p hp) (huF p hp) m
    have z2 := pr_mul (un_cm.2 (hzU p hp)) (hz0 p hp) (hzF p hp) m
    rw [node_self hm, kap_one] at u2 z2
    have h3 := mul_mem_Grp u1 (inv_mem_Grp (T := T.cm unitInterval) (J := Jc (⊤ : NonUnitalSubalgebra ℂ A)) (idl_JX (idl_top T) unitInterval {0}).s z1)
    refine ⟨⟨h3.1, h3.2.1, h3.2.2.1, fun s => ?_⟩, ?_⟩
    · have e : (pr T (u p) m m * (T.cm unitInterval).t (pr T (z p) m m) - 1) = (pr T (u p) m m - pr T (z p) m m) * (T.cm unitInterval).t (pr T (z p) m m) := by
        rw [sub_mul, z1.2.1]
      rw [e]
      exact hI.r _ _ (pr_congr hI (hzF p hp) (huF p hp) (huz p hp) m s)
    · change _ * _ * z p = u p
      nth_rewrite 2 [← z2]
      rw [mul_assoc, ← mul_assoc ((T.cm unitInterval).t _), z1.1, one_mul, u2]

end PathLift
end Oka

end PL

section PM

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section Frame
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {T : AInv A} {n : ℕ} {e : Fin (n+1) → A}

/-- orthonormal frame (matrix units of one column) -/
structure Fra (T : AInv A) (e : Fin (n+1) → A) : Prop where
  o : ∀ i j, T.t (e i) * e j = if i = j then e 0 else 0
  r : ∀ i, e i * e 0 = e i
  b : ∀ i, ‖e i‖ ≤ 1

/-- the tautological vector -/
noncomputable def Ze (e : Fin (n+1) → A) (z : Fin (n+1) → ℂ) : A := ∑ i, z i • e i

variable (hF : Fra T e)
include hF

theorem Fra.t0 : T.t (e 0) = e 0 := by
  have h := hF.o 0 0
  rw [if_pos rfl] at h
  have h2 := congrArg T.t h
  rw [T.mul', T.inv', h] at h2
  exact h2.symm
theorem Fra.e0 (i : Fin n) : e 0 * e i.succ = 0 := by
  have h := hF.o 0 i.succ
  rwa [hF.t0, if_neg (Fin.succ_ne_zero i).symm] at h
theorem Fra.un0 : Un T (e 0) (e 0) := ⟨by rw [hF.t0, hF.r], hF.r 0⟩

theorem Ze_r (z : Fin (n+1) → ℂ) : Ze e z * e 0 = Ze e z := by
  simp only [Ze, Finset.sum_mul, smul_mul_assoc, hF.r]

theorem Ze_dot (z w : Fin (n+1) → ℂ) : T.t (Ze e z) * Ze e w = (∑ i, z i * w i) • e 0 := by
  simp only [Ze, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hF.o, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, smul_smul, mul_comm]
  · intro j _ hj; rw [if_neg hj, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem Ze_qf (z : Fin (n+1) → ℂ) : T.t (Ze e z) * Ze e z = qf z • e 0 := by
  rw [Ze_dot hF]; simp only [qf, sq]

theorem Ze_un {z : Fin (n+1) → ℂ} (hz : qf z = 1) : Un T (e 0) (Ze e z) :=
  ⟨by rw [Ze_qf hF, hz, one_smul], Ze_r hF z⟩

omit hF in
theorem Ze_cons (a : ℂ) (w : Fin n → ℂ) : Ze e (Fin.cons a w) = a • e 0 + ∑ j, w j • e j.succ := by
  rw [Ze, Fin.sum_univ_succ]; simp

omit hF in
theorem Ze_nP : Ze e (nP n) = e 0 := by rw [nP, Ze_cons]; simp

omit hF in
theorem differentiable_Ze : Differentiable ℂ (Ze e) :=
  Differentiable.fun_sum fun i _ => (differentiable_apply i).smul_const (e i)

theorem Ze_norm (z : Fin (n+1) → ℂ) {B : ℝ} (hB : ∀ i, ‖z i‖ ≤ B) : ‖Ze e z‖ ≤ (n+1) * B := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), ‖z i • e i‖ ≤ B := fun i _ => by
    rw [norm_smul]
    have := hF.b i
    have := hB i
    nlinarith [norm_nonneg (z i), norm_nonneg (e i)]
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- the tail vector -/
noncomputable def tl (e : Fin (n+1) → A) (z : Fin (n+1) → ℂ) : A := ∑ j : Fin n, z j.succ • e j.succ

theorem tl_r (z : Fin (n+1) → ℂ) : tl e z * e 0 = tl e z := by
  simp only [tl, Finset.sum_mul, smul_mul_assoc, hF.r]
theorem e0_tl (z : Fin (n+1) → ℂ) : e 0 * tl e z = 0 := by
  simp only [tl, Finset.mul_sum, mul_smul_comm, hF.e0, smul_zero, Finset.sum_const_zero]
theorem tl_dot (z : Fin (n+1) → ℂ) : T.t (tl e z) * tl e z = (qf z - z 0 ^ 2) • e 0 := by
  have h1 : tl e z = Ze e (Fin.cons 0 fun j => z j.succ) := by rw [Ze_cons]; simp [tl]
  rw [h1, Ze_qf hF, qf_cons, qf_succ z]; congr 1; ring
end Frame

section Cayley
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {T : AInv A}

/-- Cayley rotation -/
noncomputable def cay (T : AInv A) (w : A) (s : ℂ) : A := 1 + (2/(1+s)) • ((w - T.t w) + (w - T.t w) * (w - T.t w))

variable {E w : A} {s : ℂ} (h1 : w * E = w) (h2 : E * w = 0) (h3 : T.t w * w = s • E) (hE : T.t E = E)
include h1 h2 hE

theorem cay_ww : w * w = 0 := by nth_rewrite 1 [← h1]; rw [mul_assoc, h2, mul_zero]
theorem cay_tE : T.t w * E = 0 := by
  have := congrArg T.t h2; rwa [T.mul', hE, map_zero] at this
theorem cay_Et : E * T.t w = T.t w := by
  have := congrArg T.t h1; rwa [T.mul', hE] at this

include h3
theorem cay_KK : (w - T.t w) * (w - T.t w) = - (w * T.t w) - s • E := by
  have e1 := cay_ww h1 h2 hE
  have e2 : T.t w * T.t w = 0 := by rw [← T.mul', e1, map_zero]
  rw [sub_mul, mul_sub, mul_sub, e1, e2, h3]; abel
theorem cay_KKK : (w - T.t w) * (w - T.t w) * (w - T.t w) = - s • (w - T.t w) := by
  have e1 := cay_ww h1 h2 hE
  have e2 : T.t w * T.t w = 0 := by rw [← T.mul', e1, map_zero]
  rw [cay_KK h1 h2 h3 hE]
  simp only [sub_mul, mul_sub, neg_mul, smul_mul_assoc, mul_assoc, e2, h3, h2, mul_zero, cay_Et h1 h2 hE, mul_smul_comm, h1, smul_zero]
  module

theorem cay_left (hs : 1 + s ≠ 0) : T.t (cay T w s) * cay T w s = 1 := by
  set K := w - T.t w with hK
  have hT : T.t K = - K := by rw [hK, map_sub, T.inv', neg_sub]
  have h4 : K * K * K = - s • K := cay_KKK h1 h2 h3 hE
  set a : ℂ := 2/(1+s) with ha
  have ha' : a * (1 + s) = 2 := by rw [ha]; field_simp
  have e : cay T w s = 1 + a • (K + K * K) := rfl
  have h5 : K * K * K * K = - s • (K * K) := by rw [h4, smul_mul_assoc]
  rw [e, map_add, T.one', map_smul, map_add, T.mul', hT, neg_mul_neg]
  have e2 : (1 + a • (-K + K*K)) * (1 + a • (K + K*K)) = 1 + (2*a - a^2) • (K*K) + a^2 • (K*K*K*K) := by
    simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm, neg_mul, smul_neg, ← mul_assoc, smul_smul]
    module
  rw [e2, h5, smul_smul, add_assoc, ← add_smul]
  have : 2*a - a^2 + a^2 * -s = 0 := by linear_combination (-a) * ha'
  rw [this, zero_smul, add_zero]

theorem cay_right (hs : 1 + s ≠ 0) : cay T w s * T.t (cay T w s) = 1 := by
  set K := w - T.t w with hK
  have hT : T.t K = - K := by rw [hK, map_sub, T.inv', neg_sub]
  have h4 : K * K * K = - s • K := cay_KKK h1 h2 h3 hE
  set a : ℂ := 2/(1+s) with ha
  have ha' : a * (1 + s) = 2 := by rw [ha]; field_simp
  have e : cay T w s = 1 + a • (K + K * K) := rfl
  have h5 : K * K * K * K = - s • (K * K) := by rw [h4, smul_mul_assoc]
  rw [e, map_add, T.one', map_smul, map_add, T.mul', hT, neg_mul_neg]
  have e2 : (1 + a • (K + K*K)) * (1 + a • (-K + K*K)) = 1 + (2*a - a^2) • (K*K) + a^2 • (K*K*K*K) := by
    simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm, mul_neg, smul_neg, ← mul_assoc, smul_smul]
    module
  rw [e2, h5, smul_smul, add_assoc, ← add_smul]
  have : 2*a - a^2 + a^2 * -s = 0 := by linear_combination (-a) * ha'
  rw [this, zero_smul, add_zero]

theorem cay_E (hs : 1 + s ≠ 0) (hEE : E * E = E) : cay T w s * E = ((1-s)/(1+s)) • E + (2/(1+s)) • w := by
  have e1 : (w - T.t w) * E = w := by rw [sub_mul, h1, cay_tE h1 h2 hE, sub_zero]
  have e2 : (w - T.t w) * w = - s • E := by rw [sub_mul, cay_ww h1 h2 hE, h3, zero_sub, neg_smul]
  rw [cay, add_mul, one_mul, smul_mul_assoc, add_mul, mul_assoc, e1, e2]
  have : (1-s)/(1+s) = 1 - (2/(1+s)) * s := by field_simp; ring
  rw [this]; module
end Cayley

section CayU
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : AInv A} {k : ℕ} {e : Fin (k+2) → A}

/-- path of rotations along the contraction -/
noncomputable def cU (T : AInv A) (e : Fin (k+2) → A) (t : ℝ) (z : Fin (k+2) → ℂ) : A :=
  cay T (((t:ℂ)/(1+z 0)) • tl e z) ((t:ℂ)^2/(1+z 0)^2 * (qf z - z 0^2))

/-- domain of the Cayley path -/
def Uq (k : ℕ) : Set (Fin (k+2) → ℂ) := {z | -(2/3) < (z 0).re ∧ ∀ t : unitInterval, (1 + z 0)^2 + (t:ℝ)^2 * (qf z - z 0^2) ≠ 0}

theorem isOpen_Uq : IsOpen (Uq k) := by
  refine (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))).inter ?_
  change IsOpen {z : Fin (k+2) → ℂ | ∀ t : unitInterval, (1 + z 0)^2 + ((t:ℝ):ℂ)^2 * (qf z - z 0^2) ≠ 0}
  rw [isOpen_iff_eventually]
  intro z hz
  have h1 : ∀ t ∈ (univ : Set unitInterval), ∀ᶠ p : (Fin (k+2) → ℂ) × unitInterval in 𝓝 (z, t), (1 + p.1 0)^2 + ((p.2:ℝ):ℂ)^2 * (qf p.1 - p.1 0^2) ≠ 0 := by
    intro t _
    have hc : Continuous fun p : (Fin (k+2) → ℂ) × unitInterval => (1 + p.1 0)^2 + ((p.2:ℝ):ℂ)^2 * (qf p.1 - p.1 0^2) := by
      have := (differentiable_qf (k := k+2)).continuous
      fun_prop
    exact hc.continuousAt.eventually_ne (hz t)
  have h2 := (isCompact_univ (X := unitInterval)).eventually_forall_of_forall_eventually (x₀ := z)
    (P := fun (z : Fin (k+2) → ℂ) (t : unitInterval) => (1 + z 0)^2 + ((t:ℝ):ℂ)^2 * (qf z - z 0^2) ≠ 0) h1
  exact h2.mono fun x hx t => hx t (mem_univ t)

theorem one_add_ne {ζ : ℂ} (h : -(2/3) < ζ.re) : 1 + ζ ≠ 0 := fun h0 => by
  have := congrArg Complex.re h0
  simp at this; linarith

theorem Uq_s {z : Fin (k+2) → ℂ} (hz : z ∈ Uq k) (t : unitInterval) : 1 + ((t:ℝ):ℂ)^2/(1+z 0)^2 * (qf z - z 0^2) ≠ 0 := by
  have h1 := one_add_ne hz.1
  intro h0
  refine hz.2 t ?_
  field_simp at h0
  linear_combination h0

theorem Cp_sub_Uq {r : ℝ} : Cp k r ⊆ Uq k := by
  rintro z ⟨⟨h1, h2⟩, hq⟩
  have hq : qf z = 1 := hq
  have h3 : -(2/3) < (z 0).re := by linarith [h1.1]
  refine ⟨h3, fun t h0 => ?_⟩
  rw [hq] at h0
  have h4 : (1 + z 0) * cD t (z 0) = 0 := by rw [← h0, cD]; ring
  exact (mul_ne_zero (one_add_ne h3) (cD_ne t.2.1 t.2.2 h3)) h4

theorem RB_sub_Uq : RB (k+2) ∩ {x | -(1/4) ≤ (x 0).re} ⊆ Uq k := by
  rintro x ⟨hx, h1⟩
  have h1 : -(1/4) ≤ (x 0).re := h1
  refine ⟨by linarith, fun t h0 => ?_⟩
  obtain ⟨y, rfl, hy⟩ := RB_iff.1 hx
  simp only [Complex.ofReal_re] at h1
  have h2 : qf (fun i => (y i : ℂ)) - (y 0 : ℂ)^2 = ((∑ j : Fin (k+1), y j.succ ^2 : ℝ) : ℂ) := by
    rw [qf_succ]; simp [qf]
  rw [h2] at h0
  have h3 : (1 + y 0)^2 + (t:ℝ)^2 * ∑ j : Fin (k+1), y j.succ ^2 = 0 := by
    have h0 : (1 + (y 0:ℂ))^2 + ((t:ℝ):ℂ)^2 * ((∑ j : Fin (k+1), y j.succ ^2 : ℝ) : ℂ) = 0 := h0
    exact_mod_cast h0
  have h4 : 0 ≤ ∑ j : Fin (k+1), y j.succ ^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_nonneg (sq_nonneg (t:ℝ)) h4]

variable (hF : Fra T e)
include hF

theorem cU_hyp (t : ℝ) (z : Fin (k+2) → ℂ) :
    ((((t:ℂ)/(1+z 0)) • tl e z) * e 0 = ((t:ℂ)/(1+z 0)) • tl e z) ∧ (e 0 * (((t:ℂ)/(1+z 0)) • tl e z) = 0) ∧
    T.t (((t:ℂ)/(1+z 0)) • tl e z) * (((t:ℂ)/(1+z 0)) • tl e z) = ((t:ℂ)^2/(1+z 0)^2 * (qf z - z 0^2)) • e 0 := by
  refine ⟨by rw [smul_mul_assoc, tl_r hF], by rw [mul_smul_comm, e0_tl hF, smul_zero], ?_⟩
  rw [map_smul, smul_mul_assoc, mul_smul_comm, tl_dot hF, smul_smul, smul_smul]
  congr 1; simp only [div_eq_mul_inv, ← inv_pow]; ring

theorem cU_grp {z : Fin (k+2) → ℂ} (hz : z ∈ Uq k) (t : unitInterval) : cU T e t z ∈ Grp T ⊤ := by
  obtain ⟨h1, h2, h3⟩ := cU_hyp hF t z
  exact ⟨cay_left h1 h2 h3 hF.t0 (Uq_s hz t), cay_right h1 h2 h3 hF.t0 (Uq_s hz t), trivial⟩

theorem cU_e0 {z : Fin (k+2) → ℂ} (hz : z ∈ Uq k) (hq : qf z = 1) (t : unitInterval) : cU T e t z * e 0 = Ze e (ct t z) := by
  obtain ⟨h1, h2, h3⟩ := cU_hyp hF t z
  have hs := Uq_s hz t
  have hz1 := one_add_ne hz.1
  have hD := cD_ne t.2.1 t.2.2 hz.1
  rw [cU, cay_E h1 h2 h3 hF.t0 hs (hF.r 0), ct, Ze_cons, hq]
  rw [hq] at hs
  have e1 : (1 + ((t:ℝ):ℂ)^2/(1+z 0)^2 * (1 - z 0^2)) = cD t (z 0) / (1 + z 0) := by
    rw [cD]; field_simp; ring
  congr 1
  · congr 1
    rw [e1, show (1 - ((t:ℝ):ℂ)^2/(1+z 0)^2 * (1 - z 0^2)) = ((1 - (t:ℝ)^2) + (1+(t:ℝ)^2) * z 0) / (1 + z 0) by field_simp; ring]
    field_simp
  · rw [e1, tl, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]; congr 1; field_simp

theorem cU_small {x : Fin (k+2) → ℂ} (hx : x ∈ RB (k+2) ∩ {x | -(1/4) ≤ (x 0).re}) (t : unitInterval) :
    ‖cU T e t x - 1‖ ≤ 2 * (4 * (k+2) + (4 * (k+2))^2) := by
  have hxU := RB_sub_Uq hx
  obtain ⟨hx, h1⟩ := hx
  have h1 : -(1/4) ≤ (x 0).re := h1
  have h2 : ‖((t:ℝ):ℂ)/(1+x 0)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    have h3 : 3/4 ≤ ‖1 + x 0‖ := by
      refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      simp; linarith
    rw [div_le_iff₀ (by linarith)]
    linarith [t.2.2]
  have h4 : ‖tl e x‖ ≤ k + 2 := by
    have e1 : tl e x = Ze e (Fin.cons 0 fun j => x j.succ) := by rw [Ze_cons]; simp [tl]
    rw [e1]
    refine (Ze_norm hF _ (B := 1) (fun i => ?_)).trans (by push_cast; linarith)
    refine Fin.cases (by simp) (fun j => ?_) i
    simpa using RB_norm hx j.succ
  set w := (((t:ℝ):ℂ)/(1+x 0)) • tl e x with hw
  have h5 : ‖w‖ ≤ 2 * (k+2) := by
    rw [hw, norm_smul]; exact mul_le_mul h2 h4 (norm_nonneg _) (by norm_num)
  have h6 : ‖w - T.t w‖ ≤ 4 * (k+2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [T.norm']; linarith
  have h7 : ‖(2:ℂ)/(1 + ((t:ℝ):ℂ)^2/(1+x 0)^2 * (qf x - x 0^2))‖ ≤ 2 := by
    obtain ⟨y, rfl, hy⟩ := RB_iff.1 hx
    have a2 : qf (fun i => (y i : ℂ)) - (y 0 : ℂ)^2 = ((∑ j : Fin (k+1), y j.succ ^2 : ℝ) : ℂ) := by
      rw [qf_succ]; simp [qf]
    have h4 : 0 ≤ ∑ j : Fin (k+1), y j.succ ^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [a2, show (2:ℂ)/(1 + ((t:ℝ):ℂ)^2/(1+(y 0:ℂ))^2 * ((∑ j : Fin (k+1), y j.succ ^2 : ℝ) : ℂ)) =
      ((2/(1 + (t:ℝ)^2/(1+y 0)^2 * ∑ j : Fin (k+1), y j.succ ^2) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    have h8 : 0 ≤ (t:ℝ)^2/(1+y 0)^2 * ∑ j : Fin (k+1), y j.succ ^2 := by positivity
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  rw [cU, cay, add_sub_cancel_left, norm_smul]
  refine mul_le_mul h7 ((norm_add_le _ _).trans (add_le_add h6 ((norm_mul_le _ _).trans ?_))) (norm_nonneg _) (by norm_num)
  rw [sq]; exact mul_le_mul h6 h6 (norm_nonneg _) (by positivity)

theorem U_exists {r : ℝ} (hr : 1 ≤ r) : ∃ U : (Fin (k+2) → ℂ) → C(unitInterval, A), DifferentiableOn ℂ U (bx (Op r (1/4)) (rho k r) 1) ∧
    (∀ z ∈ bx (Op r (1/4)) (rho k r) 1, U z ∈ Gc T ⊤) ∧
    (∀ z ∈ bx (Op r (1/4)) (rho k r) 1, qf z = 1 → ∀ s : unitInterval, U z s * e 0 = Ze e (ct s z)) ∧
    ∀ x ∈ RB (k+2), -(1/4) ≤ (x 0).re → ‖U x - 1‖ ≤ 2 * (4 * (k+2) + (4 * (k+2))^2) + 1 := by
  have hq := (differentiable_qf (k := k+2))
  obtain ⟨φ, hφd, hφ⟩ := exists_family (X := unitInterval) (isOpen_Uq (k := k)) (G := fun z s => cU T e s z) (by
      have hqc := hq.continuous
      have c0 : ContinuousOn (fun p : (Fin (k+2) → ℂ) × unitInterval => 1 + p.1 0) (Uq k ×ˢ univ) := by fun_prop
      have c1 : ContinuousOn (fun p : (Fin (k+2) → ℂ) × unitInterval => ((p.2:ℝ):ℂ)/(1+p.1 0)) (Uq k ×ˢ univ) :=
        ContinuousOn.div (by fun_prop) c0 fun p hp => one_add_ne hp.1.1
      have c2 : ContinuousOn (fun p : (Fin (k+2) → ℂ) × unitInterval => ((p.2:ℝ):ℂ)^2/(1+p.1 0)^2 * (qf p.1 - p.1 0^2)) (Uq k ×ˢ univ) :=
        (ContinuousOn.div (by fun_prop) (c0.pow 2) fun p hp => pow_ne_zero 2 (one_add_ne hp.1.1)).mul (by fun_prop)
      have c3 : ContinuousOn (fun p : (Fin (k+2) → ℂ) × unitInterval => (((p.2:ℝ):ℂ)/(1+p.1 0)) • tl e p.1) (Uq k ×ˢ univ) :=
        c1.smul (by unfold tl; fun_prop)
      have c4 := c3.sub (T.t.continuous.comp_continuousOn c3)
      exact continuousOn_const.add ((continuousOn_const.div (continuousOn_const.add c2) fun p hp => Uq_s hp.1 p.2).smul
        (c4.add (c4.mul c4))))
    (fun s z hz => by
      have h0 := one_add_ne hz.1
      have dz : DifferentiableAt ℂ (fun z : Fin (k+2) → ℂ => 1 + z 0) z := by fun_prop
      have d1 : DifferentiableAt ℂ (fun z : Fin (k+2) → ℂ => ((s:ℝ):ℂ)/(1+z 0)) z := diff_div (differentiableAt_const _) dz h0
      have d2 : DifferentiableAt ℂ (fun z : Fin (k+2) → ℂ => ((s:ℝ):ℂ)^2/(1+z 0)^2 * (qf z - z 0^2)) z :=
        (diff_div (differentiableAt_const _) (dz.pow 2) (pow_ne_zero 2 h0)).mul ((hq z).sub (by fun_prop))
      have d3 : DifferentiableAt ℂ (fun z : Fin (k+2) → ℂ => (((s:ℝ):ℂ)/(1+z 0)) • tl e z) z :=
        d1.smul (by unfold tl; fun_prop)
      have d4 := d3.sub (T.t.differentiableAt.comp z d3)
      exact ((differentiableAt_const _).add ((diff_div (differentiableAt_const _) ((differentiableAt_const _).add d2) (Uq_s hz s)).smul
        (d4.add (d4.mul d4)))).differentiableWithinAt)
  have hφG : ∀ z ∈ Uq k, φ z ∈ Gc T ⊤ := by
    intro z hz
    refine mem_Grp_cm.2 ⟨fun x hx => ?_, fun s => by rw [hφ z hz]; exact cU_grp hF hz s⟩
    obtain rfl : x = 0 := hx
    rw [hφ z hz]; simp [cU, cay]
  have hT : ∀ b ∈ (⊤ : NonUnitalSubalgebra ℂ A), T.t b ∈ (⊤ : NonUnitalSubalgebra ℂ A) := fun _ _ => trivial
  obtain ⟨U, hUd, hUG, hUZ, hU⟩ := one_side (Ω := bx (Op r (1/4)) (rho k r) 1) (J := (⊤ : NonUnitalSubalgebra ℂ A)) (J1 := (⊤ : NonUnitalSubalgebra ℂ A))
    (T := T) (u := fun _ => 1) (Z0 := 1)
    (W0 := φ) (φ := φ) isClosed_univ hT
    (isOpen_bx (isOpen_Op r (1/4)) _ _) isOpen_Uq (isCompact_Cp r) Cp_sub_Uq hφd
    (fun z hz => hφG z (Cp_sub_Uq hz)) (fun z hz t ht => bx_update_Cp hr hz ht)
    (differentiableOn_const _) (fun _ _ => one_mem_Grp)
    (fun z hz s b hb => trivial) (fun z hz s b hb => trivial) hT
    (by rw [T.one']; simp) (fun b hb => trivial)
    isCompact_RB_half (RB_half_sub hr) (fun x hx => hx.1.1)
    (hφd.continuousOn.mono RB_sub_Uq) (fun x hx => hφG x (RB_sub_Uq hx)) (fun x hx hq => rfl) one_pos
  refine ⟨U, hUd, hUG, fun z hz hq s => ?_, fun x hx hx0 => ?_⟩
  · have h1 := hUZ z hz hq
    have e1 : cst (1:A) = 1 := rfl
    rw [e1, mul_one, mul_one, mul_one] at h1
    have hz' : z ∈ Uq k := by
      have := Cp_sub_Uq (bx_update_Cp hr hz (t := z 1) (sq_of_qf hq))
      rwa [Function.update_eq_self] at this
    rw [h1, hφ z hz', cU_e0 hF hz' hq]
  · have h1 := hU x ⟨hx, hx0⟩
    have h2 : ‖φ x - 1‖ ≤ 2 * (4 * (k+2) + (4 * (k+2))^2) := (ContinuousMap.norm_le _ (by positivity)).2 fun s => by
      change ‖φ x s - 1‖ ≤ _
      rw [hφ x (RB_sub_Uq ⟨hx, hx0⟩)]; exact cU_small hF ⟨hx, hx0⟩ s
    have := norm_add_le (U x - φ x) (φ x - 1)
    rw [sub_add_sub_cancel] at this
    linarith
end CayU
end Oka

end PM

section PN

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section Radial
variable {k : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- part of the real sphere -/
def Sp (k : ℕ) : Set (Fin (k+1) → ℂ) := {x | x ∈ RB (k+1) ∧ qf x = 1 ∧ -(1/2) ≤ (x 0).re}

/-- radius -/
noncomputable def nr (x : Fin (k+1) → ℂ) : ℝ := Real.sqrt (∑ i, (x i).re ^ 2)

theorem continuous_nr : Continuous (nr (k := k)) := by unfold nr; fun_prop

theorem nr_le {x : Fin (k+1) → ℂ} (hx : x ∈ RB (k+1)) : nr x ≤ 1 := Real.sqrt_le_one.2 hx.2

theorem nr_one {x : Fin (k+1) → ℂ} (hx : x ∈ RB (k+1)) (hq : qf x = 1) : nr x = 1 := by
  obtain ⟨y, rfl, -⟩ := RB_iff.1 hx
  have : ∑ i, y i ^ 2 = 1 := by simp only [qf] at hq; exact_mod_cast hq
  simp [nr, this]

theorem radial_ext (L : Submodule ℂ B) {β : (Fin (k+1) → ℂ) → B} {M : ℝ} (hβ : ContinuousOn β (Sp k))
    (hL : ∀ x ∈ Sp k, β x ∈ L) (hM : ∀ x ∈ Sp k, ‖β x‖ ≤ M) (hM0 : 0 ≤ M) :
    ∃ β' : (Fin (k+1) → ℂ) → B, ContinuousOn β' (RB (k+1) ∩ {x | -(1/4) ≤ (x 0).re}) ∧
      ∀ x ∈ RB (k+1) ∩ {x | -(1/4) ≤ (x 0).re}, β' x ∈ L ∧ ‖β' x‖ ≤ M ∧ (qf x = 1 → β' x = β x) := by
  set K := RB (k+1) ∩ {x | -(1/4) ≤ (x 0).re} with hK
  have hKc : IsClosed K := (isCompact_RB _).isClosed.inter
    (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply 0)))
  set χ : (Fin (k+1) → ℂ) → ℝ := fun x => max 0 (2 * nr x - 1) with hχ
  have hχc : Continuous χ := by have := continuous_nr (k := k); fun_prop
  set p : (Fin (k+1) → ℂ) → (Fin (k+1) → ℂ) := fun x => (((nr x)⁻¹ : ℝ) : ℂ) • x with hp
  have hpS : ∀ x ∈ K ∩ {x | 1/2 ≤ nr x}, p x ∈ Sp k := by
    rintro x ⟨⟨hx, h1⟩, h2⟩
    have h1 : -(1/4) ≤ (x 0).re := h1
    have h2 : 1/2 ≤ nr x := h2
    obtain ⟨y, rfl, hy⟩ := RB_iff.1 hx
    set N := nr (fun i => (y i : ℂ)) with hN
    have hN0 : 0 < N := by linarith
    have hNs : N ^ 2 = ∑ i, y i ^ 2 := by
      rw [hN, nr, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; simp
    have e : p (fun i => (y i : ℂ)) = fun i => ((N⁻¹ * y i : ℝ) : ℂ) := by
      funext i; simp [hp, hN]
    have hs : ∑ i, (N⁻¹ * y i)^2 = 1 := by
      simp only [mul_pow, ← Finset.mul_sum, ← hNs]; field_simp
    rw [e]
    refine ⟨RB_iff.2 ⟨_, rfl, hs.le⟩, ?_, ?_⟩
    · simp only [qf]; exact_mod_cast hs
    · simp only [Complex.ofReal_re] at h1 ⊢
      have h3 : N⁻¹ ≤ 2 := by rw [inv_le_comm₀ hN0 (by norm_num)]; linarith
      have h4 : 0 < N⁻¹ := inv_pos.2 hN0
      nlinarith
  refine ⟨fun x => ((χ x : ℝ) : ℂ) • β (p x), ?_, ?_⟩
  · have hU : K = (K ∩ {x | nr x ≤ 1/2}) ∪ (K ∩ {x | 1/2 ≤ nr x}) := by
      rw [← inter_union_distrib_left]
      ext x; simp [le_total]
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hKc.inter (isClosed_le continuous_nr continuous_const))
      (hKc.inter (isClosed_le continuous_const continuous_nr))
    · refine (continuousOn_const (c := (0:B))).congr fun x hx => ?_
      have : nr x ≤ 1/2 := hx.2
      have : χ x = 0 := max_eq_left (by linarith)
      simp [this]
    · refine (Complex.continuous_ofReal.comp hχc).continuousOn.smul (hβ.comp ?_ hpS)
      refine ContinuousOn.smul (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ continuous_nr.continuousOn ?_)) continuousOn_id
      intro x hx
      have : 1/2 ≤ nr x := hx.2
      linarith
  · intro x hx
    by_cases h2 : nr x ≤ 1/2
    · have h3 : χ x = 0 := max_eq_left (by linarith)
      refine ⟨by simp [h3], by simpa [h3] using hM0, fun hq => ?_⟩
      rw [nr_one hx.1 hq] at h2; norm_num at h2
    · have h2 := (not_le.1 h2).le
      have h4 := hpS x ⟨hx, h2⟩
      refine ⟨L.smul_mem _ (hL _ h4), ?_, fun hq => ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        have : χ x ≤ 1 := max_le zero_le_one (by linarith [nr_le hx.1])
        have := hM _ h4
        nlinarith [norm_nonneg (β (p x)), le_max_left 0 (2 * nr x - 1)]
      · have h5 := nr_one hx.1 hq
        have e1 : χ x = 1 := by rw [hχ]; simp only [h5]; norm_num
        have e2 : p x = x := by rw [hp]; simp [h5]
        change ((χ x : ℝ) : ℂ) • β (p x) = _
        rw [e1, e2]; simp
end Radial

section RRc
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {E u v g : A}

theorem rr_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X} {u v : X → A} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (h : ∀ x ∈ s, ‖Bb T (u x) (v x) - 1‖ ≤ 1/8) : ContinuousOn (fun x => rr T (u x) (v x)) s := by
  have htu := T.t.continuous.comp_continuousOn hu
  have htv := T.t.continuous.comp_continuousOn hv
  have h1 : ContinuousOn (fun z => Bb T (u z) (v z)) s :=
    (hv.mul htu).add ((continuousOn_const.sub (hv.mul htv)).mul (continuousOn_const.sub (hu.mul htu)))
  have h2 := T.t.continuous.comp_continuousOn h1
  exact h1.mul (differentiable_exp.continuous.comp_continuousOn
    ((continuousOn_lg (h2.mul h1) (r := 3/8) (by norm_num) fun x hx => (S_bound le_rfl (h x hx)).trans (by norm_num)).const_smul (1/2:ℂ)).neg)

omit [CompleteSpace A] in
theorem Un.gmul (hg : g ∈ Grp T J) (hu : Un T E u) : Un T E (g * u) :=
  ⟨by rw [T.mul', mul_assoc, ← mul_assoc (T.t g), hg.1, one_mul, hu.1], by rw [mul_assoc, hu.2]⟩

omit [CompleteSpace A] in
theorem conj_idl (hI : Idl T J) {J1 : NonUnitalSubalgebra ℂ A} {h : A} (hg : g ∈ Grp T J1) (hh : h ∈ Grp T J) : g * h * T.t g ∈ Grp T J :=
  conj_mem_Grp hg (fun b hb => hI.r _ _ (hI.l _ _ hb)) hh

omit [CompleteSpace A] in
theorem Grp_top (hg : g ∈ Grp T J) : g ∈ Grp T ⊤ := ⟨hg.1, hg.2.1, trivial⟩
end RRc
end Oka

end PN

section PO

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


section FSide
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {k : ℕ}
  {e : Fin (k+2) → A}

/-- constant in the estimate of rotations -/
noncomputable def c1 (k : ℕ) : ℝ := 3 * ((k:ℝ)+4) + 2 * ((k:ℝ)+4)^3
/-- constant in the estimate of the side extension -/
noncomputable def Cs (k : ℕ) : ℝ := 2000 * c1 k ^2 * ((k:ℝ)+4)

theorem c1_ge (k : ℕ) : 1 ≤ c1 k := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have : 0 ≤ ((k:ℝ)+4)^3 := by positivity
  unfold c1; linarith

theorem Sp_sub_Up {r : ℝ} (hr : 1 ≤ r) : Sp (k+1) ⊆ Up (k+1) (BB k r + 1) := by
  rintro x ⟨hx, -, h1⟩
  exact ⟨by linarith, fun j => by linarith [RB_norm hx j, BB_ge (k := k) hr]⟩

/-- extension over the right half -/
theorem fside (hI : Idl T J) (hF : Fra T e) {r : ℝ} (hr : 1 ≤ r) {Y : (Fin (k+2) → ℂ) → A}
    (hYd : DifferentiableOn ℂ Y (Pl (k+2) (9*(BB k r+1)+1)))
    (hYU : ∀ z ∈ Pl (k+2) (9*(BB k r+1)+1), qf z = 1 → Un T (e 0) (Y z))
    (hYJ : ∀ z ∈ Pl (k+2) (9*(BB k r+1)+1), qf z = 1 → Y z - Ze e z ∈ J)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : Cs k * δ ≤ 1) (hs : ∀ x ∈ RB (k+2), qf x = 1 → ‖Y x - Ze e x‖ ≤ δ) :
    ∃ X : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ X (bx (Op r (1/4)) (rho k r) 1) ∧
      (∀ z ∈ bx (Op r (1/4)) (rho k r) 1, X z ∈ Grp T J) ∧
      (∀ z ∈ bx (Op r (1/4)) (rho k r) 1, qf z = 1 → X z * Ze e z = Y z) ∧
      ∀ x ∈ RB (k+2), -(1/4) ≤ (x 0).re → ‖X x - 1‖ ≤ Cs k * δ := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hBB := BB_ge (k := k) hr
  have hB : 1 ≤ BB k r + 1 := by linarith
  set R' := 9*(BB k r+1)+1 with hR'
  have hR1 : 1 < R' := by rw [hR']; linarith
  set M : ℝ := (k:ℝ) + 4 with hM
  have hM4 : 4 ≤ M := by linarith
  set c := c1 k with hc
  have hc1 : 1 ≤ c := c1_ge k
  have hcM : c = 3 * M + 2 * M^3 := rfl
  have hCs : 2000 * c^2 * M * δ ≤ 1 := hδ
  -- small quantities
  have a0 : c * 1 ≤ c^2 * M := by nlinarith
  have a1 : c * δ ≤ c^2 * M * δ := by
    have := mul_le_mul_of_nonneg_right a0 hδ0.le
    linarith
  have a2 : δ ≤ c^2 * M * δ := by
    have := mul_le_mul_of_nonneg_right hc1 hδ0.le
    linarith
  have a3 : c^2 * M * δ ≤ 1/2000 := by
    have e1 : 2000 * c^2 * M * δ = 2000 * (c^2 * M * δ) := by ring
    linarith
  have q1 : c * δ ≤ 1/8 := by linarith
  set δ₂ := 14 * c * M * δ with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  have q5 : c * δ₂ = 14 * (c^2 * M * δ) := by rw [hδ₂]; ring
  have q2 : c * δ₂ ≤ 1/100 := by linarith
  have q3 : δ₂ ≤ 1 := by nlinarith
  have q4 : δ ≤ δ₂ := by rw [hδ₂]; nlinarith [mul_le_mul hc1 hM4 (by norm_num) (by linarith)]
  have hNP : nP (k+1) ∈ Pl (k+2) R' := RB_sub_Pl hR1 nP_RB
  have hZs : ∀ x ∈ RB (k+2), ‖Ze e x‖ ≤ (k:ℝ) + 2 := fun x hx =>
    (Ze_norm hF x (B := 1) (fun i => RB_norm hx i)).trans (by push_cast; linarith)
  have hYs : ∀ x ∈ RB (k+2), qf x = 1 → ‖Y x‖ ≤ (k:ℝ) + 3 := fun x hx hq => by
    have h1 := hs x hx hq
    have h2 := norm_add_le (Y x - Ze e x) (Ze e x)
    rw [sub_add_cancel] at h2
    linarith [hZs x hx]
  -- the rotation at the pole
  have hUe := hF.un0
  have hUN := hYU _ hNP qf_nP
  have hJN : Y (nP (k+1)) - e 0 ∈ J := by have := hYJ _ hNP qf_nP; rwa [Ze_nP] at this
  have hsN : ‖Y (nP (k+1)) - e 0‖ ≤ δ := by have := hs _ nP_RB qf_nP; rwa [Ze_nP] at this
  have hBN : ‖Bb T (e 0) (Y (nP (k+1))) - 1‖ ≤ c * δ := by
    refine (Bb_small hUe (M := M) ((hF.b 0).trans (by linarith)) ((hYs _ nP_RB qf_nP).trans (by linarith))).trans ?_
    exact mul_le_mul_of_nonneg_left hsN (by linarith)
  set W := rr T (e 0) (Y (nP (k+1))) with hW
  have hWG : W ∈ Grp T J := rr_mem hI hUe (hBN.trans q1) hJN
  have hWe : W * e 0 = Y (nP (k+1)) := rr_mul hUe hUN ((S_bound le_rfl (hBN.trans q1)).trans_lt (by norm_num))
  have hWs : ‖W - 1‖ ≤ 13 * (c * δ) := po_small q1 hBN
  have hWG' := inv_mem_Grp hI.s hWG
  -- the families
  obtain ⟨hg1, hg2⟩ := ct_family (k := k+1) hB hYd
  obtain ⟨u, hud, hu⟩ := exists_family (X := unitInterval) (isOpen_Up (k := k+1) (BB k r + 1))
    (G := fun z s => T.t W * Y (ct s z)) (continuousOn_const.mul hg1) (fun s => (hg2 s).const_mul _)
  obtain ⟨hh1, hh2⟩ := ct_family (k := k+1) hB (f := Ze e) differentiable_Ze.differentiableOn
  obtain ⟨w, hwd, hw⟩ := exists_family (X := unitInterval) (isOpen_Up (k := k+1) (BB k r + 1))
    (G := fun z s => Ze e (ct s z)) hh1 hh2
  have hqc : ∀ z ∈ Up (k+1) (BB k r + 1), qf z = 1 → ∀ s : unitInterval, qf (ct s z) = 1 := fun z hz hq s =>
    qf_ct (cD_ne s.2.1 s.2.2 hz.1) hq
  have huU : ∀ z ∈ Up (k+1) (BB k r + 1), qf z = 1 → ∀ s, Un T (e 0) (u z s) := fun z hz hq s => by
    rw [hu z hz]; exact (hYU _ (ct_mem_Pl hB hz s) (hqc z hz hq s)).gmul hWG'
  have hwU : ∀ z ∈ Up (k+1) (BB k r + 1), qf z = 1 → ∀ s, Un T (e 0) (w z s) := fun z hz hq s => by
    rw [hw z hz]; exact Ze_un hF (hqc z hz hq s)
  have hu0 : ∀ z ∈ Up (k+1) (BB k r + 1), u z 0 = e 0 := fun z hz => by
    rw [hu z hz]
    change T.t W * Y (ct 0 z) = _
    rw [ct_zero' hz.1, ← hWe, ← mul_assoc, hWG.1, one_mul]
  have hw0 : ∀ z ∈ Up (k+1) (BB k r + 1), w z 0 = e 0 := fun z hz => by
    rw [hw z hz]
    change Ze e (ct 0 z) = _
    rw [ct_zero' hz.1, Ze_nP]
  have huw : ∀ z ∈ Up (k+1) (BB k r + 1), qf z = 1 → ∀ s, u z s - w z s ∈ J := fun z hz hq s => by
    rw [hu z hz, hw z hz]
    have e1 : T.t W * Y (ct s z) - Ze e (ct s z) = (T.t W - 1) * Y (ct s z) + (Y (ct s z) - Ze e (ct s z)) := by noncomm_ring
    rw [e1]
    exact J.add_mem (hI.r _ _ hWG'.2.2) (hYJ _ (ct_mem_Pl hB hz s) (hqc z hz hq s))
  have hCpU := Cp_sub_Up (k := k) hr
  obtain ⟨Uo, hUo, hCUo, φ, hφd, hφ⟩ := path_quot hI (isOpen_Up (k := k+1) (BB k r + 1)) (isCompact_Cp (k := k) r) hCpU hud hwd
    (fun p hp => huU p (hCpU hp) hp.2) (fun p hp => hwU p (hCpU hp) hp.2) (fun p hp => hu0 p (hCpU hp))
    (fun p hp => hw0 p (hCpU hp)) (fun p hp => huw p (hCpU hp) hp.2)
  -- the values on the sphere
  have hSU := Sp_sub_Up (k := k) hr
  have hS1 : ∀ x ∈ Sp (k+1), ‖w x‖ ≤ (k:ℝ) + 2 := fun x hx => (ContinuousMap.norm_le _ (by positivity)).2 fun s => by
    rw [hw x (hSU hx)]; exact hZs _ (ct_RB s.2.1 s.2.2 hx.1 (hSU hx).1)
  have hS2 : ∀ x ∈ Sp (k+1), ‖u x - w x‖ ≤ δ₂ := fun x hx => (ContinuousMap.norm_le _ hδ₂0.le).2 fun s => by
    change ‖u x s - w x s‖ ≤ _
    rw [hu x (hSU hx), hw x (hSU hx)]
    have hm := ct_RB s.2.1 s.2.2 hx.1 (hSU hx).1
    have hq := hqc x (hSU hx) hx.2.1 s
    have e1 : T.t W * Y (ct s x) - Ze e (ct s x) = (T.t W - 1) * Y (ct s x) + (Y (ct s x) - Ze e (ct s x)) := by noncomm_ring
    rw [e1]
    have h1 := norm_mul_le (T.t W - 1) (Y (ct s x))
    rw [small_t] at h1
    have h2 := mul_le_mul hWs ((hYs _ hm hq).trans (show (k:ℝ)+3 ≤ M by linarith)) (norm_nonneg _) (by positivity)
    have h3 := hs _ hm hq
    have h4 := norm_add_le ((T.t W - 1) * Y (ct s x)) (Y (ct s x) - Ze e (ct s x))
    have h5 : δ ≤ c * M * δ := by nlinarith [mul_le_mul hc1 hM4 (by norm_num) (by linarith)]
    rw [hδ₂]; nlinarith
  have hS3 : ∀ x ∈ Sp (k+1), ‖u x‖ ≤ (k:ℝ) + 3 := fun x hx => by
    have h2 := norm_add_le (u x - w x) (w x)
    rw [sub_add_cancel] at h2
    linarith [hS1 x hx, hS2 x hx]
  have hSu : ∀ x ∈ Sp (k+1), Un (T.cm unitInterval) (cst (e 0)) (u x) := fun x hx => un_cm.2 (huU x (hSU hx) hx.2.1)
  have hSw : ∀ x ∈ Sp (k+1), Un (T.cm unitInterval) (cst (e 0)) (w x) := fun x hx => un_cm.2 (hwU x (hSU hx) hx.2.1)
  have hSB : ∀ x ∈ Sp (k+1), ‖Bb (T.cm unitInterval) (w x) (u x) - 1‖ ≤ c * δ₂ := fun x hx => by
    refine (Bb_small (hSw x hx) (M := M) ((hS1 x hx).trans (by linarith)) ((hS3 x hx).trans (by linarith))).trans ?_
    exact mul_le_mul_of_nonneg_left (hS2 x hx) (by linarith)
  have hSr : ∀ x ∈ Sp (k+1), ‖rr (T.cm unitInterval) (w x) (u x) - 1‖ ≤ 13 * (c * δ₂) := fun x hx => po_small (by linarith) (hSB x hx)
  have hIc := idl_JX hI unitInterval {0}
  have hSG : ∀ x ∈ Sp (k+1), rr (T.cm unitInterval) (w x) (u x) ∈ Gc T J := fun x hx =>
    rr_mem hIc (hSw x hx) ((hSB x hx).trans (by linarith)) ⟨fun y hy => by
      obtain rfl : y = 0 := hy
      change u x 0 - w x 0 = 0
      rw [hu0 x (hSU hx), hw0 x (hSU hx), sub_self], fun s => huw x (hSU hx) hx.2.1 s⟩
  obtain ⟨β, hβc, hβ⟩ := radial_ext (k := k+1) (Lie (T.cm unitInterval) (Jc J)) (β := fun x => lg (rr (T.cm unitInterval) (w x) (u x))) (M := 26 * (c * δ₂))
    (continuousOn_lg (rr_continuousOn (hwd.continuousOn.mono hSU) (hud.continuousOn.mono hSU) (fun x hx => (hSB x hx).trans (by linarith)))
      (r := 1/4) (by norm_num) (fun x hx => by rw [norm_sub_rev]; exact (hSr x hx).trans (by linarith)))
    (fun x hx => lg_mem_Lie hIc.c (hSG x hx) (by rw [norm_sub_rev]; exact (hSr x hx).trans (by linarith)))
    (fun x hx => by
      have h1 := hSr x hx
      rw [norm_sub_rev] at h1
      exact (norm_lg_le (by linarith)).trans (by linarith)) (by positivity)
  obtain ⟨U, hUd, hUG, hUZ, -⟩ := U_exists hF hr
  have hbU : ∀ z ∈ bx (Op r (1/4)) (rho k r) 1, qf z = 1 → z ∈ Cp k r := fun z hz hq => by
    have := bx_update_Cp hr hz (t := z 1) (sq_of_qf hq)
    rwa [Function.update_eq_self] at this
  have hUw : ∀ z ∈ bx (Op r (1/4)) (rho k r) 1, qf z = 1 → U z * cst (e 0) = w z := fun z hz hq => by
    ext s
    rw [hw z (hCpU (hbU z hz hq))]
    exact hUZ z hz hq s
  have hKb := RB_half_sub (k := k) hr
  obtain ⟨X, hXd, hXG, hXZ, hX⟩ := one_side (Ω := bx (Op r (1/4)) (rho k r) 1) (J1 := (⊤ : NonUnitalSubalgebra ℂ A)) (u := U) (Z0 := e 0)
    (W0 := fun x => NormedSpace.exp (β x)) (φ := φ) hI.c hI.s
    (isOpen_bx (isOpen_Op r (1/4)) _ _) hUo (isCompact_Cp r) hCUo hφd
    (fun z hz => (hφ z hz).1) (fun z hz t ht => bx_update_Cp hr hz ht)
    hUd hUG (fun z hz s b hb => hI.r _ _ (hI.l _ _ hb)) (fun z hz s b hb => hI.r _ _ (hI.l _ _ hb)) (fun _ _ => trivial)
    (by rw [hF.t0, hF.r, hF.r]) (fun b hb => hI.r _ _ (hI.l _ _ hb))
    isCompact_RB_half hKb (fun x hx => hx.1.1)
    (differentiable_exp.continuous.comp_continuousOn hβc)
    (fun x hx => exp_mem_Grp hIc.c (hβ x hx).1)
    (fun x hx hq => by
      have hxS : x ∈ Sp (k+1) := ⟨hx.1, hq, by have : -(1/4) ≤ (x 0).re := hx.2; linarith⟩
      rw [hUw x (hKb hx) hq, (hφ x (hbU x (hKb hx) hq)).2, (hβ x hx).2.2 hq, exp_lg (by
        rw [norm_sub_rev]; exact (hSr x hxS).trans_lt (by linarith)),
        rr_mul (hSw x hxS) (hSu x hxS) ((S_bound (a := 1/8) le_rfl ((hSB x hxS).trans (by linarith))).trans_lt (by norm_num))]) hδ0
  refine ⟨fun z => W * X z 1, ?_, ?_, ?_, ?_⟩
  · exact ((ContinuousMap.evalCLM ℂ (1:unitInterval)).differentiable.comp_differentiableOn hXd).const_mul _
  · exact fun z hz => mul_mem_Grp hWG ((mem_Grp_cm.1 (hXG z hz)).2 1)
  · intro z hz hq
    have h1 := hXZ z hz hq
    have hzC := hbU z hz hq
    rw [hUw z hz hq, (hφ z hzC).2] at h1
    have h2 : X z 1 * w z 1 = u z 1 := congrArg (fun f : C(unitInterval, A) => f 1) h1
    rw [hw z (hCpU hzC), hu z (hCpU hzC)] at h2
    change X z 1 * Ze e (ct 1 z) = T.t W * Y (ct 1 z) at h2
    rw [ct_one] at h2
    change W * X z 1 * _ = _
    rw [mul_assoc, h2, ← mul_assoc, hWG.2.1, one_mul]
  · intro x hx hx0
    have h1 := hX x ⟨hx, hx0⟩
    have h0 := (hβ x ⟨hx, hx0⟩).2.1
    have h2 := norm_exp_sub_one_le (h0.trans (by linarith))
    have h3 : ‖X x - 1‖ ≤ δ + 2 * (26 * (c * δ₂)) := by
      have := norm_add_le (X x - NormedSpace.exp (β x)) (NormedSpace.exp (β x) - 1)
      rw [sub_add_sub_cancel] at this
      linarith
    have h4 : ‖X x 1 - 1‖ ≤ δ + 2 * (26 * (c * δ₂)) := (ContinuousMap.norm_coe_le_norm (X x - 1) 1).trans h3
    refine (small_mul (by linarith) hWs h4).trans ?_
    have e1 : Cs k * δ = 2000 * (c^2 * M * δ) := by rw [Cs, ← hc, ← hM]; ring
    rw [e1, q5]
    linarith
end FSide
end Oka

end PO

section PP

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


universe u

section FSide'
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {k : ℕ}
  {e : Fin (k+2) → A}

/-- the reflection of the frame -/
noncomputable def rf (e : Fin (k+2) → A) : A := 1 - (2:ℂ) • e 0

omit [CompleteSpace A] in
theorem rf_t (hF : Fra T e) : T.t (rf e) = rf e := by rw [rf, map_sub, T.one', map_smul, hF.t0]
omit [CompleteSpace A] in
theorem rf_sq (hF : Fra T e) : rf e * rf e = 1 := by
  rw [rf, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hF.r]; simp only [one_mul, mul_one]; module
omit [CompleteSpace A] in
theorem rf_grp (hF : Fra T e) : rf e ∈ Grp T ⊤ := ⟨by rw [rf_t hF, rf_sq hF], by rw [rf_t hF, rf_sq hF], trivial⟩
omit [CompleteSpace A] in
theorem rf_Ze (hF : Fra T e) (z : Fin (k+2) → ℂ) : rf e * Ze e z = Ze e (sg z) := by
  have h1 : ∀ i, rf e * e i = (if i = 0 then (-1:ℂ) else 1) • e i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [rf, sub_mul, smul_mul_assoc, hF.r, if_pos rfl, one_mul]; module
    · rw [rf, sub_mul, smul_mul_assoc, hF.e0, if_neg (Fin.succ_ne_zero j)]; simp
  simp only [Ze, Finset.mul_sum, mul_smul_comm, h1, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst hi; rw [sg_zero, if_pos rfl]; simp
  · rw [sg_ne _ hi, if_neg hi, mul_one]
omit [CompleteSpace A] in
theorem rf_norm (hF : Fra T e) (a : A) : ‖rf e * a‖ ≤ 3 * ‖a‖ := by
  rw [rf, sub_mul, one_mul, smul_mul_assoc]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(2:ℂ) • (e 0 * a)‖ ≤ 2 * ‖a‖ := by
    rw [norm_smul]
    have := (norm_mul_le (e 0) a).trans (mul_le_of_le_one_left (norm_nonneg a) (hF.b 0))
    simp; linarith
  linarith
omit [CompleteSpace A] in
theorem rf_norm' (hF : Fra T e) (a : A) : ‖a * rf e‖ ≤ 3 * ‖a‖ := by
  rw [← T.norm', T.mul', rf_t hF, ← T.norm' a]; exact rf_norm hF _

/-- extension over the left half -/
theorem fside' (hI : Idl T J) (hF : Fra T e) {r : ℝ} (hr : 1 ≤ r) {Y : (Fin (k+2) → ℂ) → A}
    (hYd : DifferentiableOn ℂ Y (Pl (k+2) (9*(BB k r+1)+1)))
    (hYU : ∀ z ∈ Pl (k+2) (9*(BB k r+1)+1), qf z = 1 → Un T (e 0) (Y z))
    (hYJ : ∀ z ∈ Pl (k+2) (9*(BB k r+1)+1), qf z = 1 → Y z - Ze e z ∈ J)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : 3 * Cs k * δ ≤ 1) (hs : ∀ x ∈ RB (k+2), qf x = 1 → ‖Y x - Ze e x‖ ≤ δ) :
    ∃ X : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ X (bx (Om r (1/4)) (rho k r) 1) ∧
      (∀ z ∈ bx (Om r (1/4)) (rho k r) 1, X z ∈ Grp T J) ∧
      (∀ z ∈ bx (Om r (1/4)) (rho k r) 1, qf z = 1 → X z * Ze e z = Y z) ∧
      ∀ x ∈ RB (k+2), (x 0).re ≤ 1/4 → ‖X x - 1‖ ≤ 27 * Cs k * δ := by
  have hG := rf_grp hF
  have e0 : ∀ z, rf e * Y (sg z) - Ze e z = rf e * (Y (sg z) - Ze e (sg z)) := fun z => by
    rw [mul_sub, rf_Ze hF, sg_sg]
  obtain ⟨X, h1, h2, h3, h4⟩ := fside (Y := fun z => rf e * Y (sg z)) (δ := 3 * δ) hI hF hr
    ((hYd.comp differentiable_sg.differentiableOn fun z hz => sg_Pl hz).const_mul _)
    (fun z hz hq => (hYU _ (sg_Pl hz) (by rw [qf_sg]; exact hq)).gmul hG)
    (fun z hz hq => by rw [e0]; exact hI.l _ _ (hYJ _ (sg_Pl hz) (by rw [qf_sg]; exact hq))) (by positivity) (by linarith)
    (fun x hx hq => by
      rw [e0]
      exact (rf_norm hF _).trans (mul_le_mul_of_nonneg_left (hs _ (sg_RB hx) (by rw [qf_sg]; exact hq)) (by norm_num)))
  refine ⟨fun z => rf e * X (sg z) * rf e, ?_, ?_, ?_, ?_⟩
  · exact ((h1.comp differentiable_sg.differentiableOn fun z hz => sg_bx hz).const_mul _).mul_const _
  · intro z hz
    have := conj_idl hI hG (h2 _ (sg_bx hz))
    rwa [rf_t hF] at this
  · intro z hz hq
    have h5 := h3 _ (sg_bx hz) (by rw [qf_sg]; exact hq)
    change rf e * X (sg z) * rf e * Ze e z = Y z
    rw [mul_assoc, rf_Ze hF, mul_assoc, h5, sg_sg, ← mul_assoc, rf_sq hF, one_mul]
  · intro x hx hx0
    have h5 := h4 _ (sg_RB hx) (by rw [sg_zero, Complex.neg_re]; linarith)
    have e1 : rf e * X (sg x) * rf e - 1 = rf e * (X (sg x) - 1) * rf e := by
      rw [mul_sub, sub_mul, mul_one, rf_sq hF]
    rw [e1]
    have a1 := rf_norm' hF (rf e * (X (sg x) - 1))
    have a2 := rf_norm hF (X (sg x) - 1)
    linarith
end FSide'

section Je
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {E : A}

/-- elements of `J` killed by `E` -/
def Je (J : NonUnitalSubalgebra ℂ A) (E : A) : NonUnitalSubalgebra ℂ A where
  carrier := {b | b ∈ J ∧ b * E = 0 ∧ E * b = 0}
  add_mem' := fun {a b} ha hb => ⟨J.add_mem ha.1 hb.1, by rw [add_mul, ha.2.1, hb.2.1, add_zero], by rw [mul_add, ha.2.2, hb.2.2, add_zero]⟩
  zero_mem' := ⟨J.zero_mem, zero_mul _, mul_zero _⟩
  mul_mem' := fun {a b} ha hb => ⟨J.mul_mem ha.1 hb.1, by rw [mul_assoc, hb.2.1, mul_zero], by rw [← mul_assoc, ha.2.2, zero_mul]⟩
  smul_mem' := fun c b hb => ⟨J.smul_mem c hb.1, by rw [smul_mul_assoc, hb.2.1, smul_zero], by rw [mul_smul_comm, hb.2.2, smul_zero]⟩

theorem isClosed_Je (hJ : IsClosed (J : Set A)) : IsClosed (Je J E : Set A) :=
  hJ.inter ((isClosed_eq (continuous_id.mul continuous_const) continuous_const).inter
    (isClosed_eq (continuous_const.mul continuous_id) continuous_const))

theorem stable_Je (hT : ∀ b ∈ J, T.t b ∈ J) (hE : T.t E = E) : ∀ b ∈ Je J E, T.t b ∈ Je J E := fun b hb =>
  ⟨hT _ hb.1, by have := congrArg T.t hb.2.2; rwa [T.mul', hE, map_zero] at this,
    by have := congrArg T.t hb.2.1; rwa [T.mul', hE, map_zero] at this⟩
end Je

/-- parametric extension of automorphisms close to the identity -/
theorem F_ext {k : ℕ} (hE : EP.{u} (k+1)) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, ∃ R' : ℝ, R ≤ R' ∧ 1 < R' ∧
    ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : AInv A) (J : NonUnitalSubalgebra ℂ A)
      (e : Fin (k+2) → A), Idl T J → Fra T e → ∀ Y : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ Y (Pl (k+2) R') →
      (∀ z ∈ Pl (k+2) R', qf z = 1 → Un T (e 0) (Y z)) → (∀ z ∈ Pl (k+2) R', qf z = 1 → Y z - Ze e z ∈ J) →
      (∀ x ∈ RB (k+2), qf x = 1 → ‖Y x - Ze e x‖ ≤ δ) →
      ∃ X : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ X (Pl (k+2) R) ∧ (∀ z ∈ Pl (k+2) R, X z ∈ Grp T J) ∧
        (∀ z ∈ Pl (k+2) R, qf z = 1 → X z * Ze e z = Y z) ∧ ∀ x ∈ RB (k+2), ‖X x - 1‖ ≤ ε := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set ε₁ := min (ε/11) (1/4) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁1 : ε₁ ≤ 1/4 := min_le_right _ _
  have hε₁2 : 11 * ε₁ ≤ ε := by have := min_le_left (ε/11) (1/4 : ℝ); linarith
  set Cu : ℝ := 2 * (4 * (k+2) + (4 * (k+2))^2) + 1 with hCu
  have hCu0 : 0 ≤ Cu := by positivity
  set D : ℝ := (1 + Cu)^2 with hD
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  obtain ⟨δ₁, hδ₁, hstrip⟩ := strip_path hE (show 0 < ε₁ / D by positivity)
  obtain ⟨δ₂, hδ₂, hEk⟩ := hE δ₁ hδ₁
  have hCs0 : 0 < Cs k := by have := c1_ge k; unfold Cs; positivity
  set η := min (min (1/60) (ε₁/30)) (min (δ₁/(100*D)) (δ₂/(400*D))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1/60 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ε₁/30 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : 100 * D * η ≤ δ₁ := by
    have : η ≤ δ₁/(100*D) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hη4 : 400 * D * η ≤ δ₂ := by
    have : η ≤ δ₂/(400*D) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨η / Cs k, by positivity, fun R => ?_⟩
  have hηC : Cs k * (η / Cs k) = η := by field_simp
  set r := max R 1 with hr
  have hr1 : 1 ≤ r := le_max_right _ _
  obtain ⟨B', hB', hB1, hst⟩ := hstrip (BB k r + 1)
  obtain ⟨R₂, hR₂, hR₂1, hEk2⟩ := hEk B'
  set r₁ := max r R₂ with hr₁
  have hrr : r ≤ r₁ := le_max_left _ _
  have hRr : R₂ ≤ r₁ := le_max_right _ _
  have hBr : B' ≤ r₁ := hR₂.trans hRr
  have hr11 : 1 ≤ r₁ := hr1.trans hrr
  have hBB := BB_ge (k := k) hr11
  refine ⟨9*(BB k r₁+1)+1, by linarith [le_max_left R 1], by linarith, ?_⟩
  intro A _ _ _ T J e hI hF Y hYd hYU hYJ hs
  have hJ := hI.c
  have hT := hI.s
  obtain ⟨Xp, hpd, hpG, hpf, hps⟩ := fside hI hF hr11 hYd hYU hYJ (show 0 < η / Cs k by positivity) (by rw [hηC]; linarith) hs
  obtain ⟨Xm, hmd, hmG, hmf, hms⟩ := fside' hI hF hr11 hYd hYU hYJ (show 0 < η / Cs k by positivity)
    (by rw [mul_assoc, hηC]; linarith) hs
  rw [hηC] at hps
  rw [mul_assoc, hηC] at hms
  obtain ⟨Up', hUd', hUG', hUZ', hUs'⟩ := U_exists hF hr11
  set U : (Fin (k+2) → ℂ) → A := fun z => Up' z 1 with hUdef
  have hUd : DifferentiableOn ℂ U (bx (Op r₁ (1/4)) (rho k r₁) 1) :=
    (ContinuousMap.evalCLM (M := A) ℂ (1:unitInterval)).differentiable.comp_differentiableOn hUd'
  have hUG : ∀ z ∈ bx (Op r₁ (1/4)) (rho k r₁) 1, U z ∈ Grp T ⊤ := fun z hz => (mem_Grp_cm.1 (hUG' z hz)).2 1
  have hUZ : ∀ z ∈ bx (Op r₁ (1/4)) (rho k r₁) 1, qf z = 1 → U z * e 0 = Ze e z := fun z hz hq => by
    have := hUZ' z hz hq 1
    change U z * e 0 = Ze e (ct 1 z) at this
    rwa [ct_one] at this
  have hUs : ∀ x ∈ RB (k+2), -(1/4) ≤ (x 0).re → ‖U x - 1‖ ≤ Cu := fun x hx hx0 =>
    (ContinuousMap.norm_coe_le_norm (Up' x - 1) 1).trans (hUs' x hx hx0)
  have hconj : ∀ (a b : A), ‖a - 1‖ ≤ Cu → ‖a * b * T.t a‖ ≤ D * ‖b‖ := by
    intro a b ha
    have ha' : ‖T.t a - 1‖ ≤ Cu := by rw [small_t]; exact ha
    have h1 : ‖a * b‖ ≤ (1 + Cu) * ‖b‖ := by
      have e1 : a * b = b + (a - 1) * b := by noncomm_ring
      rw [e1]
      have := (norm_mul_le (a-1) b).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      linarith [norm_add_le b ((a-1)*b)]
    have e2 : a * b * T.t a = a * b + a * b * (T.t a - 1) := by noncomm_ring
    rw [e2]
    have h2 := (norm_mul_le (a * b) (T.t a - 1)).trans (mul_le_mul_of_nonneg_left ha' (norm_nonneg _))
    have h3 := norm_add_le (a*b) (a * b * (T.t a - 1))
    have h4 : (1 + Cu) * ‖a * b‖ ≤ (1 + Cu) * ((1 + Cu) * ‖b‖) := mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [hD]; nlinarith
  have hSp : StB (k+1) R₂ ⊆ _ := StB_sub_Op (k := k) hr11 hRr
  have hSm : StB (k+1) R₂ ⊆ _ := StB_sub_Om (k := k) hr11 hRr
  -- the transition function
  set c0 : (Fin (k+2) → ℂ) → A := fun z => T.t (Xp z) * Xm z with hc0
  have hc0G : ∀ z ∈ StB (k+1) R₂, c0 z ∈ Grp T J := fun z hz => mul_mem_Grp (inv_mem_Grp hT (hpG z (hSp hz))) (hmG z (hSm hz))
  have hc0Z : ∀ z ∈ StB (k+1) R₂, qf z = 1 → c0 z * Ze e z = Ze e z := fun z hz hq => by
    rw [hc0]; simp only
    rw [mul_assoc, hmf z (hSm hz) hq, ← hpf z (hSp hz) hq, ← mul_assoc, (hpG z (hSp hz)).1, one_mul]
  have hc0s : ∀ x ∈ RB (k+2), |(x 0).re| ≤ 1/4 → ‖c0 x - 1‖ ≤ 60 * η := fun x hx h0 => by
    have a1 := abs_le.1 h0
    have h1 : ‖T.t (Xp x) - 1‖ ≤ η := by rw [small_t]; exact hps x hx (by linarith)
    have h2 := small_mul (by linarith) h1 (hms x hx (by linarith))
    exact h2.trans (by linarith)
  set c' : (Fin (k+2) → ℂ) → A := fun z => T.t (U z) * c0 z * T.t (T.t (U z)) with hc'
  have hUG2 : ∀ z ∈ bx (Op r₁ (1/4)) (rho k r₁) 1, T.t (U z) ∈ Grp T ⊤ := fun z hz => inv_mem_Grp (idl_top T).s (hUG z hz)
  have hTd : ∀ {f : (Fin (k+2) → ℂ) → A} {s : Set (Fin (k+2) → ℂ)}, DifferentiableOn ℂ f s → DifferentiableOn ℂ (fun z => T.t (f z)) s :=
    fun h => T.t.differentiable.comp_differentiableOn h
  have hc'd : DifferentiableOn ℂ c' (StB (k+1) R₂) :=
    ((hTd (hUd.mono hSp)).mul ((hTd (hpd.mono hSp)).mul (hmd.mono hSm))).mul (hTd (hTd (hUd.mono hSp)))
  have hc'G : ∀ z ∈ StB (k+1) R₂, c' z ∈ Grp T J := fun z hz => conj_idl hI (hUG2 z (hSp hz)) (hc0G z hz)
  have hc'e : ∀ z ∈ StB (k+1) R₂, qf z = 1 → c' z * e 0 = e 0 := fun z hz hq => by
    rw [hc']; simp only
    rw [T.inv', mul_assoc, hUZ z (hSp hz) hq, mul_assoc, hc0Z z hz hq, ← hUZ z (hSp hz) hq, ← mul_assoc, (hUG z (hSp hz)).1, one_mul]
  have hc's : ∀ x ∈ RB (k+2), |(x 0).re| ≤ 1/4 → ‖c' x - 1‖ ≤ 60 * D * η := fun x hx h0 => by
    have a1 := abs_le.1 h0
    have hxb := RB_half_sub (k := k) hr11 ⟨hx, a1.1⟩
    have e1 : c' x - 1 = T.t (U x) * (c0 x - 1) * T.t (T.t (U x)) := by
      rw [mul_sub, sub_mul, mul_one, (hUG2 x hxb).2.1]
    rw [e1]
    have := hconj (T.t (U x)) (c0 x - 1) (by rw [small_t]; exact hUs x hx a1.1)
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left (hc0s x hx h0) (show 0 ≤ D by linarith)
    linarith
  -- the equator
  have hcons : ∀ w ∈ Pl (k+1) R₂, (Fin.cons 0 w : Fin (k+2) → ℂ) ∈ StB (k+1) R₂ := fun w hw => cons_mem_StB (by linarith) hw
  have hcq : ∀ w : Fin (k+1) → ℂ, qf w = 1 → qf (Fin.cons 0 w : Fin (k+2) → ℂ) = 1 := fun w hq => by rw [qf_cons, hq]; simp
  set P : A := 1 - e 0 with hP
  have hP1 : P * e 0 = 0 := by rw [hP, sub_mul, one_mul, hF.r, sub_self]
  have hP2 : e 0 * P = 0 := by rw [hP, mul_sub, mul_one, hF.r, sub_self]
  have hPn : ∀ b, ‖P * b * P‖ ≤ 4 * ‖b‖ := by
    intro b
    have h1 : ‖P * b‖ ≤ 2 * ‖b‖ := by
      rw [hP, sub_mul, one_mul]
      have := (norm_mul_le (e 0) b).trans (mul_le_of_le_one_left (norm_nonneg b) (hF.b 0))
      linarith [norm_sub_le b (e 0 * b)]
    have h2 : ‖P * b * P‖ ≤ 2 * ‖P * b‖ := by
      nth_rewrite 2 [hP]
      rw [mul_sub, mul_one]
      have := (norm_mul_le (P * b) (e 0)).trans (mul_le_of_le_one_right (norm_nonneg _) (hF.b 0))
      linarith [norm_sub_le (P * b) (P * b * e 0)]
    linarith
  set f : (Fin (k+1) → ℂ) → A := fun w => 1 + P * (c' (Fin.cons 0 w) - 1) * P with hf
  have hfe : ∀ w ∈ Pl (k+1) R₂, qf w = 1 → f w = c' (Fin.cons 0 w) := fun w hw hq => by
    have h1 := hc'e _ (hcons w hw) (hcq w hq)
    have h2 := t_mul_const (hc'G _ (hcons w hw)) h1
    have h3 := congrArg T.t h2
    rw [T.mul', T.inv', hF.t0] at h3
    have h4 : (c' (Fin.cons 0 w) - 1) * e 0 = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    have h5 : e 0 * (c' (Fin.cons 0 w) - 1) = 0 := by rw [mul_sub, h3, mul_one, sub_self]
    change 1 + P * _ * P = _
    rw [hP, sub_mul, h5, one_mul, sub_zero, mul_sub, h4, mul_one, sub_zero]; abel
  obtain ⟨m, hmd1, hmG1, hmf1, hms1⟩ := hEk2 A T (Je J (e 0)) (isClosed_Je hJ) (stable_Je hT hF.t0) f
    ((((hc'd.comp differentiable_cons.differentiableOn hcons).sub_const _).const_mul _).mul_const _ |>.const_add _)
    (fun w hw => by
      change 1 + P * _ * P - 1 ∈ _
      rw [add_sub_cancel_left]
      exact ⟨hI.r _ _ (hI.l _ _ (hc'G _ (hcons w hw)).2.2), by rw [mul_assoc, hP1, mul_zero], by rw [← mul_assoc, ← mul_assoc, hP2, zero_mul, zero_mul]⟩)
    (fun w hw hq => by
      rw [hfe w hw hq]
      have h0 := hc'G _ (hcons w hw)
      have h1 := hc'e _ (hcons w hw) (hcq w hq)
      have h2 := t_mul_const h0 h1
      have h3 := congrArg T.t h2
      rw [T.mul', T.inv', hF.t0] at h3
      exact ⟨h0.1, h0.2.1, h0.2.2, by rw [sub_mul, h1, one_mul, sub_self], by rw [mul_sub, h3, mul_one, sub_self]⟩)
    (fun x hx => by
      change ‖1 + P * _ * P - 1‖ ≤ _
      rw [add_sub_cancel_left]
      have := hc's _ (cons_mem_RB hx) (by simp)
      refine (hPn _).trans ?_
      nlinarith [mul_nonneg (show 0 ≤ D by linarith) hη0.le])
  have hmGJ : ∀ w ∈ Pl (k+1) B', m w ∈ Grp T J := fun w hw => ⟨(hmG1 w hw).1, (hmG1 w hw).2.1, (hmG1 w hw).2.2.1⟩
  have hBS : StB (k+1) B' ⊆ StB (k+1) R₂ := StB_mono hR₂
  obtain ⟨γ, hγd, hγG, hγ1, hγZ, hγs⟩ := hst A T J hJ hT c' m (hc'd.mono hBS) (fun z hz => hc'G z (hBS hz)) hmd1 hmGJ
    (fun w hw hq => by rw [hmf1 w hw hq, hfe w (Pl_mono hR₂ hw) hq])
    (fun x hx h0 => (hc's x hx h0).trans (by nlinarith [mul_nonneg (show 0 ≤ D by linarith) hη0.le])) hms1
  have hγZ' := hγZ (e 0) (fun z hz hq => hc'e z (hBS hz) hq) (fun w hw => by
    have := (hmG1 w hw).2.2.2.1
    rwa [sub_mul, one_mul, sub_eq_zero] at this)
  have hOz := Oz_sub_StB (k := k) hr1
  have hOS : bx (Oz r (1/4)) (rho k r) 1 ⊆ StB (k+1) R₂ := hOz.trans ((StB_mono hB').trans hBS)
  have hOU : bx (Oz r (1/4)) (rho k r) 1 ⊆ bx (Op r₁ (1/4)) (rho k r₁) 1 := hOS.trans hSp
  obtain ⟨X, hXd, hXG, hXp, hXm, hXs⟩ := glue (Z := Ze e) (r := r) (ϱ := rho k r) (d := 1/4)
    (c := fun z => cst (U z) * γ z * cst (T.t (U z)))
    (Xp := Xp) (Xm := Xm) (ε := ε₁) hJ hT differentiable_Ze
    (fun z hq => by rw [mul_assoc, (Ze_un hF hq).1, (Ze_un hF hq).2])
    (fun _ b hb => hI.r _ _ (hI.l _ _ hb)) (good_rho hr1) (by norm_num) le_rfl
    ⟨(((cstL (A := A)).differentiable.comp_differentiableOn (hUd.mono hOU)).mul (hγd.mono hOz)).mul
        ((cstL (A := A)).differentiable.comp_differentiableOn (hTd (hUd.mono hOU))), fun z hz => by
        have h1 := mem_Grp_cm.1 (hγG z (hOz hz))
        refine mem_Grp_cm.2 ⟨fun x hx => ?_, fun s => conj_idl hI (hUG z (hOU hz)) (h1.2 s)⟩
        change U z * γ z x * T.t (U z) = 1
        rw [h1.1 x hx, mul_one, (hUG z (hOU hz)).2.1], fun z hz hq => by
        have h1 := hγZ' z (hOz hz) hq
        have h2 : ∀ s, γ z s * e 0 = e 0 := fun s => congrArg (fun f : C(unitInterval, A) => f s) h1
        ext s
        change U z * γ z s * T.t (U z) * Ze e z = Ze e z
        rw [← hUZ z (hOU hz) hq, mul_assoc, ← mul_assoc (T.t _), (hUG z (hOU hz)).1, one_mul, mul_assoc, h2]⟩
    (hpd.mono (bx_Op_mono_r hrr)) (fun z hz => hpG z (bx_Op_mono_r hrr hz))
    (hmd.mono (bx_Om_mono_r hrr)) (fun z hz => hmG z (bx_Om_mono_r hrr hz))
    (fun z hz => by
      have hU1 := (hUG z (hOU hz)).2.1
      change Xp z * (U z * γ z 1 * T.t (U z)) = Xm z
      rw [hγ1 z (hOz hz)]
      calc _ = Xp z * ((U z * T.t (U z)) * c0 z * (U z * T.t (U z))) := by rw [hc']; simp only [T.inv', mul_assoc]
        _ = (Xp z * T.t (Xp z)) * Xm z := by rw [hU1, one_mul, mul_one, hc0]; simp only [mul_assoc]
        _ = Xm z := by rw [(hpG z (hOU hz)).2.1, one_mul]) hε₁0 hε₁1
    (fun x hx h0 => (hps x hx h0).trans (by linarith)) (fun x hx h0 => (hms x hx h0).trans (by linarith))
    (fun x hx h0 => by
      have a1 := abs_le.1 h0
      have hxS : x ∈ StB (k+1) (BB k r + 1) := ⟨h0.trans_lt (by norm_num), fun j => by
        linarith [RB_norm hx j, BB_ge (k := k) hr1]⟩
      have h1 := hγs x hx h0 hxS
      have hxb := RB_half_sub (k := k) hr11 ⟨hx, a1.1⟩
      refine (ContinuousMap.norm_le _ hε₁0.le).2 fun s => ?_
      change ‖U x * γ x s * T.t (U x) - 1‖ ≤ _
      have e1 : U x * γ x s * T.t (U x) - 1 = U x * (γ x s - 1) * T.t (U x) := by
        rw [mul_sub, sub_mul, mul_one, (hUG x hxb).2.1]
      rw [e1]
      refine (hconj _ _ (hUs x hx a1.1)).trans ?_
      have h2 := (ContinuousMap.norm_coe_le_norm (γ x - 1) s).trans h1
      calc D * ‖γ x s - 1‖ ≤ D * (ε₁ / D) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = ε₁ := by field_simp)
  refine ⟨X, hXd.mono fun z hz => Pl_sub_Sq hr1 (Pl_mono (le_max_left _ _) hz),
    fun z hz => hXG z (Pl_sub_Sq hr1 (Pl_mono (le_max_left _ _) hz)), fun z hz hq => ?_, fun x hx => (hXs x hx).trans hε₁2⟩
  have hz' := Pl_sub_Sq (k := k) hr1 (Pl_mono (le_max_left _ _) hz)
  rcases Sq_cover hz' with h | h
  · rw [hXp z hz' hq h]
    exact hpf z (bx_Op_mono_r hrr (bx_mono (fun a b hab => Op_mono (by norm_num) hab) _ (by norm_num) h)) hq
  · rw [hXm z hz' hq h]
    exact hmf z (bx_Om_mono_r hrr (bx_mono (fun a b hab => Om_mono (by norm_num) hab) _ (by norm_num) h)) hq
end Oka

end PP

section PQ

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


universe u

section PolyRunge
variable {k : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {T : AInv A} {J : NonUnitalSubalgebra ℂ A} {Z : (Fin (k+2) → ℂ) → A}

theorem Pl_eq_PD {n : ℕ} {R : ℝ} : Pl n R = PD Finset.univ R := by ext z; simp [Pl, PD]

theorem isCompact_CPl (n : ℕ) (R : ℝ) : IsCompact {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ R} := by
  have : {z : Fin n → ℂ | ∀ i, ‖z i‖ ≤ R} = Set.pi univ fun _ => closedBall (0:ℂ) R := by
    ext z; simp [Set.mem_pi]
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem runge_poly_S {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {n : ℕ} {R R' : ℝ} {f : (Fin n → ℂ) → E} {ε : ℝ} {S : Submodule ℂ E}
    (hS : IsClosed (S : Set E)) (hR' : 0 < R') (hRR : R' < R)
    (hf : DifferentiableOn ℂ f (Pl n R)) (hfS : ∀ z ∈ Pl n R, f z ∈ S) (hε : 0 < ε) :
    ∃ g : (Fin n → ℂ) → E, Differentiable ℂ g ∧ (∀ z, g z ∈ S) ∧ ∀ z ∈ Pl n R', ‖f z - g z‖ ≤ ε := by
  haveI : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨g, hg, hgf⟩ := differentiableOn_codRestrict hS (isOpen_Pl n R) hf hfS
  rw [Pl_eq_PD] at hg
  obtain ⟨u, hu, hub⟩ := runge_polydisc hR' hRR hg hε
  refine ⟨fun z => u z, S.subtypeL.differentiable.comp hu, fun z => (u z).2, fun z hz => ?_⟩
  rw [← hgf z (Pl_mono hRR.le hz)]; exact hub z fun i => (hz i).le

theorem poly_runge (hJ : IsClosed (J : Set A)) (hZd : Differentiable ℂ Z)
    (hZ : ∀ z, qf z = 1 → Z z * T.t (Z z) * Z z = Z z)
    (hPr : ∀ z, ∀ b ∈ J, Prj T (Z z) b ∈ J) {R r : ℝ} (hR : 0 < R) (hRr : R < r) (hr : 1 ≤ r) :
    RLin T J Z (Pl (k+2) (BB k r)) (Pl (k+2) R) univ := by
  intro b M ε hε hb hM
  have hg := good_rho (k := k) hr
  obtain ⟨S, B, hSn, hBn, hS, hB⟩ := hull_bounds (T := T) hZd (isCompact_Hull r (rho k r))
  have hO : ball (0:ℂ) r ⊆ CRect (-(r+1)) (r+1) (-(r+1)) (r+1) := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have h1 := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ.le)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ.le)
    exact ⟨by linarith [h1.1], by linarith [h1.2], by linarith [h2.1], by linarith [h2.2]⟩
  have hs1 : Dom (ball (0:ℂ) r) (fun j => rho k r j + 1) ⊆ Pl (k+2) (BB k r) := by
    intro z hz j
    by_cases hj : j = 0
    · subst hj
      have := mem_ball_zero_iff.1 hz.1
      linarith [rho_le_BB (k := k) hr 0, le_rho (k := k) hr 0]
    · exact (hz.2 j hj).trans_le (rho_le_BB hr j)
  obtain ⟨W, hWd, hWL, hW⟩ := decomp hJ hZd hPr hg isOpen_ball hO
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num) le_rfl hSn hS
    (hb.mono hs1) fun z hz => hM z (hs1 hz)
  have hs2 : Pl (k+2) r ⊆ Dom (ball (0:ℂ) r) (fun j => rho k r j + 1/2) := fun z hz =>
    ⟨mem_ball_zero_iff.2 (hz 0), fun j _ => by have := hz j; have := le_rho (k := k) hr j; linarith⟩
  have hs3 : Pl (k+2) r ⊆ Pl (k+2) (BB k r) := Pl_mono (by linarith [rho_le_BB (k := k) hr 0, le_rho (k := k) hr 0])
  have hε' : 0 < ε / (S^2 + B + 1) := by positivity
  obtain ⟨b', hb'd, hb'L, hb'⟩ := runge_poly_S (isClosed_Lie (T := T) hJ) hR hRr (hb.d.mono hs3)
    (fun z hz => hb.m z (hs3 hz)) hε'
  obtain ⟨W', hW'd, hW'L, hW'⟩ := runge_poly_S (isClosed_Lie (T := T) hJ) hR hRr (hWd.mono hs2)
    (fun z _ => hWL z) hε'
  refine ⟨_, LC_mk hZd hZ hPr hb'd.differentiableOn hb'L hW'd.differentiableOn hW'L, fun z hz => ?_⟩
  have hz' := hs2 (Pl_mono hRr.le hz)
  have hzH : z ∈ Hull r (rho k r) := ⟨hO hz'.1, fun j hj => by have := hz'.2 j hj; linarith⟩
  exact LC_err hSn hBn (hS z hzH) (hB z hzH) (hb' z hz) (hW' z hz) (hW z hz').1
end PolyRunge

section ML
variable {k : ℕ}

theorem Fra.cst' {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : AInv A} {n : ℕ}
    {e : Fin (n+1) → A} (hF : Fra T e) : Fra (T.cm unitInterval) fun i => cst (e i) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · ext s; change T.t (e i) * e j = _
    rw [hF.o]; split_ifs <;> rfl
  · ext s; exact hF.r i
  · exact (ContinuousMap.norm_le _ zero_le_one).2 fun s => hF.b i

theorem Ze_cst {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} (e : Fin (n+1) → A) (z : Fin (n+1) → ℂ) :
    Ze (fun i => cst (e i)) z = cst (Ze e z) := by
  ext s; simp [Ze, ContinuousMap.sum_apply]

theorem Un.fix {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {T : AInv A} {E u : A} (h : Un T E u) :
    u * T.t u * u = u := by rw [mul_assoc, h.1, h.2]

/-- small automorphisms fixing `z` are joined to `1` by a path of such automorphisms -/
theorem fix_path (hE : EP.{u} (k+1)) : ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, ∃ R' : ℝ, R ≤ R' ∧ 1 < R' ∧
    ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : AInv A) (e : Fin (k+2) → A), Fra T e →
      ∀ h, GC T ⊤ (Ze e) (Pl (k+2) R') h → (∀ x ∈ RB (k+2), ‖h x - 1‖ ≤ ε) →
      ∃ c, GC (T.cm unitInterval) (Jc ⊤) (fun z => cst (Ze e z)) (Pl (k+2) R) c ∧ ∀ z ∈ Pl (k+2) R, c z 1 = h z := by
  obtain ⟨δ, hδ, hF⟩ := F_ext hE (ε := 1) one_pos
  have hkp : (0:ℝ) < k + 2 := by positivity
  refine ⟨min (1/4) (δ / (6*(k+2))), by positivity, fun R => ?_⟩
  obtain ⟨R', hRR, hR1, hF⟩ := hF R
  refine ⟨R', hRR, hR1, ?_⟩
  intro A _ _ _ T e hfr h hh hhs
  have hI := idl_top T
  obtain ⟨p, hpd, hpG, hp1, hpZ, hps⟩ := radial_path hI.c hR1 hh.d hh.m
    ((hhs 0 (zero_mem_RB _)).trans (min_le_left _ _))
  have hZd : Differentiable ℂ fun z => cst (Ze e z) := cst_diff differentiable_Ze
  have hps' := hps _ (min_le_left _ _) hhs
  obtain ⟨X, hXd, hXG, hXZ, -⟩ := hF C(unitInterval, A) (T.cm unitInterval) (JX ⊤ unitInterval {0, 1}) (fun i => cst (e i)) (idl_JX hI unitInterval _)
    hfr.cst' (fun z => p z * cst (Ze e z)) (hpd.mul hZd.differentiableOn)
    (fun z hz hq => ((un_cm.2 fun s => Ze_un hfr hq : Un (T.cm unitInterval) (cst (e 0)) (cst (Ze e z)))).gmul (hpG z hz))
    (fun z hz hq => by
      rw [Ze_cst]
      refine ⟨fun s hs => ?_, fun _ => trivial⟩
      change p z s * Ze e z - Ze e z = 0
      rcases hs with rfl | rfl
      · rw [(mem_Grp_cm.1 (hpG z hz)).1 0 rfl, one_mul, sub_self]
      · rw [hp1 z hz, hh.z z hz hq, sub_self])
    (fun x hx _ => by
      rw [Ze_cst]
      have e1 : p x * cst (Ze e x) - cst (Ze e x) = (p x - 1) * cst (Ze e x) := by rw [sub_mul, one_mul]
      have e2 : ‖cst (Ze e x)‖ ≤ (k+2) := by
        refine (ContinuousMap.norm_le _ hkp.le).2 fun s => ?_
        have := Ze_norm hfr x (B := 1) fun i => RB_norm hx i
        push_cast at this; rw [cst_apply]; linarith
      rw [e1]
      calc _ ≤ (6 * (δ / (6*(k+2)))) * (k+2) := (norm_mul_le _ _).trans
            (mul_le_mul ((hps' x hx).trans (by gcongr; exact min_le_right _ _)) e2 (norm_nonneg _) (by positivity))
        _ = δ := by field_simp)
  refine ⟨fun z => (T.cm unitInterval).t (X z) * p z, ⟨((T.cm unitInterval).t.differentiable.comp_differentiableOn hXd).mul
    (hpd.mono (Pl_mono hRR)), fun z hz => mem_Grp_cm.2 ⟨?_, fun s => ?_⟩, fun z hz hq => ?_⟩, fun z hz => ?_⟩
  · rintro s rfl
    change T.t (X z 0) * p z 0 = 1
    rw [(mem_Grp_cm.1 (hXG z hz)).1 0 (by simp), (mem_Grp_cm.1 (hpG z (Pl_mono hRR hz))).1 0 rfl, T.one', one_mul]
  · exact mul_mem_Grp (inv_mem_Grp hI.s ((mem_Grp_cm.1 (hXG z hz)).2 s))
      ((mem_Grp_cm.1 (hpG z (Pl_mono hRR hz))).2 s)
  · have h1 := hXZ z hz hq
    rw [Ze_cst] at h1
    rw [mul_assoc, ← h1, ← mul_assoc, (hXG z hz).1, one_mul]
  · change T.t (X z 1) * p z 1 = h z
    rw [(mem_Grp_cm.1 (hXG z hz)).1 1 (by simp), hp1 z (Pl_mono hRR hz), T.one', one_mul]

/-- approximation of small automorphisms fixing `z` by entire ones -/
theorem fix_runge (hE : EP.{u} (k+1)) : ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, ∃ R' : ℝ, R ≤ R' ∧ 1 < R' ∧
    ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : AInv A) (e : Fin (k+2) → A), Fra T e →
      ∀ h, GC T ⊤ (Ze e) (Pl (k+2) R') h → (∀ x ∈ RB (k+2), ‖h x - 1‖ ≤ ε) → ∀ η : ℝ, 0 < η →
      ∃ g, GC T ⊤ (Ze e) univ g ∧ ∀ z ∈ Pl (k+2) R, ‖g z - h z‖ ≤ η := by
  obtain ⟨ε, hε, hP⟩ := fix_path (k := k) hE
  refine ⟨ε, hε, fun R => ?_⟩
  set r := max R 1 + 1 with hr
  have hr1 : 1 ≤ r := by have := le_max_right R 1; linarith
  obtain ⟨R', hRR, hR1, hP⟩ := hP (BB k r + 1)
  have hRB : R ≤ BB k r := by
    linarith [rho_le_BB (k := k) hr1 0, le_rho (k := k) hr1 0, le_max_left R 1]
  refine ⟨R', by linarith, hR1, ?_⟩
  intro A _ _ _ T e hfr h hh hhs η hη
  have hI := idl_top T
  obtain ⟨c, hc, hc1⟩ := hP A T e hfr h hh hhs
  have hZ : ∀ z, qf z = 1 → Ze e z * T.t (Ze e z) * Ze e z = Ze e z := fun z hq => (Ze_un hfr hq).fix
  have hZd : Differentiable ℂ (Ze e) := differentiable_Ze
  have hR := poly_runge (k := k) (T := T.cm unitInterval) (J := Jc ⊤) (Z := fun z => cst (Ze e z)) (isClosed_JX hI.c _ _)
    (cst_diff hZd) (cst_constraint hZ) (cst_Prj fun _ _ _ => trivial)
    (R := max R 1) (r := r) (by positivity) (by linarith) hr1
  obtain ⟨g, hg, hgc⟩ := runge_group (Ω0 := Pl (k+2) (BB k r + 1)) hI.c hI.s (isOpen_Pl _ _) (isCompact_CPl (k+2) (BB k r))
    (fun z hz i => (hz i).le) (fun z hz i => (hz i).trans_lt (by linarith)) (Pl_mono (by
      linarith [rho_le_BB (k := k) hr1 0, le_rho (k := k) hr1 0])) hR hc hη
  refine ⟨fun z => g z 1, ⟨(ContinuousMap.evalCLM (M := A) ℂ (1:unitInterval)).differentiable.comp_differentiableOn hg.d,
    fun z hz => (mem_Grp_cm.1 (hg.m z hz)).2 1, fun z hz hq => congrArg (fun f : C(unitInterval, A) => f 1) (hg.z z hz hq)⟩,
    fun z hz => ?_⟩
  rw [← hc1 z (Pl_mono (by linarith) hz)]
  exact ((g z - c z).norm_coe_le_norm 1).trans (hgc z (Pl_mono (le_max_left _ _) hz))

/-- global solution for maps close to the identity on the real sphere -/
theorem ML_ext (hE : EP.{u} (k+1)) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : AInv A) (e : Fin (k+2) → A), Fra T e →
      ∀ Y : (Fin (k+2) → ℂ) → A, Differentiable ℂ Y → (∀ z, qf z = 1 → Un T (e 0) (Y z)) →
      (∀ x ∈ RB (k+2), qf x = 1 → ‖Y x - Ze e x‖ ≤ δ) →
      ∃ X : (Fin (k+2) → ℂ) → A, Differentiable ℂ X ∧ (∀ z, X z ∈ Grp T ⊤) ∧ ∀ z, qf z = 1 → X z * Ze e z = Y z := by
  obtain ⟨ε, hε, hP⟩ := fix_runge (k := k) hE
  obtain ⟨δ, hδ, hF⟩ := F_ext (k := k) hE (ε := min 1 (ε/3)) (by positivity)
  choose Rr hRr hRr1 hP using hP
  refine ⟨δ, hδ, ?_⟩
  intro A _ _ _ T e hfr Y hYd hYU hYs
  have hI := idl_top T
  set L : ℕ → ℝ := fun n => Rr (n+1) + 1 + n with hL
  have hLn : ∀ n : ℕ, Rr (n+1) ≤ L n := fun n => by simp only [hL]; have : (0:ℝ) ≤ n := n.cast_nonneg; linarith
  have hLm : ∀ n : ℕ, ((n:ℝ)+1) < L n := fun n => by
    simp only [hL]; have : (0:ℝ) ≤ n := n.cast_nonneg; linarith [hRr (n+1)]
  have hS : ∀ n : ℕ, ∃ X : (Fin (k+2) → ℂ) → A, DifferentiableOn ℂ X (Pl (k+2) (max (L n) (L (n+1)))) ∧
      (∀ z ∈ Pl (k+2) (max (L n) (L (n+1))), X z ∈ Grp T ⊤) ∧
      (∀ z ∈ Pl (k+2) (max (L n) (L (n+1))), qf z = 1 → X z * Ze e z = Y z) ∧
      ∀ x ∈ RB (k+2), ‖X x - 1‖ ≤ min 1 (ε/3) := by
    intro n
    obtain ⟨R', -, -, hF⟩ := hF (max (L n) (L (n+1)))
    exact hF A T ⊤ e hI hfr Y hYd.differentiableOn (fun z _ hq => hYU z hq) (fun _ _ _ => trivial) hYs
  choose S hSd hSG hSZ hSs using hS
  have hin : ∀ n m : ℕ, m ≤ n → Pl (k+2) ((m:ℝ)+2) ⊆ Pl (k+2) (max (L n) (L (n+1))) := fun n m hnm => by
    refine Pl_mono ?_
    have := hLm (n+1); have h2 : (m:ℝ) ≤ n := Nat.cast_le.2 hnm; push_cast at this
    exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨K, hK0, hK⟩ := dep_choice (X := (Fin (k+2) → ℂ) → A) (fun _ K => GC T ⊤ (Ze e) univ K)
    (fun n K K' => ∀ z ∈ Pl (k+2) ((n:ℝ)+2), ‖S (n+1) z * K' z - S n z * K z‖ ≤ 1 * (1/2)^n) (fun _ => 1)
    ⟨differentiableOn_const _, fun _ _ => one_mem_Grp, fun _ _ _ => one_mul _⟩ (by
      intro n K hK
      have hs1 : Pl (k+2) (L (n+1)) ⊆ Pl (k+2) (max (L n) (L (n+1))) := Pl_mono (le_max_right _ _)
      have hs2 : Pl (k+2) (L (n+1)) ⊆ Pl (k+2) (max (L (n+1)) (L (n+1+1))) := Pl_mono (le_max_left _ _)
      have hh : GC T ⊤ (Ze e) (Pl (k+2) (L (n+1))) fun z => T.t (S (n+1) z) * S n z :=
        ⟨(T.t.differentiable.comp_differentiableOn ((hSd (n+1)).mono hs2)).mul ((hSd n).mono hs1),
          fun z hz => mul_mem_Grp (inv_mem_Grp hI.s (hSG _ z (hs2 hz))) (hSG n z (hs1 hz)),
          fun z hz hq => by
            rw [mul_assoc, hSZ n z (hs1 hz) hq, ← hSZ (n+1) z (hs2 hz) hq, ← mul_assoc, (hSG _ z (hs2 hz)).1, one_mul]⟩
      have hcl : {z : Fin (k+2) → ℂ | ∀ i, ‖z i‖ ≤ (n:ℝ)+2} ⊆ Pl (k+2) (L (n+1)) := fun z hz i =>
        (hz i).trans_lt (by have := hLm (n+1); push_cast at this; linarith)
      obtain ⟨C1, hC1⟩ := (isCompact_CPl (k+2) ((n:ℝ)+2)).exists_bound_of_continuousOn
        (((hSd (n+1)).mono hs2).continuousOn.mono hcl)
      obtain ⟨C2, hC2⟩ := (isCompact_CPl (k+2) ((n:ℝ)+2)).exists_bound_of_continuousOn
        (hK.d.continuousOn.mono (subset_univ _))
      obtain ⟨g, hg, hgc⟩ := hP ((n+1:ℕ)+1) A T e hfr _ (hh.mono (Pl_mono (hLn (n+1)))) (fun x hx => by
        have a1 := small_mul (min_le_left _ _) ((small_t T _).le.trans (hSs (n+1) x hx)) (hSs n x hx)
        have a2 := min_le_right (1:ℝ) (ε/3)
        linarith) ((1/2)^n / (|C1| * |C2| + 1)) (by positivity)
      refine ⟨fun z => g z * K z, hg.mul hK, fun z hz => ?_⟩
      have hzc : z ∈ {z : Fin (k+2) → ℂ | ∀ i, ‖z i‖ ≤ (n:ℝ)+2} := fun i => (hz i).le
      have hS1 := hSG (n+1) z (hs2 (hcl hzc))
      have e1 : S (n+1) z * (g z * K z) - S n z * K z = S (n+1) z * (g z - T.t (S (n+1) z) * S n z) * K z := by
        rw [mul_sub, ← mul_assoc _ (T.t _), hS1.2.1, one_mul, sub_mul, mul_assoc]
      have b1 := (hC1 z hzc).trans (le_abs_self _)
      have b2 := (hC2 z hzc).trans (le_abs_self _)
      have b3 := hgc z (Pl_mono (by push_cast; linarith) hz)
      change ‖S (n+1) z * (g z * K z) - S n z * K z‖ ≤ _
      rw [e1, one_mul]
      have hq0 : (0:ℝ) < (1/2)^n := by positivity
      calc _ ≤ |C1| * ((1/2)^n / (|C1| * |C2| + 1)) * |C2| := (norm_mul_le _ _).trans
            (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul b1 b3 (norm_nonneg _) (abs_nonneg _))) b2
              (norm_nonneg _) (by positivity))
        _ = (1/2)^n * ((|C1| * |C2|) / (|C1| * |C2| + 1)) := by ring
        _ ≤ (1/2)^n * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hq0.le
            rw [div_le_one (by positivity)]; linarith
        _ = _ := mul_one _)
  set G : ℕ → (Fin (k+2) → ℂ) → A := fun n z => S n z * K n z with hG
  set X : (Fin (k+2) → ℂ) → A := fun z => limUnder atTop fun n => G n z with hX
  have key : ∀ m : ℕ, TendstoUniformlyOn (fun n => G (n+m)) X atTop (Pl (k+2) ((m:ℝ)+2)) := by
    intro m
    obtain ⟨g, hg, -⟩ := geom_limit (G := fun n => G (n+m)) (S := Pl (k+2) ((m:ℝ)+2)) (B := 1) (r := 1/2)
      (by norm_num) (by norm_num) (fun n z hz => by
        have h1 := (hK (n+m)).2 z (Pl_mono (by push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]) hz)
        change ‖G (n+1+m) z - G (n+m) z‖ ≤ _
        rw [show n+1+m = n+m+1 by ring]
        refine h1.trans ?_
        rw [one_mul, one_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    refine hg.congr_right fun z hz => ?_
    have h2 : Tendsto (fun n => G (n+m) z) atTop (𝓝 (g z)) := hg.tendsto_at hz
    exact (((tendsto_add_atTop_iff_nat (f := fun n => G n z) m).1 h2).limUnder_eq).symm
  have hex : ∀ z : Fin (k+2) → ℂ, ∃ m : ℕ, z ∈ Pl (k+2) ((m:ℝ)+2) := fun z => by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    exact ⟨m, fun i => (norm_le_pi_norm z i).trans_lt (by linarith)⟩
  have hGG : ∀ m n : ℕ, ∀ z ∈ Pl (k+2) ((m:ℝ)+2), G (n+m) z ∈ Grp T ⊤ := fun m n z hz =>
    mul_mem_Grp (hSG _ z (hin (n+m) m (by omega) hz)) ((hK (n+m)).1.m z trivial)
  refine ⟨X, fun z => ?_, fun z => ?_, fun z hq => ?_⟩
  · obtain ⟨m, hm⟩ := hex z
    refine (differentiableOn_of_tendsto (isOpen_Pl _ _) (f := fun n => G (n+m)) (g := X) (fun n => ?_)
      fun w hw => ⟨_, (isOpen_Pl _ _).mem_nhds hw, key m⟩).differentiableAt ((isOpen_Pl _ _).mem_nhds hm)
    exact ((hSd _).mono (hin (n+m) m (by omega))).mul ((hK (n+m)).1.d.mono (subset_univ _))
  · obtain ⟨m, hm⟩ := hex z
    exact (isClosed_Grp hI.c).mem_of_tendsto ((key m).tendsto_at hm) (Eventually.of_forall fun n => hGG m n z hm)
  · obtain ⟨m, hm⟩ := hex z
    refine tendsto_nhds_unique (((key m).tendsto_at hm).mul_const (Ze e z)) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    change Y z = S (n+m) z * K (n+m) z * Ze e z
    rw [mul_assoc, (hK (n+m)).1.z z trivial hq, hSZ _ z (hin (n+m) m (by omega) hm) hq]
end ML
end Oka

end PQ

section PR

open scoped Topology Complex
open Set Filter Metric OMA.P_mo_374847

namespace Oka


universe u

/-- the real sphere -/
def KS (k : ℕ) : Set (Fin k → ℂ) := {x | x ∈ RB k ∧ qf x = 1}

theorem isCompact_KS (k : ℕ) : IsCompact (KS k) :=
  (isCompact_RB k).inter_right (isClosed_eq differentiable_qf.continuous continuous_const)

section Hom
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : AInv A} {E : A}

theorem pr_mul' {u : C(unitInterval, A)} {m : ℕ} (hu : Un (T.cm unitInterval) (cst E) u) (hf : Fine T u m) (j : ℕ) :
    pr T u m j * cst (u 0) = kap (node m j) u := by
  induction j with
  | zero => rw [node_zero, kap_zero', pr, one_mul]
  | succ j ih => rw [pr, mul_assoc, ih, rr_mul (un_kap hu _) (un_kap hu _) (hf.lt j)]

theorem pr_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X} {u : X → C(unitInterval, A)} (hu : ContinuousOn u s) {m : ℕ}
    (hf : ∀ x ∈ s, Fine T (u x) m) (j : ℕ) : ContinuousOn (fun x => pr T (u x) m j) s := by
  induction j with
  | zero => exact continuousOn_const
  | succ j ih =>
    exact (rr_continuousOn ((kap (A := A) _).continuous.comp_continuousOn hu) ((kap (A := A) _).continuous.comp_continuousOn hu)
      fun x hx => hf x hx j).mul ih
end Hom

theorem homotopy_ext {k : ℕ} {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : AInv A}
    {e : Fin (k+2) → A} (hfr : Fra T e) {Y : (Fin (k+2) → ℂ) → A} (hYd : Differentiable ℂ Y)
    (hYU : ∀ z, qf z = 1 → Un T (e 0) (Y z)) {H : (Fin (k+2) → ℂ) → C(unitInterval, A)} (hH : ContinuousOn H (KS (k+2)))
    (hHU : ∀ x ∈ KS (k+2), ∀ s, Un T (e 0) (H x s)) (h0 : ∀ x ∈ KS (k+2), H x 0 = Ze e x)
    (h1 : ∀ x ∈ KS (k+2), H x 1 = Y x) :
    ∃ X : (Fin (k+2) → ℂ) → A, Differentiable ℂ X ∧ (∀ z, X z ∈ Grp T ⊤) ∧ ∀ z, qf z = 1 → X z * Ze e z = Y z := by
  obtain ⟨δ, hδ, hML⟩ := ML_ext.{u} (k := k) (EP_all k)
  have hI := idl_top T
  have hK := isCompact_KS (k+2)
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 < M ∧ ∀ x ∈ KS (k+2), ‖H x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hH
    exact ⟨max M 1, by positivity, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  obtain ⟨m, hm, hfine⟩ := exists_fine' (hK.image_of_continuousOn hH) (show 0 < 1/8/(3*M+2*M^3) by positivity)
  have hF : ∀ x ∈ KS (k+2), Fine T (H x) m := by
    intro x hx j
    refine (Bb_small (un_kap (un_cm.2 (hHU x hx)) _) ((norm_kap_le _ _).trans (hM x hx)) ((norm_kap_le _ _).trans (hM x hx))).trans ?_
    calc _ ≤ (3*M+2*M^3) * (1/8/(3*M+2*M^3)) := mul_le_mul_of_nonneg_left (hfine _ ⟨x, hx, rfl⟩ j) (by positivity)
      _ = 1/8 := by field_simp
  have hη : 0 < δ / (M + 1) := by positivity
  obtain ⟨G, hGd, hGG, -, hGa⟩ := kernel_approx (T := T) (J := ⊤) hI.c hI.s (Ω := univ) (Z := fun _ => 0) (K := KS (k+2))
    (differentiableOn_const _) (fun _ _ _ => by simp) (fun _ _ _ _ => trivial) hK (subset_univ _) (fun x hx i => hx.1.1 i)
    (h := fun x => pr T (H x) m m) (pr_continuousOn hH hF m) (fun x hx => pr_mem (un_cm.2 (hHU x hx)) (hF x hx) m)
    (fun x _ _ => by ext s; simp) hη
  have hG1 : ∀ z, G z 1 ∈ Grp T ⊤ := fun z => (mem_Grp_cm.1 (hGG z trivial)).2 1
  have hG1d : Differentiable ℂ fun z => G z 1 :=
    (ContinuousMap.evalCLM (M := A) ℂ (1:unitInterval)).differentiable.comp (differentiableOn_univ.1 hGd)
  have hG2d : Differentiable ℂ fun z => T.t (G z 1) := T.t.differentiable.comp hG1d
  obtain ⟨X, hXd, hXG, hXZ⟩ := hML A T e hfr (fun z => T.t (G z 1) * Y z) (hG2d.mul hYd)
    (fun z hq => (hYU z hq).gmul (inv_mem_Grp hI.s (hG1 z))) (fun x hx hq => by
      have hxK : x ∈ KS (k+2) := ⟨hx, hq⟩
      have e1 := pr_mul' (un_cm.2 (hHU x hxK)) (hF x hxK) m
      rw [node_self hm, kap_one, h0 x hxK] at e1
      have e2 : pr T (H x) m m 1 * Ze e x = Y x := by
        rw [← h1 x hxK]; exact congrArg (fun f : C(unitInterval, A) => f 1) e1
      have e3 : T.t (G x 1) * Y x - Ze e x = T.t (G x 1 - pr T (H x) m m 1) * Y x := by
        have p1 : pr T (H x) m m 1 ∈ Grp T ⊤ := (mem_Grp_cm.1 (pr_mem (un_cm.2 (hHU x hxK)) (hF x hxK) m)).2 1
        have : T.t (pr T (H x) m m 1) * Y x = Ze e x := by rw [← e2, ← mul_assoc, p1.1, one_mul]
        rw [map_sub, sub_mul, this]
      rw [e3]
      have e4 : ‖Y x‖ ≤ M := by rw [← h1 x hxK]; exact ((H x).norm_coe_le_norm 1).trans (hM x hxK)
      have e5 : ‖G x 1 - pr T (H x) m m 1‖ ≤ δ / (M+1) :=
        ((G x - pr T (H x) m m).norm_coe_le_norm 1).trans (hGa x hxK)
      calc _ ≤ δ / (M+1) * M := (norm_mul_le _ _).trans (mul_le_mul (by rw [T.norm']; exact e5) e4 (norm_nonneg _) hη.le)
        _ ≤ δ / (M+1) * (M+1) := by gcongr; linarith
        _ = δ := by field_simp)
  refine ⟨fun z => G z 1 * X z, hG1d.mul hXd, fun z => mul_mem_Grp (hG1 z) (hXG z), fun z hq => ?_⟩
  rw [mul_assoc, hXZ z hq, ← mul_assoc, (hG1 z).2.1, one_mul]

section HolExt
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- a locally extendable function on the quadric has an entire extension -/
theorem hol_ext {g : (Fin (k+2) → ℂ) → E}
    (hg : ∀ x, qf x = 1 → ∃ U : Set (Fin (k+2) → ℂ), IsOpen U ∧ x ∈ U ∧ ∃ F : (Fin (k+2) → ℂ) → E,
      DifferentiableOn ℂ F U ∧ ∀ y ∈ U, qf y = 1 → F y = g y) :
    ∃ G : (Fin (k+2) → ℂ) → E, Differentiable ℂ G ∧ ∀ z, qf z = 1 → G z = g z := by
  set ρ : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ) := fun z j => z j * (csq (qf z))⁻¹ with hρ
  set U : Set (Fin (k+2) → ℂ) := {z | qf z ∈ Complex.slitPlane} with hU
  have hUo : IsOpen U := Complex.isOpen_slitPlane.preimage differentiable_qf.continuous
  have hne : ∀ z ∈ U, csq (qf z) ≠ 0 := fun z hz => csq_ne (Complex.slitPlane_ne_zero hz)
  have hρd : ∀ z ∈ U, DifferentiableAt ℂ ρ z := fun z hz => differentiableAt_pi.2 fun j =>
    (differentiable_apply j).differentiableAt.mul (((csq_differentiableAt hz).comp z (differentiable_qf z)).inv (hne z hz))
  have hρq : ∀ z ∈ U, qf (ρ z) = 1 := fun z hz => by
    rw [hρ, qf_mul, inv_pow, csq_sq, mul_inv_cancel₀ (Complex.slitPlane_ne_zero hz)]
  have hρ1 : ∀ z, qf z = 1 → ρ z = z := fun z hz => by ext j; simp [hρ, hz, csq_one]
  have h1U : ∀ z, qf z = 1 → z ∈ U := fun z hz => by
    change qf z ∈ Complex.slitPlane; rw [hz]; exact Complex.one_mem_slitPlane
  have hd : DifferentiableOn ℂ (fun z => g (ρ z)) U := by
    intro z hz
    obtain ⟨V, hV, hzV, F, hF, hFg⟩ := hg (ρ z) (hρq z hz)
    have h1 : DifferentiableAt ℂ (fun w => F (ρ w)) z :=
      (hF.differentiableAt (hV.mem_nhds hzV)).comp z (hρd z hz)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hUo.mem_nhds hz, (hρd z hz).continuousAt.preimage_mem_nhds (hV.mem_nhds hzV)] with w hw hwV
    exact (hFg _ hwV (hρq w hw)).symm
  obtain ⟨G, hGd, hG, -⟩ := lin_ext (Ω := univ) isOpen_univ hUo hd (fun z _ t ht => h1U _ (by
    rw [qf_update, ht, pp]; ring)) (S := ⊤) isClosed_univ (fun _ _ _ _ => trivial)
  exact ⟨G, differentiableOn_univ.1 hGd, fun z hz => by rw [hG z trivial hz, hρ1 z hz]⟩
end HolExt

section Mat
variable {n : ℕ}
noncomputable local instance : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.frobeniusNormedRing
noncomputable local instance : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.frobeniusNormedAlgebra
noncomputable local instance : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _

noncomputable def mT (n : ℕ) : AInv (Matrix (Fin n) (Fin n) ℂ) where
  t := LinearMap.mkContinuous (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).toLinearMap 1 fun M => by
    rw [one_mul]; exact (Matrix.frobenius_norm_transpose M).le
  mul' := fun a b => Matrix.transpose_mul a b
  inv' := fun a => Matrix.transpose_transpose a
  norm' := fun a => Matrix.frobenius_norm_transpose a

theorem mT_t (M : Matrix (Fin n) (Fin n) ℂ) : (mT n).t M = M.transpose := rfl

noncomputable def mE (i : Fin (n+1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.single i 0 1

theorem fra_mE : Fra (mT (n+1)) (mE (n := n)) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · rw [mT_t, mE, mE, Matrix.transpose_single]
    split_ifs with h
    · subst h; simp [mE]
    · simp [h]
  · simp [mE]
  · rw [mE, Matrix.frobenius_norm_def]
    have : ∑ a, ∑ b, ‖(Matrix.single i 0 1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) a b‖ ^ (2:ℝ) = 1 := by
      rw [Finset.sum_eq_single i, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; rw [Matrix.single_apply_of_col_ne _ _ hb.symm]; simp
      · simp
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_
        rw [Matrix.single_apply_of_row_ne ha.symm]; simp
      · simp
    rw [this]; simp

theorem Ze_mE (z : Fin (n+1) → ℂ) (i j : Fin (n+1)) : Ze mE z i j = if j = 0 then z i else 0 := by
  simp only [Ze, mE, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h : j = 0
  · subst h; simp
  · simp [h, Ne.symm h]

/-- the analytic part: a self map of the quadric homotopic to the identity over the real sphere extends -/
theorem final_ext {k : ℕ} {g : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ)}
    (hg : ∀ x, qf x = 1 → ∃ U : Set (Fin (k+2) → ℂ), IsOpen U ∧ x ∈ U ∧ ∃ F : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ),
      DifferentiableOn ℂ F U ∧ ∀ y ∈ U, qf y = 1 → F y = g y) (hq : ∀ x, qf x = 1 → qf (g x) = 1)
    {H : (Fin (k+2) → ℂ) × ℝ → (Fin (k+2) → ℂ)} (hH : ContinuousOn H (KS (k+2) ×ˢ Icc 0 1))
    (hHq : ∀ x ∈ KS (k+2), ∀ s ∈ Icc (0:ℝ) 1, qf (H (x, s)) = 1) (h0 : ∀ x ∈ KS (k+2), H (x, 0) = x)
    (h1 : ∀ x ∈ KS (k+2), H (x, 1) = g x) :
    ∃ F : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ), Differentiable ℂ F ∧ (∀ x, qf x = 1 → F x = g x) ∧ ∀ z, qf (F z) = qf z := by
  classical
  obtain ⟨G, hGd, hG⟩ := hol_ext hg
  have hfr := fra_mE (n := k+1)
  have hZd : Differentiable ℂ (Ze (mE (n := k+1))) := differentiable_Ze
  have hc : ContinuousOn (fun p : (Fin (k+2) → ℂ) × unitInterval => Ze (mE (n := k+1)) (H (p.1, p.2))) (KS (k+2) ×ˢ univ) := by
    refine hZd.continuous.comp_continuousOn (hH.comp (by fun_prop) fun p hp => ⟨hp.1, p.2.2⟩)
  have hc' : ContinuousOn (fun x : Fin (k+2) → ℂ => ((if hx : x ∈ KS (k+2) then
      ⟨fun s : unitInterval => Ze (mE (n := k+1)) (H (x, s)), by
        exact (hc.comp_continuous (f := fun s : unitInterval => (x, s)) (by fun_prop) fun s => ⟨hx, trivial⟩)⟩ else 0 : C(unitInterval, _)))) (KS (k+2)) := by
    rw [continuousOn_iff_continuous_restrict]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h2 : Continuous fun p : KS (k+2) × unitInterval => Ze (mE (n := k+1)) (H (p.1, p.2)) :=
      hc.comp_continuous (f := fun p : KS (k+2) × unitInterval => ((p.1 : Fin (k+2) → ℂ), p.2)) (by fun_prop) fun p => ⟨p.1.2, trivial⟩
    refine h2.congr fun p => ?_
    simp [Function.uncurry, restrict, p.1.2]
  obtain ⟨X, hXd, hXG, hXZ⟩ := homotopy_ext hfr (Y := fun z => Ze mE (G z)) (hZd.comp hGd)
    (fun z hz => Ze_un hfr (by rw [hG z hz]; exact hq z hz)) hc'
    (fun x hx s => by simp only [dif_pos hx]; exact Ze_un hfr (hHq x hx s s.2))
    (fun x hx => by simp only [dif_pos hx]; exact congrArg (Ze mE) (h0 x hx))
    (fun x hx => by simp only [dif_pos hx]; exact congrArg (Ze mE) ((h1 x hx).trans (hG x hx.2).symm))
  have hmul : ∀ z : Fin (k+2) → ℂ, X z * Ze mE z = Ze mE ((X z).mulVec z) := by
    intro z; ext i j
    rw [Matrix.mul_apply, Ze_mE]
    simp only [Ze_mE, mul_ite, mul_zero, Matrix.mulVec, dotProduct]
    split_ifs <;> simp
  have hinj : ∀ v w : Fin (k+2) → ℂ, Ze (mE (n := k+1)) v = Ze mE w → v = w := by
    intro v w h; ext i
    have := congrFun (congrFun h i) 0
    simpa [Ze_mE] using this
  refine ⟨fun z => (X z).mulVec z, ?_, fun x hx => ?_, fun z => ?_⟩
  · refine differentiable_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Differentiable.fun_sum fun j _ => Differentiable.mul ?_ (differentiable_apply j)
    have hl : Differentiable ℂ fun M : Matrix (Fin (k+2)) (Fin (k+2)) ℂ => M i j :=
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable
    exact hl.comp hXd
  · refine hinj _ _ ?_
    rw [← hmul, hXZ x hx, hG x hx]
  · have e : ∀ v : Fin (k+2) → ℂ, qf v = v ⬝ᵥ v := fun v => by simp [qf, dotProduct, sq]
    have h3 : (X z).transpose * X z = 1 := (hXG z).1
    change qf ((X z).mulVec z) = qf z
    rw [e, e, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h3, Matrix.vecMul_one]end Mat
end Oka

end PR

section PT1

open scoped Topology
open Set Filter Metric

namespace Oka

section Top
variable {l m n : ℕ}

/-- homotopy through maps without zeros off the origin -/
def Hmt (F G : (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ H : ℝ × (Fin m → ℝ) → (Fin n → ℝ), Continuous H ∧ (∀ t x, H (t, x) = 0 → x = 0) ∧
    (∀ x, H (0, x) = F x) ∧ ∀ x, H (1, x) = G x

theorem Hmt.mk' {F G : (Fin m → ℝ) → (Fin n → ℝ)} (H : ℝ × (Fin m → ℝ) → (Fin n → ℝ)) (hc : Continuous H)
    (hz : ∀ t, 0 ≤ t → t ≤ 1 → ∀ x, H (t, x) = 0 → x = 0) (h0 : ∀ x, H (0, x) = F x) (h1 : ∀ x, H (1, x) = G x) :
    Hmt F G :=
  ⟨fun p => H (max 0 (min p.1 1), p.2), hc.comp (by fun_prop),
    fun t x h => hz _ (le_max_left _ _) (max_le zero_le_one (min_le_right _ _)) x h,
    fun x => by simp [h0], fun x => by simp [h1]⟩

theorem Hmt.symm {F G : (Fin m → ℝ) → (Fin n → ℝ)} (h : Hmt F G) : Hmt G F := by
  obtain ⟨H, hc, hz, h0, h1⟩ := h
  exact ⟨fun p => H (1 - p.1, p.2), hc.comp (by fun_prop), fun t x h => hz _ x h, fun x => by simp [h1],
    fun x => by simp [h0]⟩

theorem Hmt.trans {F G K : (Fin m → ℝ) → (Fin n → ℝ)} (h : Hmt F G) (h' : Hmt G K) : Hmt F K := by
  obtain ⟨H, hc, hz, h0, h1⟩ := h
  obtain ⟨H', hc', hz', h0', h1'⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1/2 then H (2 * p.1, p.2) else H' (2 * p.1 - 1, p.2), ?_, fun t x h => ?_, fun x => ?_, fun x => ?_⟩
  · refine Continuous.if_le (hc.comp (by fun_prop)) (hc'.comp (by fun_prop)) continuous_fst continuous_const fun p hp => ?_
    rw [hp]; norm_num [h1, h0']
  · simp only at h; split_ifs at h
    · exact hz _ x h
    · exact hz' _ x h
  · norm_num [h0]
  · norm_num [h1']

theorem Hmt.comp {F G : (Fin m → ℝ) → (Fin n → ℝ)} {F' G' : (Fin l → ℝ) → (Fin m → ℝ)} (h : Hmt F G) (h' : Hmt F' G') :
    Hmt (F ∘ F') (G ∘ G') := by
  obtain ⟨H, hc, hz, h0, h1⟩ := h
  obtain ⟨H', hc', hz', h0', h1'⟩ := h'
  exact ⟨fun p => H (p.1, H' p), hc.comp (by fun_prop), fun t x h => hz' t x (hz t _ h), fun x => by simp [h0, h0'],
    fun x => by simp [h1, h1']⟩

theorem Hmt.lin {F G : (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, (1 - t) • F x + t • G x = 0 → x = 0) : Hmt F G :=
  Hmt.mk' (fun p => (1 - p.1) • F p.2 + p.1 • G p.2) (by fun_prop) h (by simp) (by simp)

theorem Hmt.rfl' {F : (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F) (h : ∀ x, F x = 0 → x = 0) : Hmt F F :=
  ⟨fun p => F p.2, by fun_prop, fun _ => h, fun _ => rfl, fun _ => rfl⟩

/-- Euclidean norm -/
noncomputable def eu (x : Fin n → ℝ) : ℝ := √(∑ i, x i ^ 2)

theorem eu_sum_nonneg (x : Fin n → ℝ) : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem eu_nonneg (x : Fin n → ℝ) : 0 ≤ eu x := Real.sqrt_nonneg _
theorem eu_sq (x : Fin n → ℝ) : eu x ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (eu_sum_nonneg x)
theorem eu_eq_zero {x : Fin n → ℝ} : eu x = 0 ↔ x = 0 := by
  rw [eu, Real.sqrt_eq_zero (eu_sum_nonneg x), Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · exact fun h => funext fun i => by simpa using h i (Finset.mem_univ i)
  · rintro rfl; simp
theorem eu_pos {x : Fin n → ℝ} (h : x ≠ 0) : 0 < eu x := (eu_nonneg x).lt_of_ne fun h' => h (eu_eq_zero.1 h'.symm)
theorem eu_zero : eu (0 : Fin n → ℝ) = 0 := eu_eq_zero.2 rfl
theorem eu_smul {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) : eu (r • x) = r * eu x := by
  rw [eu, eu, ← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  simp [mul_pow, Real.sqrt_sq hr]
theorem continuous_eu : Continuous (eu : (Fin n → ℝ) → ℝ) := by unfold eu; fun_prop
theorem eu_contDiffAt {x : Fin n → ℝ} (h : x ≠ 0) : ContDiffAt ℝ 1 eu x := by
  refine ContDiffAt.sqrt (by fun_prop) fun h' => h ?_
  rw [← eu_eq_zero, eu, h', Real.sqrt_zero]
theorem abs_le_eu (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ eu x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- radial projection -/
noncomputable def un (x : Fin n → ℝ) : Fin n → ℝ := (eu x)⁻¹ • x
def ES (n : ℕ) : Set (Fin n → ℝ) := {x | eu x = 1}

theorem un_mem {x : Fin n → ℝ} (h : x ≠ 0) : un x ∈ ES n := by
  change eu ((eu x)⁻¹ • x) = 1
  rw [eu_smul (inv_nonneg.2 (eu_nonneg x)), inv_mul_cancel₀ (eu_pos h).ne']
theorem un_of_mem {x : Fin n → ℝ} (h : x ∈ ES n) : un x = x := by rw [un, show eu x = 1 from h, inv_one, one_smul]
theorem eu_un (x : Fin n → ℝ) : eu x • un x = x := by
  by_cases h : x = 0
  · subst h; simp [un]
  · rw [un, smul_smul, mul_inv_cancel₀ (eu_pos h).ne', one_smul]
theorem un_smul {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) : un (r • x) = un x := by
  rw [un, un, eu_smul hr.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
theorem un_continuousOn : ContinuousOn (un : (Fin n → ℝ) → Fin n → ℝ) {0}ᶜ :=
  (continuous_eu.continuousOn.inv₀ fun _ h => (eu_pos h).ne').smul continuousOn_id
theorem ES_ne {x : Fin n → ℝ} (h : x ∈ ES n) : x ≠ 0 := by
  rintro rfl; exact zero_ne_one (eu_zero.symm.trans h)
theorem isCompact_ES (n : ℕ) : IsCompact (ES n) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_eu continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩)
  rw [Real.norm_eq_abs]; exact (abs_le_eu x i).trans hx.le

/-- homogeneous extension is continuous -/
theorem cone_cont {P : Type*} [TopologicalSpace P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : P × (Fin m → ℝ) → E} (hg : ContinuousOn g (univ ×ˢ ES m)) :
    Continuous fun p : P × (Fin m → ℝ) => eu p.2 • g (p.1, un p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, x⟩
  by_cases hx : x = 0
  · subst hx
    obtain ⟨C, hC⟩ := (isCompact_ES m).exists_bound_of_continuousOn
      (hg.comp (f := fun u => (p, u)) (by fun_prop) fun u hu => ⟨trivial, hu⟩)
    have h1 : ∀ᶠ q in 𝓝 p, ∀ u ∈ ES m, u ∈ ES m → ‖g (q, u)‖ < C + 1 := by
      refine (isCompact_ES m).eventually_forall_of_forall_eventually
        (P := fun q u => u ∈ ES m → ‖g (q, u)‖ < C + 1) fun u hu => ?_
      have h2 := (hg (p, u) ⟨trivial, hu⟩).norm.eventually (gt_mem_nhds ((hC u hu).trans_lt (lt_add_one C)))
      rw [eventually_nhdsWithin_iff] at h2
      exact h2.mono fun z hz h => hz ⟨trivial, h⟩
    rw [ContinuousAt]
    simp only [eu_zero, zero_smul]
    have h3 : Tendsto (fun q : P × (Fin m → ℝ) => eu q.2 * (C + 1)) (𝓝 (p, 0)) (𝓝 0) := by
      have : Continuous fun q : P × (Fin m → ℝ) => eu q.2 * (C + 1) := (continuous_eu.comp continuous_snd).mul_const _
      simpa [eu_zero] using this.tendsto (p, 0)
    refine squeeze_zero_norm' ?_ h3
    have h4 : ∀ᶠ q : P × (Fin m → ℝ) in 𝓝 (p, 0), ∀ u ∈ ES m, u ∈ ES m → ‖g (q.1, u)‖ < C + 1 :=
      (continuous_fst.tendsto (p, (0 : Fin m → ℝ))).eventually h1
    refine h4.mono fun q hq => ?_
    rw [norm_smul, Real.norm_of_nonneg (eu_nonneg _)]
    by_cases hq0 : q.2 = 0
    · rw [hq0, eu_zero]; simp
    · exact mul_le_mul_of_nonneg_left (hq _ (un_mem hq0) (un_mem hq0)).le (eu_nonneg _)
  · have hU : IsOpen {q : P × (Fin m → ℝ) | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine ContinuousOn.continuousAt (s := {q : P × (Fin m → ℝ) | q.2 ≠ 0}) ?_ (hU.mem_nhds hx)
    refine (continuous_eu.comp continuous_snd).continuousOn.smul (hg.comp (continuousOn_fst.prodMk ?_) fun q hq => ⟨trivial, un_mem hq⟩)
    exact un_continuousOn.comp continuousOn_snd fun q hq => hq

theorem cone_cont' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (Fin m → ℝ) → E} (hg : ContinuousOn g (ES m)) :
    Continuous fun x : Fin m → ℝ => eu x • g (un x) :=
  (cone_cont (P := Unit) (g := fun p => g p.2) (hg.comp continuousOn_snd fun _ h => h.2)).comp
    (continuous_const.prodMk continuous_id : Continuous fun x : Fin m → ℝ => ((), x))

/-- homogeneous maps without zeros -/
structure Kn (F : (Fin m → ℝ) → (Fin n → ℝ)) : Prop where
  c : Continuous F
  z : ∀ x, F x = 0 → x = 0
  h : ∀ r : ℝ, 0 ≤ r → ∀ x, F (r • x) = r • F x

theorem Kn_cone {g : (Fin m → ℝ) → (Fin n → ℝ)} (hg : ContinuousOn g (ES m)) (h0 : ∀ x ∈ ES m, g x ≠ 0) :
    Kn fun x => eu x • g (un x) := by
  refine ⟨cone_cont' hg, fun x hx => ?_, fun r hr x => ?_⟩
  · by_contra h
    exact (smul_ne_zero (eu_pos h).ne' (h0 _ (un_mem h))) hx
  · rcases hr.eq_or_lt with rfl | hr
    · simp [eu_zero]
    · rw [un_smul hr, eu_smul hr.le, mul_smul]

theorem Kn.eq {F : (Fin m → ℝ) → (Fin n → ℝ)} (hF : Kn F) (x : Fin m → ℝ) : F x = eu x • F (un x) := by
  rw [← hF.h _ (eu_nonneg x), eu_un]

/-- suspension -/
def Sus (F : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin (m+1) → ℝ) : Fin (n+1) → ℝ := Fin.cons (x 0) (F (Fin.tail x))

theorem cons_eq_zero {a : ℝ} {v : Fin n → ℝ} : (Fin.cons a v : Fin (n+1) → ℝ) = 0 ↔ a = 0 ∧ v = 0 := by
  constructor
  · intro h
    refine ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
  · rintro ⟨rfl, rfl⟩; ext i; refine Fin.cases rfl (fun _ => rfl) i

theorem continuous_cons {X : Type*} [TopologicalSpace X] {a : X → ℝ} {v : X → Fin n → ℝ} (ha : Continuous a) (hv : Continuous v) :
    Continuous fun x => (Fin.cons (a x) (v x) : Fin (n+1) → ℝ) :=
  continuous_pi fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop

theorem continuous_tail : Continuous (Fin.tail : (Fin (n+1) → ℝ) → Fin n → ℝ) := by unfold Fin.tail; fun_prop

theorem eq_zero_of_tail {x : Fin (n+1) → ℝ} (h0 : x 0 = 0) (h : Fin.tail x = 0) : x = 0 := by
  rw [← Fin.cons_self_tail x, h0, h, cons_eq_zero]; exact ⟨rfl, rfl⟩

theorem Hmt.sus {F G : (Fin m → ℝ) → (Fin n → ℝ)} (h : Hmt F G) : Hmt (Sus F) (Sus G) := by
  obtain ⟨H, hc, hz, h0, h1⟩ := h
  refine ⟨fun p => Fin.cons (p.2 0) (H (p.1, Fin.tail p.2)), continuous_cons (by fun_prop)
    (hc.comp (continuous_fst.prodMk (continuous_tail.comp continuous_snd))), fun t x h => ?_, fun x => by simp [Sus, h0], fun x => by simp [Sus, h1]⟩
  have := cons_eq_zero.1 h
  exact eq_zero_of_tail this.1 (hz _ _ this.2)
end Top
end Oka

end PT1

section PT2

open scoped Topology
open Set Filter Metric Module

namespace Oka

section Weier
variable {m n : ℕ}

noncomputable def smAlg (K : Set (Fin m → ℝ)) : Subalgebra ℝ C(K, ℝ) where
  carrier := {g | ∃ p : (Fin m → ℝ) → ℝ, ContDiff ℝ 2 p ∧ ∀ x : K, p x = g x}
  mul_mem' := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    exact ⟨fun z => p z * q z, hp.mul hq, fun x => by simp [hpa, hqb]⟩
  add_mem' := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    exact ⟨fun z => p z + q z, hp.add hq, fun x => by simp [hpa, hqb]⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => by simp⟩

theorem weierR {K : Set (Fin m → ℝ)} (hK : IsCompact K) {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) : ∃ G : (Fin m → ℝ) → (Fin n → ℝ), ContDiff ℝ 2 G ∧ ∀ x ∈ K, ‖G x - f x‖ ≤ ε := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hsep : (smAlg K).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, (x : Fin m → ℝ) i ≠ (y : Fin m → ℝ) i := by
      by_contra h; push_neg at h; exact hxy (Subtype.ext (funext h))
    exact ⟨fun x : K => (x : Fin m → ℝ) i, ⟨⟨fun x : K => (x : Fin m → ℝ) i, (continuous_apply i).comp continuous_subtype_val⟩,
      ⟨fun z => z i, by fun_prop, fun x => rfl⟩, rfl⟩, hi⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints (smAlg K) hsep
  have key : ∀ i, ∃ p : (Fin m → ℝ) → ℝ, ContDiff ℝ 2 p ∧ ∀ x : K, |p x - f x i| ≤ ε := by
    intro i
    let g : C(K, ℝ) := ⟨fun x => f x i, (continuous_apply i).comp (continuousOn_iff_continuous_restrict.1 hf)⟩
    have hg : g ∈ closure (smAlg K : Set C(K, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe, htop]; trivial
    obtain ⟨g', ⟨p, hp, hpg⟩, hd⟩ := Metric.mem_closure_iff.1 hg ε hε
    refine ⟨p, hp, fun x => ?_⟩
    rw [hpg, ← Real.dist_eq, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := g) x).trans hd.le
  choose p hp hpf using key
  exact ⟨fun x i => p i x, contDiff_pi.2 hp, fun x hx => (pi_norm_le_iff_of_nonneg hε.le).2 fun i => hpf i ⟨x, hx⟩⟩
end Weier

section Gen
variable {m : ℕ}

theorem contDiff_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {a : E → ℝ} {v : E → Fin k → ℝ} {r : WithTop ℕ∞}
    (ha : ContDiff ℝ r a) (hv : ContDiff ℝ r v) : ContDiff ℝ r fun x => (Fin.cons (a x) (v x) : Fin (k+1) → ℝ) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using contDiff_pi.1 hv j

abbrev GW (m : ℕ) := Fin (m+1) → ℝ
abbrev GV (m : ℕ) := (Fin m → ℝ) × ℝ × ℝ × ℝ

/-- general position -/
theorem generic (hm : 2 ≤ m) {F : (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ)} (hF : ContDiffOn ℝ 1 F {0}ᶜ) (p q : Fin (m+1) → ℝ) :
    ∃ a b : Fin (m+1) → ℝ, 0 < a 0 ∧ b 0 < 0 ∧
      (∀ θ : Fin m → ℝ, θ ≠ 0 → ∀ h h' r : ℝ, F (Fin.cons h θ) = a → r • F (Fin.cons h' θ) ≠ b) ∧
      (∀ r : ℝ, r • p ≠ a ∧ r • q ≠ a ∧ r • p ≠ b ∧ r • q ≠ b) := by
  set s : Bool → ℝ := fun c => if c then 1 else -1 with hs
  set D : Fin m × Bool → Set (GV m) := fun c => {x | 0 < s c.2 * x.1 c.1} with hD
  set Φ : GV m → GW m × GW m := fun x => (F (Fin.cons x.2.1 x.1), x.2.2.2 • F (Fin.cons x.2.2.1 x.1)) with hΦ
  have hDn : ∀ c, ∀ x ∈ D c, x.1 ≠ 0 := by
    intro c x hx h
    simp only [hD, mem_setOf_eq, h, Pi.zero_apply, mul_zero, lt_irrefl] at hx
  have hΦd : ∀ c, ContDiffOn ℝ 1 Φ (D c) := by
    intro c
    have h1 : ContDiffOn ℝ 1 (fun x : GV m => F (Fin.cons x.2.1 x.1)) (D c) :=
      hF.comp (contDiff_cons (by fun_prop) (by fun_prop)).contDiffOn fun x hx h => hDn c x hx (cons_eq_zero.1 h).2
    have h2 : ContDiffOn ℝ 1 (fun x : GV m => F (Fin.cons x.2.2.1 x.1)) (D c) :=
      hF.comp (contDiff_cons (by fun_prop) (by fun_prop)).contDiffOn fun x hx h => hDn c x hx (cons_eq_zero.1 h).2
    exact h1.prodMk ((by fun_prop : ContDiff ℝ 1 fun x : GV m => x.2.2.2).contDiffOn.smul h2)
  have hDc : ∀ c, Convex ℝ (D c) := by
    intro c
    have : D c = (fun x : GV m => s c.2 * x.1 c.1) ⁻¹' Ioi 0 := rfl
    rw [this]
    exact (convex_Ioi (0:ℝ)).is_linear_preimage ⟨fun x y => mul_add _ _ _, fun r x => mul_left_comm _ _ _⟩
  have hfV : finrank ℝ (GV m) = m + 3 := by simp [GV]
  have hfW : finrank ℝ (GW m × GW m) = 2 * m + 2 := by simp [GW]; ring
  have hfU : finrank ℝ (ℝ × GW m) = m + 2 := by simp [GW]; ring
  have d1 : dimH (⋃ c, Φ '' D c) ≤ ((m + 3 : ℕ) : ENNReal) := by
    rw [dimH_iUnion]
    refine iSup_le fun c => ((hΦd c).dimH_image_le (hDc c) subset_rfl).trans ?_
    rw [← hfV, ← Real.dimH_univ_eq_finrank (GV m)]
    exact dimH_mono (subset_univ _)
  have d2 : ∀ u : GW m, dimH (range fun x : ℝ × GW m => ((x.1 • u, x.2) : GW m × GW m)) ≤ ((m + 2 : ℕ) : ENNReal) := fun u => by
    rw [← hfU]; exact ContDiff.dimH_range_le (by fun_prop)
  have d3 : ∀ u : GW m, dimH (range fun x : ℝ × GW m => ((x.2, x.1 • u) : GW m × GW m)) ≤ ((m + 2 : ℕ) : ENNReal) := fun u => by
    rw [← hfU]; exact ContDiff.dimH_range_le (by fun_prop)
  have hlt : ∀ j : ℕ, j ≤ m + 3 → ((j : ℕ) : ENNReal) < finrank ℝ (GW m × GW m) := fun j hj => by
    rw [hfW]; exact Nat.cast_lt.2 (by omega)
  have hd := dense_compl_of_dimH_lt_finrank (E := GW m × GW m) (s := (⋃ c, Φ '' D c) ∪
    ((range (fun x : ℝ × GW m => ((x.1 • p, x.2) : GW m × GW m)) ∪ range fun x : ℝ × GW m => ((x.1 • q, x.2) : GW m × GW m)) ∪
     (range (fun x : ℝ × GW m => ((x.2, x.1 • p) : GW m × GW m)) ∪ range fun x : ℝ × GW m => ((x.2, x.1 • q) : GW m × GW m)))) (by
    simp only [dimH_union, max_lt_iff]
    exact ⟨d1.trans_lt (hlt _ le_rfl), ⟨(d2 _).trans_lt (hlt _ (by omega)), (d2 _).trans_lt (hlt _ (by omega))⟩,
      (d3 _).trans_lt (hlt _ (by omega)), (d3 _).trans_lt (hlt _ (by omega))⟩)
  have hUo : IsOpen {x : GW m × GW m | 0 < x.1 0 ∧ x.2 0 < 0} :=
    (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply 0).comp continuous_snd) continuous_const)
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hd.inter_open_nonempty _ hUo ⟨(fun _ => 1, fun _ => -1), by norm_num, by norm_num⟩
  simp only [mem_compl_iff, mem_union, not_or, mem_range, not_exists, mem_iUnion, Prod.forall, Prod.mk.injEq] at hab
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := hab
  refine ⟨a, b, ha, hb, fun θ hθ h h' r e1 e2 => ?_, fun r => ⟨fun e => h2 r b ⟨e, rfl⟩, fun e => h3 r b ⟨e, rfl⟩,
    fun e => h4 r a ⟨rfl, e⟩, fun e => h5 r a ⟨rfl, e⟩⟩⟩
  obtain ⟨i, hi⟩ : ∃ i, θ i ≠ 0 := by by_contra hc; push_neg at hc; exact hθ (funext hc)
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact h1 i false ⟨(θ, h, h', r), by simp [hD, hs, hi], by simp [hΦ, e1, e2]⟩
  · exact h1 i true ⟨(θ, h, h', r), by simp [hD, hs, hi], by simp [hΦ, e1, e2]⟩
end Gen
end Oka

end PT2

section PT3

open scoped Topology
open Set Filter Metric Module

namespace Oka

section Desus
variable {m n : ℕ}

theorem norm_lower {F : (Fin m → ℝ) → (Fin n → ℝ)} (hF : ContinuousOn F (ES m)) (h0 : ∀ x ∈ ES m, F x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ ES m, c ≤ ‖F x‖ := by
  have h1 := ((isCompact_ES m).image_of_continuousOn hF).isClosed.isOpen_compl
  obtain ⟨c, hc, hb⟩ := Metric.isOpen_iff.1 h1 0 (by rintro ⟨x, hx, h⟩; exact h0 x hx h)
  refine ⟨c, hc, fun x hx => ?_⟩
  by_contra h; push_neg at h
  exact hb (mem_ball_zero_iff.2 h) ⟨x, hx, rfl⟩

theorem Hmt.near {F G : (Fin m → ℝ) → (Fin n → ℝ)} (hF : Kn F) (hG : Kn G) (h : ∀ u ∈ ES m, ‖G u - F u‖ < ‖F u‖) : Hmt F G := by
  refine Hmt.lin hF.c hG.c fun t h0 h1 x hx => ?_
  by_contra hx0
  have hu := un_mem hx0
  rw [hF.eq x, hG.eq x, smul_comm, smul_comm t, ← smul_add] at hx
  have h2 := (smul_eq_zero.1 hx).resolve_left (eu_pos hx0).ne'
  have h3 : F (un x) = -(t • (G (un x) - F (un x))) := by
    rw [eq_neg_iff_add_eq_zero, ← h2]; module
  have h4 := h _ hu
  have h5 : ‖F (un x)‖ ≤ 1 * ‖G (un x) - F (un x)‖ := by
    conv_lhs => rw [h3]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  linarith

theorem cons_smul (r a : ℝ) (v : Fin m → ℝ) : r • (Fin.cons a v : Fin (m+1) → ℝ) = Fin.cons (r * a) (r • v) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem smul_eq_cons (r : ℝ) (w : Fin (m+1) → ℝ) : r • w = Fin.cons (r * w 0) (r • Fin.tail w) := by
  rw [← cons_smul, Fin.cons_self_tail]
theorem tail_smul (r : ℝ) (x : Fin (m+1) → ℝ) : Fin.tail (r • x) = r • Fin.tail x := rfl

/-- smooth homogeneous approximation -/
theorem smooth_approx {F : (Fin m → ℝ) → (Fin n → ℝ)} (hF : Kn F) :
    ∃ G : (Fin m → ℝ) → (Fin n → ℝ), Kn G ∧ ContDiffOn ℝ 1 G {0}ᶜ ∧ Hmt F G := by
  obtain ⟨c, hc, hcF⟩ := norm_lower hF.c.continuousOn fun x hx h => ES_ne hx (hF.z x h)
  obtain ⟨P, hP, hPF⟩ := weierR (isCompact_ES m) hF.c.continuousOn (half_pos hc)
  have hP0 : ∀ x ∈ ES m, P x ≠ 0 := fun x hx h => by
    have h1 := hPF x hx; have h2 := hcF x hx
    rw [h, zero_sub, norm_neg] at h1; linarith
  have hK := Kn_cone hP.continuous.continuousOn hP0
  refine ⟨_, hK, fun x hx => ?_, Hmt.near hF hK fun u hu => ?_⟩
  · have h1 : ContDiffAt ℝ 1 eu x := eu_contDiffAt hx
    have h2 : ContDiffAt ℝ 1 un x := (h1.inv (eu_pos hx).ne').smul contDiffAt_id
    exact (h1.smul ((hP.of_le one_le_two).contDiffAt.comp x h2)).contDiffWithinAt
  · simp only [un_of_mem hu, show eu u = 1 from hu, one_smul]
    have h1 := hPF u hu; have h2 := hcF u hu
    linarith

/-- separating homogeneous function -/
theorem sep_fun {P P' : Set (Fin (m+1) → ℝ)} (hP : IsCompact P) (hP' : IsCompact P') (h0 : ∀ x ∈ P, Fin.tail x ≠ 0)
    (h0' : ∀ x ∈ P', Fin.tail x ≠ 0) (hd : ∀ x ∈ P, ∀ y ∈ P', un (Fin.tail x) ≠ un (Fin.tail y)) :
    ∃ Φ : (Fin m → ℝ) → ℝ, Continuous Φ ∧ (∀ r : ℝ, 0 ≤ r → ∀ θ, Φ (r • θ) = r * Φ θ) ∧
      (∀ x ∈ P, 0 < x 0 + Φ (Fin.tail x)) ∧ ∀ x ∈ P', x 0 + Φ (Fin.tail x) < 0 := by
  have hc : ∀ Q : Set (Fin (m+1) → ℝ), (∀ x ∈ Q, Fin.tail x ≠ 0) → ContinuousOn (fun x => un (Fin.tail x)) Q := fun Q hQ =>
    un_continuousOn.comp continuous_tail.continuousOn fun x hx => hQ x hx
  have hC := hP.image_of_continuousOn (hc P h0)
  have hC' := hP'.image_of_continuousOn (hc P' h0')
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_continuous_zero_one_of_isClosed hC'.isClosed hC.isClosed (by
    rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, h⟩; exact hd x hx y hy h)
  have hq : ContinuousOn (fun x : Fin (m+1) → ℝ => x 0 / eu (Fin.tail x)) (P ∪ P') :=
    (continuous_apply 0).continuousOn.div (continuous_eu.comp continuous_tail).continuousOn
      (by rintro x (hx | hx); exacts [(eu_pos (h0 x hx)).ne', (eu_pos (h0' x hx)).ne'])
  obtain ⟨L, hL⟩ := (hP.union hP').exists_bound_of_continuousOn hq
  have hb : ∀ x ∈ P ∪ P', |x 0| < (|L| + 1) * eu (Fin.tail x) := by
    intro x hx
    have he : 0 < eu (Fin.tail x) := by rcases hx with hx | hx; exacts [eu_pos (h0 x hx), eu_pos (h0' x hx)]
    have h1 := hL x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos he, div_le_iff₀ he] at h1
    nlinarith [le_abs_self L]
  have hun : ∀ r : ℝ, 0 ≤ r → ∀ θ : Fin m → ℝ, eu (r • θ) • ((|L|+1) * (2 * ψ (un (r • θ)) - 1)) = r * eu θ • ((|L|+1) * (2 * ψ (un θ) - 1)) := by
    intro r hr θ
    rcases hr.eq_or_lt with rfl | hr
    · simp [eu_zero]
    · rw [un_smul hr, eu_smul hr.le]; simp only [smul_eq_mul]; ring
  refine ⟨fun θ => eu θ • ((|L|+1) * (2 * ψ (un θ) - 1)), cone_cont' (g := fun u => (|L|+1) * (2 * ψ u - 1)) (by fun_prop), hun, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : ψ (un (Fin.tail x)) = 1 := hψ1 ⟨x, hx, rfl⟩
    have h2 := abs_lt.1 (hb x (Or.inl hx))
    simp only [h1, smul_eq_mul]; linarith [h2.1]
  · have h1 : ψ (un (Fin.tail x)) = 0 := hψ0 ⟨x, hx, rfl⟩
    have h2 := abs_lt.1 (hb x (Or.inr hx))
    simp only [h1, smul_eq_mul]; linarith [h2.2]

/-- the case when the preimages of the poles are separated by a graph -/
theorem desus_aux {A : (Fin (m+1) → ℝ) → (Fin m → ℝ)} {B : (Fin (m+1) → ℝ) → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hAh : ∀ r : ℝ, 0 ≤ r → ∀ x, A (r • x) = r • A x) {Φ : (Fin m → ℝ) → ℝ} (hΦ : Continuous Φ)
    (hΦh : ∀ r : ℝ, 0 ≤ r → ∀ θ, Φ (r • θ) = r * Φ θ)
    (hs : ∀ x, x ≠ 0 → A x = 0 → (0 < B x ∧ 0 < x 0 + Φ (Fin.tail x)) ∨ (B x < 0 ∧ x 0 + Φ (Fin.tail x) < 0)) :
    ∃ F' : (Fin m → ℝ) → (Fin m → ℝ), Kn F' ∧ Hmt (fun x => Fin.cons (B x) (A x)) (Sus F') := by
  have hΦ0 : Φ 0 = 0 := by simpa using hΦh 0 le_rfl 0
  have hz : ∀ x, A x = 0 → x 0 + Φ (Fin.tail x) = 0 → x = 0 := fun x h1 h2 => by
    by_contra h
    rcases hs x h h1 with h | h <;> linarith [h.2]
  have ht := continuous_tail (n := m)
  have hF'c : Continuous fun θ : Fin m → ℝ => A (Fin.cons (-Φ θ) θ) := hA.comp (continuous_cons hΦ.neg continuous_id)
  refine ⟨fun θ => A (Fin.cons (-Φ θ) θ), ⟨hF'c, fun θ hθ => ?_, fun r hr θ => ?_⟩, ?_⟩
  · exact (cons_eq_zero.1 (hz _ hθ (by simp))).2
  · rw [hΦh r hr, ← hAh r hr, cons_smul, mul_neg]
  refine Hmt.trans (G := fun x => Fin.cons (x 0 + Φ (Fin.tail x)) (A x)) ?_ (Hmt.trans
    (G := fun x => Fin.cons (x 0 + Φ (Fin.tail x)) (A (Fin.cons (-Φ (Fin.tail x)) (Fin.tail x)))) ?_ ?_)
  · refine Hmt.mk' (fun p => Fin.cons ((1 - p.1) * B p.2 + p.1 * (p.2 0 + Φ (Fin.tail p.2))) (A p.2))
      (continuous_cons (by fun_prop) (by fun_prop)) (fun t h0 h1 x hx => ?_) (by simp) (by simp)
    by_contra h
    obtain ⟨h2, h3⟩ := cons_eq_zero.1 hx
    simp only at h2 h3
    rcases hs x h h3 with ⟨a, b⟩ | ⟨a, b⟩
    · rcases h0.eq_or_lt with rfl | h0
      · simp at h2; linarith
      · nlinarith [mul_pos h0 b, mul_nonneg (sub_nonneg.2 h1) a.le]
    · rcases h0.eq_or_lt with rfl | h0
      · simp at h2; linarith
      · nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.2 h0) b, mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 a).le]
  · refine ⟨fun p => Fin.cons (p.2 0 + Φ (Fin.tail p.2)) (A (Fin.cons ((1 - p.1) * p.2 0 - p.1 * Φ (Fin.tail p.2)) (Fin.tail p.2))),
      continuous_cons (by fun_prop) (hA.comp (continuous_cons (by fun_prop) (by fun_prop))), fun t x hx => ?_, fun x => ?_, fun x => ?_⟩
    · obtain ⟨h2, h3⟩ := cons_eq_zero.1 hx
      simp only at h2 h3
      have h4 : (1 - t) * x 0 - t * Φ (Fin.tail x) = x 0 := by linear_combination (-t) * h2
      rw [h4, Fin.cons_self_tail] at h3
      exact hz x h3 h2
    · simp [Fin.cons_self_tail]
    · simp
  · refine ⟨fun p => Fin.cons (p.2 0 + (1 - p.1) * Φ (Fin.tail p.2)) (A (Fin.cons (-Φ (Fin.tail p.2)) (Fin.tail p.2))),
      continuous_cons (by fun_prop) (hF'c.comp (ht.comp continuous_snd)), fun t x hx => ?_, fun x => by simp, fun x => by simp [Sus]⟩
    obtain ⟨h2, h3⟩ := cons_eq_zero.1 hx
    simp only at h2 h3
    have h4 := (cons_eq_zero.1 (hz _ h3 (by simp))).2
    rw [h4, hΦ0] at h2
    exact eq_zero_of_tail (by simpa using h2) h4

/-- every map of spheres is homotopic to a suspension -/
theorem desus (hm : 2 ≤ m) {F : (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ)} (hF : Kn F) :
    ∃ F' : (Fin m → ℝ) → (Fin m → ℝ), Kn F' ∧ Hmt F (Sus F') := by
  obtain ⟨G, hG, hGd, hFG⟩ := smooth_approx hF
  obtain ⟨a, b, ha, hb, h1, h2⟩ := generic hm hGd (G (Fin.cons 1 0)) (G (Fin.cons (-1) 0))
  set B : (Fin (m+1) → ℝ) → ℝ := fun x => G x 0 with hBd
  set u : Fin m → ℝ := (a 0)⁻¹ • Fin.tail a with hu
  set v : Fin m → ℝ := (-b 0)⁻¹ • Fin.tail b with hv
  set S : (Fin (m+1) → ℝ) → (Fin m → ℝ) := fun x => max (B x) 0 • u + max (-B x) 0 • v with hSd
  set A : (Fin (m+1) → ℝ) → (Fin m → ℝ) := fun x => Fin.tail (G x) - S x with hAd
  have hGc := hG.c
  have hBc : Continuous B := (continuous_apply 0).comp hGc
  have hSc : Continuous S := by fun_prop
  have hTc : Continuous fun x => Fin.tail (G x) := continuous_tail.comp hGc
  have hAc : Continuous A := hTc.sub hSc
  have hBh : ∀ r : ℝ, 0 ≤ r → ∀ x, B (r • x) = r * B x := fun r hr x => by simp [hBd, hG.h r hr]
  have hAh : ∀ r : ℝ, 0 ≤ r → ∀ x, A (r • x) = r • A x := fun r hr x => by
    simp only [hAd, hSd, hBh r hr, hG.h r hr, tail_smul, smul_sub, smul_add, smul_smul]
    rw [mul_max_of_nonneg _ _ hr, mul_max_of_nonneg _ _ hr, mul_zero, mul_neg]
  have e0 : ∀ x : Fin (m+1) → ℝ, x ≠ 0 → Fin.tail x = 0 → ∃ r : ℝ, 0 < r ∧ (G x = r • G (Fin.cons 1 0) ∨ G x = r • G (Fin.cons (-1) 0)) := by
    intro x hx ht
    have hx0 : x 0 ≠ 0 := fun h => hx (eq_zero_of_tail h ht)
    refine ⟨|x 0|, abs_pos.2 hx0, ?_⟩
    rw [← hG.h _ (abs_nonneg _), ← hG.h _ (abs_nonneg _), cons_smul, cons_smul, smul_zero]
    rcases lt_or_gt_of_ne hx0 with h | h
    · right; rw [abs_of_neg h]; conv_lhs => rw [← Fin.cons_self_tail x, ht]
      simp
    · left; rw [abs_of_pos h]; conv_lhs => rw [← Fin.cons_self_tail x, ht]
      simp
  have hpos : ∀ x, A x = 0 → 0 < B x → G x = (B x / a 0) • a := by
    intro x hA hB
    have h3 : Fin.tail (G x) = B x • u := by
      have := sub_eq_zero.1 hA
      rw [this, hSd]; simp only [max_eq_left hB.le, max_eq_right (neg_nonpos.2 hB.le), zero_smul, add_zero]
    rw [← Fin.cons_self_tail (G x), h3, smul_eq_cons _ a]
    rw [div_mul_cancel₀ _ ha.ne', hu, smul_smul, div_eq_mul_inv]
  have hneg : ∀ x, A x = 0 → B x < 0 → G x = (B x / b 0) • b := by
    intro x hA hB
    have h3 : Fin.tail (G x) = -B x • v := by
      have := sub_eq_zero.1 hA
      rw [this, hSd]; simp only [max_eq_left (neg_pos.2 hB).le, max_eq_right hB.le, zero_smul, zero_add]
    rw [← Fin.cons_self_tail (G x), h3, smul_eq_cons _ b]
    rw [div_mul_cancel₀ _ hb.ne, hv, smul_smul, div_eq_mul_inv, inv_neg, neg_mul_neg]
  have hB0 : ∀ x, x ≠ 0 → A x = 0 → B x ≠ 0 := by
    intro x hx hA hB
    have h3 : Fin.tail (G x) = 0 := by
      have := sub_eq_zero.1 hA
      rw [this, hSd]; simp [hB]
    exact hx (hG.z x (eq_zero_of_tail hB h3))
  have hS := isCompact_ES (m+1)
  have hAcl : IsClosed {x | A x = 0} := isClosed_eq hAc continuous_const
  set P : Set (Fin (m+1) → ℝ) := ES (m+1) ∩ ({x | A x = 0} ∩ {x | 0 ≤ B x}) with hP
  set P' : Set (Fin (m+1) → ℝ) := ES (m+1) ∩ ({x | A x = 0} ∩ {x | B x ≤ 0}) with hP'
  have hPB : ∀ x ∈ P, 0 < B x := fun x hx => lt_of_le_of_ne hx.2.2 (hB0 x (ES_ne hx.1) hx.2.1).symm
  have hPB' : ∀ x ∈ P', B x < 0 := fun x hx => lt_of_le_of_ne hx.2.2 (hB0 x (ES_ne hx.1) hx.2.1)
  have hPt : ∀ x ∈ P, Fin.tail x ≠ 0 := by
    intro x hx ht
    obtain ⟨r, hr, h⟩ := e0 x (ES_ne hx.1) ht
    have h3 := hpos x hx.2.1 (hPB x hx)
    have h4 : 0 < B x / a 0 := div_pos (hPB x hx) ha
    have h5 : ∀ w, G x = r • w → ((B x / a 0)⁻¹ * r) • w = a := fun w hw => by
      rw [← smul_smul, ← hw, h3, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
    rcases h with h | h
    · exact (h2 _).1 (h5 _ h)
    · exact (h2 _).2.1 (h5 _ h)
  have hPt' : ∀ x ∈ P', Fin.tail x ≠ 0 := by
    intro x hx ht
    obtain ⟨r, hr, h⟩ := e0 x (ES_ne hx.1) ht
    have h3 := hneg x hx.2.1 (hPB' x hx)
    have h4 : 0 < B x / b 0 := div_pos_of_neg_of_neg (hPB' x hx) hb
    have h5 : ∀ w, G x = r • w → ((B x / b 0)⁻¹ * r) • w = b := fun w hw => by
      rw [← smul_smul, ← hw, h3, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
    rcases h with h | h
    · exact (h2 _).2.2.1 (h5 _ h)
    · exact (h2 _).2.2.2 (h5 _ h)
  obtain ⟨Φ, hΦ, hΦh, hΦ1, hΦ2⟩ := sep_fun (hS.inter_right (hAcl.inter (isClosed_le continuous_const hBc)))
    (hS.inter_right (hAcl.inter (isClosed_le hBc continuous_const))) hPt hPt' (by
    intro x hx y hy hxy
    have hs : 0 < B x / a 0 := div_pos (hPB x hx) ha
    have hs' : 0 < B y / b 0 := div_pos_of_neg_of_neg (hPB' y hy) hb
    have ex := eu_pos (hPt x hx)
    have ey := eu_pos (hPt' y hy)
    set s := B x / a 0
    set s' := B y / b 0
    set μ := s⁻¹ * (eu (Fin.tail x) / eu (Fin.tail y)) with hμ
    have hμ0 : 0 < μ := by positivity
    have t1 : Fin.tail y = (eu (Fin.tail y) / eu (Fin.tail x)) • Fin.tail x := by
      conv_lhs => rw [← eu_un (Fin.tail y), ← hxy, un, smul_smul]
      rfl
    have t2 : μ • y = Fin.cons (μ * y 0) (s⁻¹ • Fin.tail x) := by
      conv_lhs => rw [← Fin.cons_self_tail y, cons_smul, t1, smul_smul]
      congr 2; rw [hμ]; field_simp
    have t3 : s⁻¹ • x = Fin.cons (s⁻¹ * x 0) (s⁻¹ • Fin.tail x) := by
      conv_lhs => rw [← Fin.cons_self_tail x, cons_smul]
    refine h1 (s⁻¹ • Fin.tail x) (smul_ne_zero (inv_ne_zero hs.ne') (hPt x hx)) (s⁻¹ * x 0) (μ * y 0) ((μ * s')⁻¹) ?_ ?_
    · rw [← t3, hG.h _ (by positivity), hpos x hx.2.1 (hPB x hx), smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    · rw [← t2, hG.h _ hμ0.le, hneg y hy.2.1 (hPB' y hy), smul_smul, smul_smul, mul_assoc,
        inv_mul_cancel₀ (by positivity), one_smul])
  obtain ⟨F', hF', hh⟩ := desus_aux hAc hBc hAh hΦ hΦh (by
    intro x hx hA
    have hu := un_mem hx
    have he := eu_pos hx
    have e1 : B x = eu x * B (un x) := by rw [← hBh _ he.le, eu_un]
    have e2 : x 0 + Φ (Fin.tail x) = eu x * ((un x) 0 + Φ (Fin.tail (un x))) := by
      rw [mul_add, ← hΦh _ he.le, ← tail_smul, eu_un]
      congr 1
      conv_lhs => rw [← eu_un x]
      simp
    have e3 : A (un x) = 0 := by
      have : eu x • A (un x) = 0 := by rw [← hAh _ he.le, eu_un, hA]
      exact (smul_eq_zero.1 this).resolve_left he.ne'
    rw [e1, e2]
    rcases lt_or_gt_of_ne (hB0 _ (ES_ne hu) e3) with h | h
    · exact Or.inr ⟨mul_neg_of_pos_of_neg he h, mul_neg_of_pos_of_neg he (hΦ2 _ ⟨hu, e3, h.le⟩)⟩
    · exact Or.inl ⟨mul_pos he h, mul_pos he (hΦ1 _ ⟨hu, e3, h.le⟩)⟩)
  refine ⟨F', hF', hFG.trans (Hmt.trans ?_ hh)⟩
  refine ⟨fun p => Fin.cons (B p.2) (Fin.tail (G p.2) - p.1 • S p.2), continuous_cons (by fun_prop)
    ((hTc.comp continuous_snd).sub (continuous_fst.smul (hSc.comp continuous_snd))), fun t x hx => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨h3, h4⟩ := cons_eq_zero.1 hx
    simp only at h3 h4
    have h5 : S x = 0 := by simp [hSd, h3]
    rw [h5, smul_zero, sub_zero] at h4
    exact hG.z x (eq_zero_of_tail h3 h4)
  · simp only [zero_smul, sub_zero]; exact Fin.cons_self_tail _
  · simp only [one_smul]; rfl
end Desus
end Oka

end PT3

section PT4

open scoped Topology
open Set Filter Metric

namespace Oka


section Circ

noncomputable def toC (x : Fin 2 → ℝ) : ℂ := ⟨x 0, x 1⟩
noncomputable def ofC (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]
theorem ofC_toC (x : Fin 2 → ℝ) : ofC (toC x) = x := by ext i; fin_cases i <;> rfl
theorem toC_ofC (z : ℂ) : toC (ofC z) = z := rfl
theorem toC_smul (r : ℝ) (x : Fin 2 → ℝ) : toC (r • x) = r * toC x := by
  apply Complex.ext <;> simp [toC]
theorem ofC_smul (r : ℝ) (z : ℂ) : ofC (r * z) = r • ofC z := by ext i; fin_cases i <;> simp [ofC]
theorem continuous_toC : Continuous toC := by
  have : toC = fun x : Fin 2 → ℝ => (x 0 : ℂ) + x 1 * Complex.I := by
    ext x; exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]; fun_prop
theorem continuous_ofC : Continuous ofC := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im
theorem ofC_eq_zero {z : ℂ} : ofC z = 0 ↔ z = 0 := by
  constructor
  · intro h; rw [← toC_ofC z, h]; rfl
  · rintro rfl; ext i; fin_cases i <;> rfl
theorem toC_eq_zero {x : Fin 2 → ℝ} : toC x = 0 ↔ x = 0 := by rw [← ofC_eq_zero, ofC_toC]
theorem norm_toC (x : Fin 2 → ℝ) : ‖toC x‖ = eu x := by
  rw [eu, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_two]; rfl

/-- identity or conjugation -/
noncomputable def cv (c : Bool) (z : ℂ) : ℂ := if c then (starRingEnd ℂ) z else z
theorem continuous_cv (c : Bool) : Continuous (cv c) := by
  cases c
  · exact continuous_id
  · exact Complex.continuous_conj
theorem cv_real (c : Bool) (r : ℝ) (z : ℂ) : cv c (r * z) = r * cv c z := by cases c <;> simp [cv]
theorem cv_eq_zero {c : Bool} {z : ℂ} : cv c z = 0 ↔ z = 0 := by cases c <;> simp [cv]

/-- the planar power maps -/
noncomputable def pw (c : Bool) (k : ℕ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ofC (cv c (toC x) ^ k)

theorem continuous_pw (c : Bool) (k : ℕ) : Continuous (pw c k) :=
  continuous_ofC.comp (((continuous_cv c).comp continuous_toC).pow k)

theorem pw_zero {c : Bool} {k : ℕ} (x : Fin 2 → ℝ) (h : pw c k x = 0) : x = 0 := by
  rw [pw, ofC_eq_zero] at h
  exact toC_eq_zero.1 (cv_eq_zero.1 (by by_contra h'; exact pow_ne_zero k h' h))

theorem toC_inj {x y : Fin 2 → ℝ} (h : toC x = toC y) : x = y := by rw [← ofC_toC x, h, ofC_toC]

theorem circ_log {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hF : Kn F) :
    ∃ (c : Bool) (k : ℕ) (m : (Fin 2 → ℝ) → ℂ), ContinuousOn m (ES 2) ∧
      ∀ x ∈ ES 2, toC (F x) = Complex.exp (m x) * cv c (toC x) ^ k := by
  have hE : ∀ s : ℝ, toC ![Real.cos s, Real.sin s] = Complex.exp (s * Complex.I) := fun s => by
    rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [toC, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  let q : C(unitInterval, ES 2) := ⟨fun s => ⟨![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)], by
      change eu _ = 1; rw [← norm_toC, hE, Complex.norm_exp_ofReal_mul_I]⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      fin_cases i <;> simp <;> fun_prop⟩
  have hq : ∀ s : unitInterval, toC (q s) = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := fun s => hE _
  have hF0 : ∀ x ∈ ES 2, toC (F x) ≠ 0 := fun x hx h => ES_ne hx (hF.z x (toC_eq_zero.1 h))
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun s => ⟨toC (F (q s)), hF0 _ (q s).2⟩,
    Continuous.subtype_mk (continuous_toC.comp (hF.c.comp (continuous_subtype_val.comp q.continuous))) _⟩
  obtain ⟨L, hL, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ (Complex.log (γ 0)) (by
    apply Subtype.ext; exact (Complex.exp_log (γ 0).2).symm)
  have hL' : ∀ s, Complex.exp (L s) = toC (F (q s)) := fun s => congrArg Subtype.val (congrFun hL s)
  have hq1 : q 1 = q 0 := by apply Subtype.ext; simp [q]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (L 1) = Complex.exp (L 0) by rw [hL', hL', hq1])
  let M : C(unitInterval, ℂ) := ⟨fun s => L s - n * (2 * Real.pi * Complex.I) * ((s : ℝ) : ℂ), by fun_prop⟩
  have hM1 : M 1 = M 0 := by simp [M, hn]
  have hqs : Function.Surjective q := by
    rintro ⟨x, hx⟩
    have hx1 : ‖toC x‖ = 1 := by rw [norm_toC]; exact hx
    set a := Complex.arg (toC x) / (2 * Real.pi) with ha
    refine ⟨⟨Int.fract a, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Subtype.ext (toC_inj ?_)⟩
    rw [hq]
    change _ = toC x
    have h1 : toC x = Complex.exp (Complex.arg (toC x) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (toC x), hx1, Complex.ofReal_one, one_mul]
    rw [h1, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-⌊a⌋, ?_⟩
    have h2 : (Int.fract a : ℝ) = a - ⌊a⌋ := rfl
    have h3 : Complex.arg (toC x) = 2 * Real.pi * a := by rw [ha]; field_simp
    simp only [h2]; rw [h3]; push_cast; ring
  have hquot : Topology.IsQuotientMap q := Topology.IsQuotientMap.of_surjective_continuous hqs q.continuous
  have hfac : Function.FactorsThrough M q := by
    intro s s' h
    have h1 : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) = Complex.exp ((2 * Real.pi * s' : ℝ) * Complex.I) := by
      rw [← hq, ← hq, h]
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : (s : ℝ) = s' + j := by
      have h3 := congrArg Complex.im hj
      simp at h3
      have hp := Real.pi_pos
      have : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * (s' + j) := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have b1 := s.2.1; have b2 := s.2.2; have b3 := s'.2.1; have b4 := s'.2.2
    have j1 : j ≤ 1 := by
      have : (j : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    have j2 : -1 ≤ j := by
      have : (-1 : ℝ) ≤ j := by linarith
      exact_mod_cast this
    have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl | rfl
    · have e1 : s = 0 := Subtype.ext (by push_cast at h2; change (s:ℝ) = 0; linarith)
      have e2 : s' = 1 := Subtype.ext (by push_cast at h2; change (s':ℝ) = 1; linarith)
      rw [e1, e2, hM1]
    · rw [show s = s' from Subtype.ext (by simpa using h2)]
    · have e1 : s = 1 := Subtype.ext (by push_cast at h2; change (s:ℝ) = 1; linarith)
      have e2 : s' = 0 := Subtype.ext (by push_cast at h2; change (s':ℝ) = 0; linarith)
      rw [e1, e2, hM1]
  classical
  let m0 : C(ES 2, ℂ) := hquot.lift M hfac
  have hm0 : ∀ s, m0 (q s) = M s := fun s => congrArg (fun f : C(unitInterval, ℂ) => f s) (hquot.lift_comp M hfac)
  let m : (Fin 2 → ℝ) → ℂ := fun x => if h : x ∈ ES 2 then m0 ⟨x, h⟩ else 0
  have hmc : ContinuousOn m (ES 2) := by
    rw [continuousOn_iff_continuous_restrict]
    refine m0.continuous.congr fun x => ?_
    simp [m, restrict, x.2]
  have hzp : ∀ x ∈ ES 2, toC (F x) = Complex.exp (m x) * toC x ^ n := by
    intro x hx
    obtain ⟨s, hs⟩ := hqs ⟨x, hx⟩
    have h1 : m x = M s := by rw [← hm0, hs]; simp [m, hx]
    have h2 : x = q s := by rw [hs]
    rw [h1, h2, ← hL', hq, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; simp only [M, ContinuousMap.coe_mk]; push_cast; ring
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact ⟨false, k, m, hmc, fun x hx => by rw [hzp x hx, zpow_natCast]; rfl⟩
  · refine ⟨true, k, m, hmc, fun x hx => ?_⟩
    have h1 : ‖toC x‖ = 1 := by rw [norm_toC]; exact hx
    rw [hzp x hx, zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_eq_conj h1]; rfl

/-- maps of the circle are homotopic to powers -/
theorem circ {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hF : Kn F) : ∃ (c : Bool) (k : ℕ), Hmt F (pw c k) := by
  obtain ⟨c, k, m, hm, h⟩ := circ_log hF
  have hcv : Continuous fun x : Fin 2 → ℝ => cv c (toC x) ^ k := ((continuous_cv c).comp continuous_toC).pow k
  have hw : ∀ x : Fin 2 → ℝ, x ≠ 0 → cv c (toC (un x)) ^ k ≠ 0 := fun x hx =>
    pow_ne_zero _ fun h => ES_ne (un_mem hx) (toC_eq_zero.1 (cv_eq_zero.1 h))
  refine ⟨c, k, Hmt.trans (G := fun x => eu x • ofC (cv c (toC (un x)) ^ k)) ?_ (Hmt.lin ?_ (continuous_pw c k) fun t h0 h1 x hx => ?_)⟩
  · refine ⟨fun p => eu p.2 • ofC (Complex.exp ((1 - p.1) * m (un p.2)) * cv c (toC (un p.2)) ^ k), ?_, fun t x hx => ?_, fun x => ?_, fun x => ?_⟩
    · refine cone_cont (P := ℝ) (g := fun p => ofC (Complex.exp ((1 - p.1) * m p.2) * cv c (toC p.2) ^ k)) ?_
      refine continuous_ofC.comp_continuousOn (ContinuousOn.mul (Complex.continuous_exp.comp_continuousOn
        (ContinuousOn.mul (by fun_prop) (hm.comp continuousOn_snd fun p hp => hp.2))) (hcv.comp continuous_snd).continuousOn)
    · by_contra hx0
      rcases smul_eq_zero.1 hx with h2 | h2
      · exact (eu_pos hx0).ne' h2
      · exact mul_ne_zero (Complex.exp_ne_zero _) (hw x hx0) (ofC_eq_zero.1 h2)
    · by_cases hx0 : x = 0
      · subst hx0; simp only [eu_zero, zero_smul]
        have := hF.h 0 le_rfl 0; simpa using this.symm
      · have e : ofC (Complex.exp (m (un x)) * cv c (toC (un x)) ^ k) = F (un x) := by
          rw [← h _ (un_mem hx0), ofC_toC]
        simp only [Complex.ofReal_zero, sub_zero, one_mul]
        rw [e, ← hF.eq]
    · simp
  · exact cone_cont' (g := fun u => ofC (cv c (toC u) ^ k)) (continuous_ofC.comp hcv).continuousOn
  · by_contra hx0
    have he := eu_pos hx0
    have e1 : pw c k x = eu x ^ k • ofC (cv c (toC (un x)) ^ k) := by
      conv_lhs => rw [← eu_un x]
      rw [pw, toC_smul, cv_real, mul_pow, ← Complex.ofReal_pow, ofC_smul]
    rw [e1, smul_smul, smul_smul, ← add_smul] at hx
    rcases smul_eq_zero.1 hx with h2 | h2
    · have hk : 0 < eu x ^ k := by positivity
      rcases h0.eq_or_lt with rfl | h0
      · simp at h2; exact he.ne' h2
      · nlinarith [mul_pos h0 hk, mul_nonneg (sub_nonneg.2 h1) he.le]
    · exact hw x hx0 (ofC_eq_zero.1 h2)
end Circ
end Oka

end PT4

section PT5

open scoped Topology
open Set Filter Metric

namespace Oka

/-- volume form -/
noncomputable def dV (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ) with
    cont := by
      change Continuous fun v : Fin n → Fin n → ℝ => Matrix.det (Matrix.of v)
      exact Continuous.matrix_det continuous_id }

theorem dV_apply (n : ℕ) (v : Fin n → Fin n → ℝ) : dV n v = Matrix.det (Matrix.of v) := rfl

/-- Jacobian -/
noncomputable def Jd {n : ℕ} (P : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  dV n (fun j => fderiv ℝ P x (Pi.single j 1))

theorem extDeriv_top {n : ℕ} (ω : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (y : Fin n → ℝ) :
    extDeriv ω y = 0 := by
  ext v
  have : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  exact (extDeriv ω y).toAlternatingMap.map_linearDependent v this

theorem deg_inv {n : ℕ} {Ψ : (Fin (n+1) → ℝ) → (Fin n → ℝ)} (hΨ : ContDiff ℝ 2 Ψ)
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hb : ∀ z : Fin (n+1) → ℝ, 0 ≤ z 0 → z 0 ≤ 1 → (∀ j : Fin n, |z j.succ| ≤ 1) →
      (∃ j : Fin n, |z j.succ| = 1) → χ (Ψ z) = 0) :
    ∫ x in Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => 1),
        χ (Ψ (Fin.cons 0 x)) * Jd (fun x => Ψ (Fin.cons 0 x)) x =
      ∫ x in Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => 1),
        χ (Ψ (Fin.cons 1 x)) * Jd (fun x => Ψ (Fin.cons 1 x)) x := by
  set e : Fin (n+1) → Fin (n+1) → ℝ := fun i => Pi.single i 1 with he
  set ω : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ := fun y => χ y • dV n with hω
  set η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
    fun x => (ω (Ψ x)).compContinuousLinearMap (fderiv ℝ Ψ x) with hη
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hωd : Differentiable ℝ ω := (hχ.differentiable (by norm_num)).smul_const _
  have hfd : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (by norm_num)
  have hηv : ∀ (v : Fin n → Fin (n+1) → ℝ) x,
      η x v = χ (Ψ x) * dV n (fun j => fderiv ℝ Ψ x (v j)) := by
    intro v x
    simp [hη, hω, Function.comp_def]
  have hηd : Differentiable ℝ η := by
    intro x
    exact DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
      ((hωd _).comp x (hΨd x)) ((hfd.differentiable (by norm_num)) x)
  have hη0 : ∀ x, extDeriv η x = 0 := by
    intro x
    rw [hη, extDeriv_pullback (r := 2) (hωd _) hΨ.contDiffAt (by simp), extDeriv_top]
    ext v; simp
  -- smooth components
  have hdet : ∀ v : Fin n → Fin (n+1) → ℝ, ContDiff ℝ 1 fun x => η x v := by
    intro v
    have : (fun x => η x v) = fun x => χ (Ψ x) * dV n (fun j => fderiv ℝ Ψ x (v j)) :=
      funext (hηv v)
    rw [this]
    refine (hχ.comp (hΨ.of_le (by norm_num))).mul ?_
    exact (dV n).toContinuousMultilinearMap.contDiff.comp
      (contDiff_pi.2 fun j => hfd.clm_apply contDiff_const)
  set f : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) :=
    fun x i => (-1:ℝ)^(i:ℕ) * η x (i.removeNth e) with hf
  have hfC : ContDiff ℝ 1 f := contDiff_pi.2 fun i => contDiff_const.mul (hdet _)
  have hfdiff : Differentiable ℝ f := hfC.differentiable (by norm_num)
  have hsum : ∀ x, ∑ i, fderiv ℝ f x (Pi.single i 1) i = 0 := by
    intro x
    have h1 := congrArg (fun a => a e) (hη0 x)
    simp only [extDeriv_apply (hηd x)] at h1
    rw [show (0 : (Fin (n+1) → ℝ) [⋀^Fin (n+1)]→L[ℝ] ℝ) e = 0 from rfl] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : fderiv ℝ f x (Pi.single i 1) i = fderiv ℝ (fun x => f x i) x (Pi.single i 1) := by
      rw [fderiv_apply (hfdiff x) i]; rfl
    rw [h2, hf]
    simp only
    rw [fderiv_const_mul ((hdet _).differentiable (by norm_num) x)]
    simp [he]
  set a : Fin (n+1) → ℝ := Fin.cons 0 fun _ => -1 with ha
  set b : Fin (n+1) → ℝ := Fin.cons 1 fun _ => 1 with hbd
  have hab : a ≤ b := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ha, hbd]
    · simp [ha, hbd]
  have key := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hab f
    (fderiv ℝ f) ∅ countable_empty hfC.continuous.continuousOn
    (fun x _ => (hfdiff x).hasFDerivAt) (by simp only [hsum]; exact MeasureTheory.integrableOn_zero)
  simp only [hsum, MeasureTheory.integral_zero] at key
  rw [Fin.sum_univ_succ] at key
  have hside : ∀ (j : Fin n) (c : ℝ), |c| = 1 → c ∈ Icc (a j.succ) (b j.succ) →
      ∀ x ∈ Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
      f (j.succ.insertNth c x) j.succ = 0 := by
    intro j c hc hcab x hx
    have hz : (j.succ.insertNth c x : Fin (n+1) → ℝ) ∈ Icc a b :=
      Fin.insertNth_mem_Icc.2 ⟨hcab, hx⟩
    have h0 := hb (j.succ.insertNth c x) (by simpa [ha] using hz.1 0) (by simpa [hbd] using hz.2 0)
      (fun i => abs_le.2 ⟨by simpa [ha] using hz.1 i.succ, by simpa [hbd] using hz.2 i.succ⟩)
      ⟨j, by simpa using hc⟩
    simp only [hf]
    rw [hηv, h0]; simp
  have hzero : ∑ i : Fin n, ((∫ x in Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove),
      f (i.succ.insertNth (b i.succ) x) i.succ) -
      ∫ x in Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove),
      f (i.succ.insertNth (a i.succ) x) i.succ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
        (hside j (b j.succ) (by simp [hbd]) ⟨hab _, le_rfl⟩),
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
        (hside j (a j.succ) (by simp [ha]) ⟨le_rfl, hab _⟩), sub_zero]
  rw [hzero, add_zero] at key
  have hface : ∀ (t : ℝ) (x : Fin n → ℝ), f ((0 : Fin (n+1)).insertNth t x) 0 =
      χ (Ψ (Fin.cons t x)) * Jd (fun x => Ψ (Fin.cons t x)) x := by
    intro t x
    simp only [hf]
    rw [hηv]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.insertNth_zero']
    congr 1
    unfold Jd
    congr 1
    funext j
    have hc : HasFDerivAt (fun x : Fin n → ℝ => (Fin.cons t x : Fin (n+1) → ℝ))
        (ContinuousLinearMap.pi (Fin.cons (0 : (Fin n → ℝ) →L[ℝ] ℝ) fun i =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x := by
      refine hasFDerivAt_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hasFDerivAt_const t x
      · simpa using hasFDerivAt_apply i x
    have := ((hΨd (Fin.cons t x)).hasFDerivAt.comp x hc).fderiv
    rw [show (fun x => Ψ (Fin.cons t x)) = Ψ ∘ (fun x : Fin n → ℝ => (Fin.cons t x : Fin (n+1) → ℝ))
      from rfl, this]
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Fin.removeNth, he]
    · simp [Fin.removeNth, he, Pi.single_apply]
  simp only [hface] at key
  have h1 : (a ∘ (0 : Fin (n+1)).succAbove) = fun _ => -1 := by funext i; simp [ha]
  have h2 : (b ∘ (0 : Fin (n+1)).succAbove) = fun _ => 1 := by funext i; simp [hbd]
  rw [h1, h2] at key
  have h3 : a 0 = 0 := rfl
  have h4 : b 0 = 1 := rfl
  rw [h3, h4] at key
  linarith

theorem hmt_int {n : ℕ} {P Q : (Fin n → ℝ) → (Fin n → ℝ)} (hP : ContDiff ℝ 2 P)
    (hQ : ContDiff ℝ 2 Q) (h : Hmt P Q) :
    ∃ ρ, 0 < ρ ∧ ∀ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 χ → (∀ y, ρ ≤ ‖y‖ → χ y = 0) →
      ∫ x in Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => 1), χ (P x) * Jd P x =
        ∫ x in Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => 1), χ (Q x) * Jd Q x := by
  obtain ⟨H, hHc, hH0, hHP, hHQ⟩ := h
  set a : Fin (n+1) → ℝ := Fin.cons 0 fun _ => -1 with ha
  set b : Fin (n+1) → ℝ := Fin.cons 1 fun _ => 1 with hbd
  set H' : (Fin (n+1) → ℝ) → (Fin n → ℝ) := fun z => H (z 0, Fin.tail z) with hH'
  have hH'c : Continuous H' := hHc.comp ((continuous_apply 0).prodMk continuous_tail)
  set K : Set (Fin (n+1) → ℝ) := Icc a b ∩ {z | ∃ j : Fin n, |z j.succ| = 1} with hK
  have hKc : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    simp only [setOf_exists]
    exact isClosed_iUnion_of_finite fun j =>
      isClosed_eq (continuous_apply j.succ).abs continuous_const
  have hne : ∀ z ∈ K, H' z ≠ 0 := by
    rintro z ⟨_, j, hj⟩ h0
    have := hH0 _ _ h0
    have h1 : z j.succ = 0 := congrFun this j
    rw [h1] at hj; simp at hj
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ z ∈ K, c ≤ ‖H' z‖ := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨z, hz, hm⟩ := hKc.exists_isMinOn h0 hH'c.norm.continuousOn
      exact ⟨‖H' z‖, norm_pos_iff.2 (hne z hz), fun w hw => hm hw⟩
  obtain ⟨G, hG, hGa⟩ := weierR (isCompact_Icc (a := a) (b := b)) hH'c.continuousOn
    (show 0 < c/4 by positivity)
  have ht : ContDiff ℝ 2 fun z : Fin (n+1) → ℝ => (Fin.tail z : Fin n → ℝ) :=
    contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
  have hcs : ∀ s : ℝ, ContDiff ℝ 2 fun z : Fin (n+1) → ℝ =>
      (Fin.cons s (Fin.tail z : Fin n → ℝ) : Fin (n+1) → ℝ) := by
    intro s
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using contDiff_const
    · simpa [Fin.tail] using contDiff_apply ℝ ℝ i.succ
  set Ψ : (Fin (n+1) → ℝ) → (Fin n → ℝ) := fun z => G z +
    ((1 - z 0) • (P (Fin.tail z) - G (Fin.cons 0 (Fin.tail z))) +
      z 0 • (Q (Fin.tail z) - G (Fin.cons 1 (Fin.tail z)))) with hΨ
  have h0 : ContDiff ℝ 2 fun z : Fin (n+1) → ℝ => z 0 := contDiff_apply ℝ ℝ 0
  have hΨc : ContDiff ℝ 2 Ψ := hG.add (((contDiff_const.sub h0).smul
    ((hP.comp ht).sub (hG.comp (hcs 0)))).add (h0.smul ((hQ.comp ht).sub (hG.comp (hcs 1)))))
  refine ⟨c/2, by positivity, fun χ hχ hχ0 => ?_⟩
  have hb : ∀ z : Fin (n+1) → ℝ, 0 ≤ z 0 → z 0 ≤ 1 → (∀ j : Fin n, |z j.succ| ≤ 1) →
      (∃ j : Fin n, |z j.succ| = 1) → χ (Ψ z) = 0 := by
    intro z h0 h1 hz hj
    have hin : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (Fin.cons s (Fin.tail z) : Fin (n+1) → ℝ) ∈ Icc a b := by
      intro s hs0 hs1
      constructor
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [ha] using hs0
        · simpa [ha, Fin.tail] using (abs_le.1 (hz i)).1
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [hbd] using hs1
        · simpa [hbd, Fin.tail] using (abs_le.1 (hz i)).2
    have hzz : (Fin.cons (z 0) (Fin.tail z) : Fin (n+1) → ℝ) = z := Fin.cons_self_tail z
    have hzK : z ∈ Icc a b := by have := hin (z 0) h0 h1; rwa [hzz] at this
    have e1 := hGa z hzK
    have e2 := hGa _ (hin 0 le_rfl zero_le_one)
    have e3 := hGa _ (hin 1 zero_le_one le_rfl)
    have e2' : H' (Fin.cons 0 (Fin.tail z)) = P (Fin.tail z) := by
      simp [hH', hHP]
    have e3' : H' (Fin.cons 1 (Fin.tail z)) = Q (Fin.tail z) := by
      simp [hH', hHQ]
    rw [e2', norm_sub_rev] at e2
    rw [e3', norm_sub_rev] at e3
    have e4 := hcK z ⟨hzK, hj⟩
    apply hχ0
    have e5 : ‖Ψ z - H' z‖ ≤ c/2 := by
      have : Ψ z - H' z = (G z - H' z) + ((1 - z 0) • (P (Fin.tail z) - G (Fin.cons 0 (Fin.tail z))) +
          z 0 • (Q (Fin.tail z) - G (Fin.cons 1 (Fin.tail z)))) := by simp only [hΨ]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have e6 : ‖(1 - z 0) • (P (Fin.tail z) - G (Fin.cons 0 (Fin.tail z))) +
          z 0 • (Q (Fin.tail z) - G (Fin.cons 1 (Fin.tail z)))‖ ≤ (1 - z 0) * (c/4) + z 0 * (c/4) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)]
        gcongr
      linarith
    have e7 : ‖H' z‖ ≤ ‖Ψ z‖ + ‖Ψ z - H' z‖ := by
      have := norm_sub_le (Ψ z) (Ψ z - H' z)
      simpa using this
    linarith
  have := deg_inv hΨc hχ hb
  have hp : (fun x : Fin n → ℝ => Ψ (Fin.cons 0 x)) = P := by
    funext x; simp [hΨ]
  have hq : (fun x : Fin n → ℝ => Ψ (Fin.cons 1 x)) = Q := by
    funext x; simp [hΨ]
  rw [hp, hq] at this
  have hp' := fun x => congrFun hp x
  have hq' := fun x => congrFun hq x
  simpa only [hp', hq'] using this

end Oka

end PT5

section PT6

open scoped Topology
open Set Filter Metric

namespace Oka

noncomputable def phi (ρ s : ℝ) : ℝ := Real.smoothTransition (ρ^2 - s)

theorem phi_ne {ρ s : ℝ} (h : phi ρ s ≠ 0) : s < ρ^2 := by
  by_contra h1
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem phi_nonneg (ρ s : ℝ) : 0 ≤ phi ρ s := Real.smoothTransition.nonneg _

theorem phi_zero {ρ : ℝ} (hρ : 0 < ρ) : phi ρ 0 ≠ 0 :=
  (Real.smoothTransition.pos_of_pos (by rw [sub_zero]; positivity)).ne'

theorem phi_contDiff (ρ : ℝ) : ContDiff ℝ 1 (phi ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

noncomputable def chi (ρ : ℝ) : (n : ℕ) → (Fin (n+2) → ℝ) → ℝ
  | 0 => fun y => phi ρ (y 0 ^ 2 + y 1 ^ 2)
  | n+1 => fun y => phi ρ (y 0 ^ 2) * chi ρ n (Fin.tail y)

noncomputable def susn : (n : ℕ) → ((Fin 2 → ℝ) → (Fin 2 → ℝ)) → (Fin (n+2) → ℝ) → (Fin (n+2) → ℝ)
  | 0, P => P
  | n+1, P => Sus (susn n P)

theorem contDiff_tail (n : ℕ) (r : WithTop ℕ∞) :
    ContDiff ℝ r fun z : Fin (n+1) → ℝ => (Fin.tail z : Fin n → ℝ) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ

theorem chi_contDiff (ρ : ℝ) : ∀ n, ContDiff ℝ 1 (chi ρ n)
  | 0 => (phi_contDiff ρ).comp (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2))
  | n+1 => ((phi_contDiff ρ).comp ((contDiff_apply ℝ ℝ 0).pow 2)).mul
      ((chi_contDiff ρ n).comp (contDiff_tail _ _))

theorem chi_small {ρ : ℝ} (hρ : 0 < ρ) : ∀ (n : ℕ) (y : Fin (n+2) → ℝ), chi ρ n y ≠ 0 →
    ∀ i, |y i| < ρ
  | 0, y, h, i => by
    have h1 := phi_ne h
    apply abs_lt_of_sq_lt_sq _ hρ.le
    fin_cases i
    · change y 0 ^ 2 < _; nlinarith [sq_nonneg (y 1)]
    · change y 1 ^ 2 < _; nlinarith [sq_nonneg (y 0)]
  | n+1, y, h, i => by
    have h1 := phi_ne (left_ne_zero_of_mul h)
    have h2 := chi_small hρ n _ (right_ne_zero_of_mul h)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact abs_lt_of_sq_lt_sq h1 hρ.le
    · exact h2 i

theorem susn_supp {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) {P : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hP : ∀ x, chi ρ 0 (P x) ≠ 0 → ∀ i, |x i| ≤ 1) :
    ∀ (n : ℕ) (x : Fin (n+2) → ℝ), chi ρ n (susn n P x) ≠ 0 → ∀ i, |x i| ≤ 1
  | 0, x, h, i => hP x h i
  | n+1, x, h, i => by
    have h3 := chi_small hρ (n+1) _ h 0
    have h2 := susn_supp hρ h1 hP n (Fin.tail x) (by
      have := right_ne_zero_of_mul h
      simpa [susn, Sus] using this)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (show |x 0| < ρ by simpa [susn, Sus] using h3).le.trans h1
    · exact h2 i

theorem Sus_contDiff {m : ℕ} {P : (Fin m → ℝ) → (Fin m → ℝ)} {r : WithTop ℕ∞}
    (hP : ContDiff ℝ r P) : ContDiff ℝ r (Sus P) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [Sus] using contDiff_apply ℝ ℝ (0 : Fin (m+1))
  · simpa [Sus] using contDiff_pi.1 (hP.comp (contDiff_tail _ _)) i

theorem susn_contDiff {P : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hP : ContDiff ℝ 2 P) :
    ∀ n, ContDiff ℝ 2 (susn n P)
  | 0 => hP
  | n+1 => Sus_contDiff (susn_contDiff hP n)

theorem Jd_Sus {m : ℕ} {P : (Fin m → ℝ) → (Fin m → ℝ)} (hP : Differentiable ℝ P)
    (x : Fin (m+1) → ℝ) : Jd (Sus P) x = Jd P (Fin.tail x) := by
  have hd : HasFDerivAt (Sus P) (ContinuousLinearMap.pi (Fin.cons
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) 0)
      (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
        ((fderiv ℝ P (Fin.tail x)).comp (ContinuousLinearMap.pi fun j : Fin m =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) j.succ))))) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [Sus] using hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (m+1)) x
    · have h1 : HasFDerivAt (fun z : Fin (m+1) → ℝ => (Fin.tail z : Fin m → ℝ))
          (ContinuousLinearMap.pi fun j : Fin m =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) j.succ) x :=
        hasFDerivAt_pi.2 fun j => hasFDerivAt_apply (𝕜 := ℝ) j.succ x
      have h2 := hasFDerivAt_pi'.1 ((hP (Fin.tail x)).hasFDerivAt.comp x h1) i
      simpa [Sus] using h2
  unfold Jd
  rw [hd.fderiv, dV_apply, dV_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul]
    rw [show (Matrix.of fun j => (ContinuousLinearMap.pi (Fin.cons
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) 0)
      (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
        ((fderiv ℝ P (Fin.tail x)).comp (ContinuousLinearMap.pi fun j : Fin m =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) j.succ)))))
        (Pi.single j 1 : Fin (m+1) → ℝ)) 0 0 = (1:ℝ) by simp, one_mul]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, ContinuousLinearMap.pi_apply,
      Fin.succAbove_zero, Fin.cons_succ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    refine congrFun (congrArg _ ?_) j
    funext l
    simp [Pi.single_apply]
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    have : (ContinuousLinearMap.pi fun j : Fin m =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) j.succ)
          (Pi.single 0 1 : Fin (m+1) → ℝ) = 0 := by
      funext l; simp
    simp [this]
  · simp

theorem integral_split {m : ℕ} (f : ℝ → ℝ) (g : (Fin m → ℝ) → ℝ) :
    ∫ x : Fin (m+1) → ℝ, f (x 0) * g (Fin.tail x) = (∫ t, f t) * ∫ y, g y := by
  have h := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).integral_comp'
    (g := fun p : ℝ × (Fin m → ℝ) => f p.1 * g p.2)
  have h2 : ∫ p : ℝ × (Fin m → ℝ), f p.1 * g p.2 = (∫ t, f t) * ∫ y, g y :=
    MeasureTheory.integral_prod_mul f g
  rw [← h2]
  exact h

theorem integral_susn (ρ : ℝ) {P : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hP : ContDiff ℝ 2 P) :
    ∀ n, ∫ x, chi ρ n (susn n P x) * Jd (susn n P) x =
      (∫ t, phi ρ (t^2))^n * ∫ x, chi ρ 0 (P x) * Jd P x
  | 0 => by simp [susn]
  | n+1 => by
    have h1 : ∀ x : Fin (n+3) → ℝ, chi ρ (n+1) (susn (n+1) P x) * Jd (susn (n+1) P) x =
        phi ρ (x 0 ^2) * (chi ρ n (susn n P (Fin.tail x)) * Jd (susn n P) (Fin.tail x)) := by
      intro x
      change chi ρ (n+1) (Sus (susn n P) x) * Jd (Sus (susn n P)) x = _
      rw [Jd_Sus ((susn_contDiff hP n).differentiable (by norm_num))]
      simp [chi, Sus, mul_assoc]
    simp only [h1]
    rw [integral_split (fun t => phi ρ (t^2))
      (fun y => chi ρ n (susn n P y) * Jd (susn n P) y), integral_susn ρ hP n]
    ring

/-- sign -/
def sgn (c : Bool) : ℝ := if c then -1 else 1

theorem norm_cv (c : Bool) (z : ℂ) : ‖cv c z‖ = ‖z‖ := by
  cases c <;> simp [cv]

theorem pw_sq (c : Bool) (k : ℕ) (x : Fin 2 → ℝ) :
    (pw c k x 0)^2 + (pw c k x 1)^2 = (‖toC x‖^k)^2 := by
  have h : ∀ w : ℂ, (ofC w 0)^2 + (ofC w 1)^2 = ‖w‖^2 := by
    intro w
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [ofC]; ring
  rw [pw, h, norm_pow, norm_cv]

theorem pw_deriv (c : Bool) (k : ℕ) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (pw c k) x ∧ ∀ v, fderiv ℝ (pw c k) x v =
      ofC (k * (cv c (toC x))^(k-1) * cv c (toC v)) := by
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := fun a b => by apply Complex.ext <;> simp [toC]
      map_smul' := fun a b => by apply Complex.ext <;> simp [toC] }
  let L2 : ℂ →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := ofC
      map_add' := fun a b => by funext i; fin_cases i <;> simp [ofC]
      map_smul' := fun a b => by funext i; fin_cases i <;> simp [ofC] }
  let L3 : ℂ →L[ℝ] ℂ := if c then Complex.conjCLE.toContinuousLinearMap else ContinuousLinearMap.id ℝ ℂ
  have hL3 : ∀ z, L3 z = cv c z := by intro z; cases c <;> simp [L3, cv]
  have h1 : HasFDerivAt (fun z : ℂ => z^k)
      ((ContinuousLinearMap.toSpanSingleton ℂ ((k:ℂ) * (cv c (toC x))^(k-1))).restrictScalars ℝ)
      (L3 (L1 x)) := by
    rw [hL3]
    exact (hasDerivAt_pow k (cv c (toC x))).hasFDerivAt.restrictScalars ℝ
  have h2 := L2.hasFDerivAt.comp x (h1.comp x ((L3.comp L1).hasFDerivAt (x := x)))
  have h3 : (L2 ∘ ((fun z : ℂ => z^k) ∘ (L3.comp L1))) = pw c k := by
    funext y
    change ofC ((L3 (toC y))^k) = _
    rw [hL3]; rfl
  rw [h3] at h2
  refine ⟨h2.differentiableAt, fun v => ?_⟩
  rw [h2.fderiv]
  change ofC ((L3 (toC v)) • _) = _
  rw [hL3, smul_eq_mul, mul_comm]

theorem pw_contDiff (c : Bool) (k : ℕ) : ContDiff ℝ 2 (pw c k) := by
  have h1 : ContDiff ℝ 2 toC := by
    have : toC = fun x : Fin 2 → ℝ => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp [toC]
    rw [this]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)
  have h2 : ContDiff ℝ 2 (cv c) := by
    cases c
    · exact contDiff_id
    · exact Complex.conjCLE.contDiff
  have h3 : ContDiff ℝ 2 ofC := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
  exact h3.comp ((h2.comp h1).pow k)

theorem Jd_pw (c : Bool) (k : ℕ) (x : Fin 2 → ℝ) :
    Jd (pw c k) x = sgn c * ((k:ℝ) * ‖toC x‖^(k-1))^2 := by
  unfold Jd
  rw [dV_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, (pw_deriv c k x).2]
  have hn : ((k:ℝ) * ‖toC x‖^(k-1))^2 = ‖(k:ℂ) * (cv c (toC x))^(k-1)‖^2 := by
    rw [norm_mul, norm_pow, norm_cv]; simp
  rw [hn, Complex.sq_norm, Complex.normSq_apply]
  generalize (k:ℂ) * (cv c (toC x))^(k-1) = w
  have h0 : toC (Pi.single 0 1) = 1 := by apply Complex.ext <;> simp [toC]
  have h1 : toC (Pi.single 1 1) = Complex.I := by apply Complex.ext <;> simp [toC]
  rw [h0, h1]
  cases c <;> simp [cv, ofC, sgn] <;> ring

theorem radial (ρ : ℝ) (m : ℕ) :
    ∫ y in Ioi (0:ℝ), y^(2-1) • (phi ρ ((y^(m+1))^2) * (((m+1:ℕ):ℝ) * y^m)^2) =
      ((m+1:ℕ):ℝ) * ∫ y in Ioi (0:ℝ), y^(2-1) • phi ρ (y^2) := by
  have h := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := fun z : ℝ => z^(2-1) • phi ρ (z^2))
    (p := ((m+1:ℕ):ℝ)) (by positivity)
  rw [← h, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have e1 : y ^ (((m+1:ℕ):ℝ) - 1) = y^m := by
    rw [show ((m+1:ℕ):ℝ) - 1 = (m:ℝ) by push_cast; ring, Real.rpow_natCast]
  simp only [e1, Real.rpow_natCast, smul_eq_mul]
  ring

theorem planar_norm (h : ℝ → ℝ) : ∫ x : Fin 2 → ℝ, h ‖toC x‖ =
    2 * ((MeasureTheory.volume : MeasureTheory.Measure ℂ).real (ball 0 1) *
      ∫ y in Ioi (0:ℝ), y^(2-1) • h y) := by
  have h1 := Complex.volume_preserving_equiv_pi.integral_comp' (g := fun x : Fin 2 → ℝ => h ‖toC x‖)
  rw [← h1]
  have h2 := MeasureTheory.integral_fun_norm_addHaar (MeasureTheory.volume : MeasureTheory.Measure ℂ) h
  rw [Complex.finrank_real_complex] at h2
  have h3 : ∀ z : ℂ, toC (Complex.measurableEquivPi z) = z := by
    intro z; apply Complex.ext <;> simp [toC, Complex.measurableEquivPi]
  simp only [h3]
  rw [h2]; simp

theorem planar {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (c : Bool) (k : ℕ) :
    ∫ x, chi ρ 0 (pw c k x) * Jd (pw c k) x =
      sgn c * k * ∫ x : Fin 2 → ℝ, phi ρ (‖toC x‖^2) := by
  have e : ∀ x, chi ρ 0 (pw c k x) * Jd (pw c k) x =
      sgn c * (phi ρ ((‖toC x‖^k)^2) * ((k:ℝ) * ‖toC x‖^(k-1))^2) := by
    intro x
    rw [Jd_pw, chi]
    beta_reduce
    rw [pw_sq]; ring
  simp only [e]
  rw [MeasureTheory.integral_const_mul, mul_assoc]
  congr 1
  cases k with
  | zero => simp
  | succ m =>
    rw [planar_norm (fun r => phi ρ ((r^(m+1))^2) * (((m+1:ℕ):ℝ) * r^(m+1-1))^2),
      planar_norm (fun r => phi ρ (r^2))]
    simp only [Nat.add_sub_cancel]
    rw [radial]; ring

theorem pos_int {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : f 0 ≠ 0) (hs : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ 1) : 0 < ∫ x, f x := by
  refine hf.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ h0 h1
  refine HasCompactSupport.intro (K := Icc (fun _ => -1) fun _ => 1) isCompact_Icc fun x hx => ?_
  by_contra h
  exact hx ⟨fun i => (abs_le.1 (hs x h i)).1, fun i => (abs_le.1 (hs x h i)).2⟩

theorem deg_one {n k : ℕ} {c : Bool} (h : Hmt (susn n (pw c k)) id) : k = 1 := by
  have hid : ∀ n, susn n (pw false 1) = id := by
    intro n
    induction n with
    | zero => funext x; simp [susn, pw, cv, ofC_toC]
    | succ n ih =>
      funext x
      simp [susn, ih, Sus]
  rw [← hid n] at h
  have hc := pw_contDiff c k
  have hc1 := pw_contDiff false 1
  obtain ⟨ρ0, hρ0, hI⟩ := hmt_int (susn_contDiff hc n) (susn_contDiff hc1 n) h
  set ρ := min ρ0 1 with hρd
  have hρ : 0 < ρ := lt_min hρ0 one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have key := hI (chi ρ n) (chi_contDiff ρ n) (by
    intro y hy
    by_contra h0
    have h1 := chi_small hρ n y h0
    have h2 : ‖y‖ < ρ := (pi_norm_lt_iff hρ).2 fun i => by simpa using h1 i
    linarith [min_le_left ρ0 1])
  have hsupp : ∀ (c : Bool) (k : ℕ) (x : Fin 2 → ℝ), chi ρ 0 (pw c k x) ≠ 0 → ∀ i, |x i| ≤ 1 := by
    intro c k x hx i
    have h1 := phi_ne hx
    rw [pw_sq] at h1
    have h2 : (‖toC x‖^k)^2 < 1 := h1.trans_le (by nlinarith)
    have h3 : ‖toC x‖ ≤ 1 := by
      by_contra h4
      push Not at h4
      have := one_le_pow₀ (n := k) h4.le
      nlinarith
    rw [norm_toC] at h3
    exact (abs_le_eu x i).trans h3
  have hfull : ∀ (c : Bool) (k : ℕ),
      ∫ x in Icc (fun _ : Fin (n+2) => (-1:ℝ)) (fun _ => 1),
        chi ρ n (susn n (pw c k) x) * Jd (susn n (pw c k)) x =
      (∫ t, phi ρ (t^2))^n * (sgn c * k * ∫ x : Fin 2 → ℝ, phi ρ (‖toC x‖^2)) := by
    intro c k
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero, integral_susn ρ (pw_contDiff c k),
      planar hρ hρ1]
    intro x hx
    by_contra h0
    have h1 := susn_supp hρ hρ1 (hsupp c k) n x (left_ne_zero_of_mul h0)
    exact hx ⟨fun i => (abs_le.1 (h1 i)).1, fun i => (abs_le.1 (h1 i)).2⟩
  rw [hfull, hfull] at key
  have hC : (∫ t, phi ρ (t^2)) ≠ 0 := by
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ ?_ ?_ ?_).ne'
    · exact (phi_contDiff ρ).continuous.comp (continuous_pow 2)
    · refine HasCompactSupport.intro (K := Icc (-1) 1) isCompact_Icc fun x hx => ?_
      by_contra h
      have h1 := phi_ne h
      exact hx (abs_le.1 ((abs_lt_of_sq_lt_sq h1 hρ.le).le.trans hρ1))
    · exact fun x => phi_nonneg _ _
    · simpa using phi_zero hρ
  have hJ : (∫ x : Fin 2 → ℝ, phi ρ (‖toC x‖^2)) ≠ 0 := by
    refine (pos_int ?_ (fun x => phi_nonneg _ _) ?_ ?_).ne'
    · exact (phi_contDiff ρ).continuous.comp (continuous_toC.norm.pow 2)
    · have : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
      simpa [this] using phi_zero hρ
    · intro x hx i
      have h1 := phi_ne hx
      rw [norm_toC] at h1
      have h2 := abs_lt_of_sq_lt_sq h1 hρ.le
      exact (abs_le_eu x i).trans ((le_abs_self _).trans (h2.le.trans hρ1))
  have h5 := mul_left_cancel₀ (pow_ne_zero n hC) key
  have h6 := mul_right_cancel₀ hJ h5
  have h7 : |sgn c * (k:ℝ)| = |sgn false * ((1:ℕ):ℝ)| := by rw [h6]
  rw [abs_mul, abs_mul] at h7
  have h8 : ∀ c, |sgn c| = 1 := by intro c; cases c <;> simp [sgn]
  rw [h8, h8] at h7
  simp at h7
  exact h7

end Oka

end PT6

section PT7

open scoped Topology
open Set Filter Metric

namespace Oka

theorem classify : ∀ (n : ℕ) {F : (Fin (n+2) → ℝ) → (Fin (n+2) → ℝ)}, Kn F →
    ∃ c k, Hmt F (susn n (pw c k))
  | 0, _, hF => circ hF
  | n+1, _, hF => by
    obtain ⟨F', hF', h⟩ := desus (by omega) hF
    obtain ⟨c, k, h'⟩ := classify n hF'
    exact ⟨c, k, h.trans h'.sus⟩

theorem pw_comp (c c' : Bool) (d e : ℕ) : pw c d ∘ pw c' e = pw (xor c c') (d*e) := by
  funext x
  simp only [pw, Function.comp_apply, toC_ofC]
  congr 1
  cases c <;> cases c' <;> simp [cv, ← pow_mul, mul_comm]

theorem susn_comp (P Q : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    ∀ n, susn n P ∘ susn n Q = susn n (P ∘ Q)
  | 0 => rfl
  | n+1 => by
    funext x
    have := congrFun (susn_comp P Q n) (Fin.tail x)
    simp only [Function.comp_apply] at this
    simp [susn, Sus, this]

/-- reflection in the last coordinate -/
def refl {R : Type*} [Neg R] {n : ℕ} (x : Fin (n+1) → R) : Fin (n+1) → R :=
  fun i => if i = Fin.last n then - x i else x i

theorem susn_refl : ∀ n, susn n (pw true 1) = refl
  | 0 => by
    funext x i
    fin_cases i <;> simp [susn, pw, cv, ofC, toC, refl, Fin.ext_iff]
  | n+1 => by
    funext x i
    simp only [susn, susn_refl n, Sus]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [refl, Fin.ext_iff]
    · simp [refl, Fin.tail, Fin.ext_iff]

theorem hopf {n : ℕ} {F F' : (Fin (n+2) → ℝ) → (Fin (n+2) → ℝ)} (hF : Kn F) (hF' : Kn F')
    (h : Hmt (F ∘ F') id) : Hmt F id ∨ Hmt F refl := by
  obtain ⟨c, d, h1⟩ := classify n hF
  obtain ⟨c', e, h2⟩ := classify n hF'
  have h3 := h1.comp h2
  rw [susn_comp, pw_comp] at h3
  have h4 := deg_one (h3.symm.trans h)
  obtain rfl : d = 1 := Nat.eq_one_of_mul_eq_one_right h4
  cases c
  · left
    have hid : susn n (pw false 1) = id := by
      have : pw false 1 = id := by funext x; simp [pw, cv, ofC_toC]
      rw [this]
      clear * -
      induction n with
      | zero => rfl
      | succ n ih => funext x; simp [susn, ih, Sus]
    rwa [hid] at h1
  · right
    rwa [susn_refl] at h1

def reV {m : ℕ} (z : Fin m → ℂ) : Fin m → ℝ := fun i => (z i).re
def imV {m : ℕ} (z : Fin m → ℂ) : Fin m → ℝ := fun i => (z i).im
def toV {m : ℕ} (x : Fin m → ℝ) : Fin m → ℂ := fun i => (x i : ℂ)

theorem continuous_reV {m : ℕ} : Continuous (reV (m := m)) :=
  continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
theorem continuous_imV {m : ℕ} : Continuous (imV (m := m)) :=
  continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i)
theorem continuous_toV {m : ℕ} : Continuous (toV (m := m)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
theorem reV_toV {m : ℕ} (x : Fin m → ℝ) : reV (toV x) = x := by funext i; simp [reV, toV]

theorem q_parts {m : ℕ} {z : Fin m → ℂ} (h : qf z = 1) :
    eu (reV z)^2 = 1 + eu (imV z)^2 ∧ ∑ i, (z i).re * (z i).im = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [qf, Complex.re_sum, Complex.im_sum, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1 h2
  constructor
  · rw [eu_sq, eu_sq]
    simp only [reV, imV, pow_two]
    linarith
  · have : ∑ i, (z i).im * (z i).re = ∑ i, (z i).re * (z i).im :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith

theorem reV_pos {m : ℕ} {z : Fin m → ℂ} (h : qf z = 1) : 0 < eu (reV z) := by
  have h1 := (q_parts h).1
  have h2 := eu_nonneg (reV z)
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3] at h1; nlinarith [sq_nonneg (eu (imV z))]
  · exact h3

theorem reV_ne {m : ℕ} {z : Fin m → ℂ} (h : qf z = 1) : reV z ≠ 0 := by
  intro h0
  have := reV_pos h
  rw [h0, eu_zero] at this
  exact lt_irrefl _ this

theorem qf_toV {m : ℕ} {x : Fin m → ℝ} (h : x ∈ ES m) : qf (toV x) = 1 := by
  have h1 : eu x ^2 = 1 := by rw [show eu x = 1 from h]; norm_num
  rw [eu_sq] at h1
  simp only [qf, toV]
  exact_mod_cast h1

/-- retraction path of the quadric to the sphere -/
noncomputable def rT {m : ℕ} (t : ℝ) (z : Fin m → ℂ) : Fin m → ℂ := fun i =>
  ((√(1 + t^2 * eu (imV z)^2) / eu (reV z) * (z i).re : ℝ) : ℂ) + ((t * (z i).im : ℝ) : ℂ) * Complex.I

theorem rT_q {m : ℕ} (t : ℝ) {z : Fin m → ℂ} (h : qf z = 1) : qf (rT t z) = 1 := by
  obtain ⟨h1, h2⟩ := q_parts h
  have h3 := reV_pos h
  set s := √(1 + t^2 * eu (imV z)^2) / eu (reV z) with hs
  have hs2 : s^2 * eu (reV z)^2 = 1 + t^2 * eu (imV z)^2 := by
    rw [hs, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have e1 : ∀ i, (rT t z i)^2 = ((s^2 * (reV z i)^2 - t^2 * (imV z i)^2 : ℝ) : ℂ) +
      ((2 * s * t * ((z i).re * (z i).im) : ℝ) : ℂ) * Complex.I := by
    intro i
    simp only [rT, ← hs, reV, imV]
    apply Complex.ext <;> simp [pow_two] <;> ring
  simp only [qf, e1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Finset.mul_sum, h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← eu_sq,
    ← eu_sq, hs2]
  simp

theorem rT_one {m : ℕ} {z : Fin m → ℂ} (h : qf z = 1) : rT 1 z = z := by
  obtain ⟨h1, h2⟩ := q_parts h
  have h3 := reV_pos h
  funext i
  simp only [rT]
  rw [one_pow, one_mul, ← h1, Real.sqrt_sq h3.le, div_self h3.ne', one_mul, one_mul,
    Complex.re_add_im]

theorem rT_zero {m : ℕ} (z : Fin m → ℂ) : rT 0 z = toV (un (reV z)) := by
  funext i
  simp [rT, toV, un, reV]

theorem rT_cont (m : ℕ) : ContinuousOn (fun p : ℝ × (Fin m → ℂ) => rT p.1 p.2)
    (univ ×ˢ {z | qf z = 1}) := by
  refine continuousOn_pi.2 fun i => ?_
  have h1 : Continuous fun p : ℝ × (Fin m → ℂ) => √(1 + p.1^2 * eu (imV p.2)^2) :=
    Real.continuous_sqrt.comp (continuous_const.add ((continuous_fst.pow 2).mul
      ((continuous_eu.comp (continuous_imV.comp continuous_snd)).pow 2)))
  have h2 : Continuous fun p : ℝ × (Fin m → ℂ) => eu (reV p.2) :=
    continuous_eu.comp (continuous_reV.comp continuous_snd)
  have h3 : Continuous fun p : ℝ × (Fin m → ℂ) => (p.2 i).re :=
    Complex.continuous_re.comp ((continuous_apply i).comp continuous_snd)
  have h4 : Continuous fun p : ℝ × (Fin m → ℂ) => (p.2 i).im :=
    Complex.continuous_im.comp ((continuous_apply i).comp continuous_snd)
  refine ContinuousOn.add ?_ ?_
  · refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (h1.continuousOn.div h2.continuousOn fun p hp => (reV_pos hp.2).ne').mul h3.continuousOn
  · exact ((Complex.continuous_ofReal.comp (continuous_fst.mul h4)).mul continuous_const).continuousOn

/-- the cone of the sphere map induced by g -/
noncomputable def Fg {m : ℕ} (g : (Fin m → ℂ) → (Fin m → ℂ)) (x : Fin m → ℝ) : Fin m → ℝ :=
  eu x • un (reV (g (toV (un x))))

theorem Fg_cont {m : ℕ} {g : (Fin m → ℂ) → (Fin m → ℂ)} (hg : ContinuousOn g {z | qf z = 1})
    (hq : ∀ z, qf z = 1 → qf (g z) = 1) :
    ContinuousOn (fun z => un (reV (g z))) {z | qf z = 1} :=
  un_continuousOn.comp (continuous_reV.comp_continuousOn hg) fun z hz => reV_ne (hq z hz)

theorem Fg_kn {m : ℕ} {g : (Fin m → ℂ) → (Fin m → ℂ)} (hg : ContinuousOn g {z | qf z = 1})
    (hq : ∀ z, qf z = 1 → qf (g z) = 1) : Kn (Fg g) := by
  refine Kn_cone (g := fun x => un (reV (g (toV x)))) ?_ ?_
  · exact (Fg_cont hg hq).comp continuous_toV.continuousOn fun x hx => qf_toV hx
  · intro x hx h0
    have h1 := un_mem (reV_ne (hq _ (qf_toV hx)))
    rw [h0] at h1
    have h2 : eu (0 : Fin m → ℝ) = 1 := h1
    rw [eu_zero] at h2
    exact zero_ne_one h2

theorem un_toV {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ ES m) : un x = x := un_of_mem hx

theorem Fg_comp {m : ℕ} {g g' : (Fin m → ℂ) → (Fin m → ℂ)} (hg : ContinuousOn g {z | qf z = 1})
    (hq : ∀ z, qf z = 1 → qf (g z) = 1) (hg' : ContinuousOn g' {z | qf z = 1})
    (hq' : ∀ z, qf z = 1 → qf (g' z) = 1) (hinv : ∀ z, qf z = 1 → g (g' z) = z) :
    Hmt (Fg g ∘ Fg g') id := by
  have hc : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => un (reV (g (rT p.1 (g' (toV p.2))))))
      (univ ×ˢ ES m) := by
    have a1 : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => g' (toV p.2)) (univ ×ˢ ES m) :=
      ContinuousOn.comp (g := g') hg' (continuous_toV.comp continuous_snd).continuousOn
        fun p hp => qf_toV hp.2
    have a2 : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => (p.1, g' (toV p.2))) (univ ×ˢ ES m) :=
      continuousOn_fst.prodMk a1
    have a3 : MapsTo (fun p : ℝ × (Fin m → ℝ) => (p.1, g' (toV p.2))) (univ ×ˢ ES m)
        (univ ×ˢ {z | qf z = 1}) := fun p hp => ⟨mem_univ _, hq' _ (qf_toV hp.2)⟩
    have a4 := ContinuousOn.comp (rT_cont m) a2 a3
    have a5 : MapsTo ((fun p : ℝ × (Fin m → ℂ) => rT p.1 p.2) ∘
        (fun p : ℝ × (Fin m → ℝ) => (p.1, g' (toV p.2)))) (univ ×ˢ ES m) {z | qf z = 1} :=
      fun p hp => rT_q _ (hq' _ (qf_toV hp.2))
    have a6 := ContinuousOn.comp (Fg_cont hg hq) a4 a5
    exact a6
  refine ⟨fun p => eu p.2 • un (reV (g (rT p.1 (g' (toV (un p.2)))))),
    cone_cont (g := fun p : ℝ × (Fin m → ℝ) => un (reV (g (rT p.1 (g' (toV p.2)))))) hc, ?_, ?_, ?_⟩
  · intro t x h0
    by_contra hx
    have h1 := un_mem (reV_ne (hq _ (rT_q t (hq' _ (qf_toV (un_mem hx))))))
    rcases smul_eq_zero.1 h0 with h2 | h2
    · exact (eu_pos hx).ne' h2
    · rw [h2] at h1
      have h3 : eu (0 : Fin m → ℝ) = 1 := h1
      rw [eu_zero] at h3
      exact zero_ne_one h3
  · intro x
    by_cases hx : x = 0
    · subst hx
      simp [Fg, eu_zero]
    · have h1 := un_mem (reV_ne (hq' _ (qf_toV (un_mem hx))))
      simp only [Function.comp_apply]
      rw [rT_zero, Fg, Fg, un_smul (eu_pos hx), un_toV h1, eu_smul (eu_nonneg x),
        show eu (un (reV (g' (toV (un x))))) = 1 from h1, mul_one]
  · intro x
    by_cases hx : x = 0
    · subst hx
      simp [eu_zero]
    · simp only
      rw [rT_one (hq' _ (qf_toV (un_mem hx))), hinv _ (qf_toV (un_mem hx)), reV_toV,
        un_toV (un_mem hx), eu_un]; rfl

theorem KS_real {m : ℕ} {x : Fin m → ℂ} (hx : x ∈ KS m) : toV (reV x) = x ∧ reV x ∈ ES m := by
  have h1 : toV (reV x) = x := by
    funext i
    apply Complex.ext
    · simp [toV, reV]
    · simpa [toV, reV] using (hx.1.1 i).symm
  refine ⟨h1, ?_⟩
  have h2 := (q_parts hx.2).1
  have h3 : imV x = 0 := by funext i; exact hx.1.1 i
  rw [h3, eu_zero] at h2
  have h4 : eu (reV x) ^ 2 = 1 := by simpa using h2
  exact (pow_eq_one_iff_of_nonneg (eu_nonneg _) two_ne_zero).1 h4

def HolQ {m : ℕ} (g : (Fin m → ℂ) → (Fin m → ℂ)) : Prop :=
  ∀ x, qf x = 1 → ∃ U : Set (Fin m → ℂ), IsOpen U ∧ x ∈ U ∧ ∃ F : (Fin m → ℂ) → (Fin m → ℂ),
    DifferentiableOn ℂ F U ∧ ∀ y ∈ U, qf y = 1 → F y = g y

theorem HolQ.cont {m : ℕ} {g : (Fin m → ℂ) → (Fin m → ℂ)} (h : HolQ g) :
    ContinuousOn g {z | qf z = 1} := by
  intro x hx
  obtain ⟨U, hU, hxU, F, hF, he⟩ := h x hx
  have h1 : ContinuousWithinAt F {z | qf z = 1} x :=
    (hF.continuousOn.continuousAt (hU.mem_nhds hxU)).continuousWithinAt
  refine h1.congr_of_eventuallyEq ?_ (he x hxU hx).symm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y hy hy'
  exact (he y hy hy').symm

theorem glue_path {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] {α β : X → ℝ → Y}
    {S : Set X} (hα : ContinuousOn (fun p : X × ℝ => α p.1 p.2) (S ×ˢ univ))
    (hβ : ContinuousOn (fun p : X × ℝ => β p.1 p.2) (S ×ˢ univ)) (h : ∀ x ∈ S, β x 0 = α x 1) :
    ∃ H : X × ℝ → Y, ContinuousOn H (S ×ˢ Icc 0 1) ∧ (∀ x ∈ S, H (x, 0) = α x 0) ∧
      (∀ x ∈ S, H (x, 1) = β x 1) ∧
      ∀ x ∈ S, ∀ s, (∃ t, H (x, s) = α x t) ∨ ∃ t, H (x, s) = β x t := by
  have key : ∀ {γ : X → ℝ → Y}, ContinuousOn (fun p : X × ℝ => γ p.1 p.2) (S ×ˢ univ) →
      ∀ {φ : ℝ → ℝ}, Continuous φ → ContinuousOn (fun p : X × ℝ => γ p.1 (φ p.2))
        (S ×ˢ Icc (0:ℝ) 1) := by
    intro γ hγ φ hφ
    have h1 : Continuous fun p : X × ℝ => (p.1, φ p.2) := continuous_fst.prodMk (hφ.comp continuous_snd)
    have h2 : MapsTo (fun p : X × ℝ => (p.1, φ p.2)) (S ×ˢ Icc (0:ℝ) 1) (S ×ˢ univ) :=
      fun p hp => ⟨hp.1, mem_univ _⟩
    exact ContinuousOn.comp hγ h1.continuousOn h2
  refine ⟨fun p => α p.1 (min (2*p.2) 1) + β p.1 (max (2*p.2-1) 0) - α p.1 1, ?_, ?_, ?_, ?_⟩
  · exact ((key hα ((continuous_const.mul continuous_id).min continuous_const)).add
      (key hβ (((continuous_const.mul continuous_id).sub continuous_const).max continuous_const))).sub
      (key hα continuous_const)
  · intro x hx
    simp only
    rw [max_eq_right (by norm_num), h x hx, add_sub_cancel_right, min_eq_left (by norm_num), mul_zero]
  · intro x hx
    simp only
    rw [min_eq_right (by norm_num), add_sub_cancel_left, max_eq_left (by norm_num)]
    norm_num
  · intro x hx s
    simp only
    rcases le_total s (1/2) with h1 | h1
    · left
      exact ⟨_, by rw [max_eq_right (by linarith), h x hx, add_sub_cancel_right]⟩
    · right
      exact ⟨_, by rw [min_eq_right (by linarith), add_sub_cancel_left]⟩

theorem case_id {k : ℕ} {g : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ)} (hg : HolQ g)
    (hq : ∀ z, qf z = 1 → qf (g z) = 1) (h : Hmt (Fg g) id) :
    ∃ F : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ), Differentiable ℂ F ∧ (∀ x, qf x = 1 → F x = g x) ∧
      ∀ z, qf (F z) = qf z := by
  obtain ⟨H, hHc, hH0, hH1, hH2⟩ := h.symm
  set α : (Fin (k+2) → ℂ) → ℝ → (Fin (k+2) → ℂ) := fun x t => toV (un (H (t, reV x))) with hα
  set β : (Fin (k+2) → ℂ) → ℝ → (Fin (k+2) → ℂ) := fun x t => rT t (g x) with hβ
  have hαβ : ∀ x ∈ KS (k+2), β x 0 = α x 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := KS_real hx
    have h3 := un_mem (reV_ne (hq x hx.2))
    simp only [hα, hβ]
    rw [rT_zero, hH2, Fg, show eu (reV x) = 1 from h2, one_smul, un_toV h2, h1, un_toV h3]
  have hαc : ContinuousOn (fun p : (Fin (k+2) → ℂ) × ℝ => α p.1 p.2) (KS (k+2) ×ˢ univ) := by
    refine continuous_toV.comp_continuousOn (un_continuousOn.comp
      (hHc.comp (continuous_snd.prodMk (continuous_reV.comp continuous_fst))).continuousOn ?_)
    intro p hp h0
    exact ES_ne (KS_real hp.1).2 (hH0 _ _ h0)
  have hβc : ContinuousOn (fun p : (Fin (k+2) → ℂ) × ℝ => β p.1 p.2) (KS (k+2) ×ˢ univ) := by
    have a1 : ContinuousOn (fun p : (Fin (k+2) → ℂ) × ℝ => g p.1) (KS (k+2) ×ˢ univ) :=
      ContinuousOn.comp (g := g) hg.cont continuousOn_fst fun p hp => hp.1.2
    have a2 : ContinuousOn (fun p : (Fin (k+2) → ℂ) × ℝ => (p.2, g p.1)) (KS (k+2) ×ˢ univ) :=
      continuousOn_snd.prodMk a1
    have a3 : MapsTo (fun p : (Fin (k+2) → ℂ) × ℝ => (p.2, g p.1)) (KS (k+2) ×ˢ univ)
        (univ ×ˢ {z | qf z = 1}) := fun p hp => ⟨mem_univ _, hq _ hp.1.2⟩
    have a4 := ContinuousOn.comp (rT_cont (k+2)) a2 a3
    exact a4
  have hαq : ∀ x ∈ KS (k+2), ∀ t, qf (α x t) = 1 := fun x hx t =>
    qf_toV (un_mem fun h0 => ES_ne (KS_real hx).2 (hH0 _ _ h0))
  have hβq : ∀ x ∈ KS (k+2), ∀ t, qf (β x t) = 1 := fun x hx t => rT_q _ (hq x hx.2)
  obtain ⟨K, hK1, hK2, hK3, hK4⟩ := glue_path hαc hβc hαβ
  refine final_ext hg hq (H := K) hK1 ?_ ?_ ?_
  · intro x hx s _
    rcases hK4 x hx s with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]; exact hαq x hx t
    · rw [ht]; exact hβq x hx t
  · intro x hx
    obtain ⟨h1, h2⟩ := KS_real hx
    rw [hK2 x hx]
    simp only [hα, hH1, id]
    rw [un_toV h2, h1]
  · intro x hx
    rw [hK3 x hx]
    exact rT_one (hq x hx.2)

theorem refl_refl {R : Type*} [InvolutiveNeg R] {n : ℕ} (x : Fin (n+1) → R) : refl (refl x) = x := by
  funext i
  by_cases h : i = Fin.last n <;> simp [refl, h]

theorem qf_refl {n : ℕ} (z : Fin (n+1) → ℂ) : qf (refl z) = qf z := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = Fin.last n <;> simp [refl, h]

theorem eu_refl {n : ℕ} (z : Fin (n+1) → ℝ) : eu (refl z) = eu z := by
  unfold eu
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = Fin.last n <;> simp [refl, h]

theorem refl_smul {n : ℕ} (r : ℝ) (z : Fin (n+1) → ℝ) : refl (r • z) = r • refl z := by
  funext i
  by_cases h : i = Fin.last n <;> simp [refl, h]

theorem differentiable_refl {n : ℕ} : Differentiable ℂ (refl : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ)) := by
  refine differentiable_pi.2 fun i => ?_
  by_cases h : i = Fin.last n
  · simpa [refl, h] using (differentiable_apply (𝕜 := ℂ) (Fin.last n)).neg
  · simpa [refl, h] using (differentiable_apply (𝕜 := ℂ) i)

theorem main_ge {k : ℕ} {g g' : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ)} (hg : HolQ g) (hg' : HolQ g')
    (hq : ∀ z, qf z = 1 → qf (g z) = 1) (hq' : ∀ z, qf z = 1 → qf (g' z) = 1)
    (hinv : ∀ z, qf z = 1 → g (g' z) = z) :
    ∃ F : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ), Differentiable ℂ F ∧ (∀ x, qf x = 1 → F x = g x) ∧
      ∀ z, qf (F z) = qf z := by
  rcases hopf (Fg_kn hg.cont hq) (Fg_kn hg'.cont hq') (Fg_comp hg.cont hq hg'.cont hq' hinv)
    with h | h
  · exact case_id hg hq h
  · have h1 : Fg (fun z => refl (g z)) = refl ∘ Fg g := by
      funext x
      simp only [Fg, Function.comp_apply, refl_smul]
      congr 1
      have : reV (refl (g (toV (un x)))) = refl (reV (g (toV (un x)))) := by
        funext i
        by_cases h : i = Fin.last _ <;> simp [reV, refl, h]
      have hu : ∀ w : Fin (k+2) → ℝ, un (refl w) = refl (un w) := fun w => by
        rw [un, un, eu_refl, refl_smul]
      rw [this, hu]
    have hrc : Continuous (refl : (Fin (k+2) → ℝ) → (Fin (k+2) → ℝ)) := by
      refine continuous_pi fun i => ?_
      by_cases h : i = Fin.last _
      · exact (continuous_apply (Fin.last _)).neg.congr fun x => by simp [refl, h]
      · simpa [refl, h] using (continuous_apply i)
    have h2 : Hmt (Fg (fun z => refl (g z))) id := by
      rw [h1]
      have h3 : Hmt (refl : (Fin (k+2) → ℝ) → (Fin (k+2) → ℝ)) refl := by
        refine Hmt.rfl' hrc fun x hx => ?_
        have := refl_refl x
        rw [hx] at this
        rw [← this]; funext i; simp [refl]
      have h4 := h3.comp h
      have h5 : (refl ∘ refl : (Fin (k+2) → ℝ) → (Fin (k+2) → ℝ)) = id := funext refl_refl
      rwa [h5] at h4
    obtain ⟨F, hF, he, hqF⟩ := case_id (g := fun z => refl (g z)) (by
      intro x hx
      obtain ⟨U, hU, hxU, F, hF, he⟩ := hg x hx
      exact ⟨U, hU, hxU, fun z => refl (F z), differentiable_refl.comp_differentiableOn hF,
        fun y hy hy' => by simp only [he y hy hy']⟩) (fun z hz => by rw [qf_refl, hq z hz]) h2
    refine ⟨fun z => refl (F z), differentiable_refl.comp hF, fun x hx => ?_, fun z => ?_⟩
    · simp only [he x hx, refl_refl]
    · rw [qf_refl, hqF]

end Oka

end PT7

section PU

open OMA.S_mo_145621 in
theorem Oka.main_one (g : Quadric 1 ≃ Quadric 1) :
    ∃ F : Space 1 → Space 1, Differentiable ℂ F ∧ Extends F g ∧
      ∀ z : Space 1, quadratic (F z) = quadratic z := by
  have hq : ∀ z : Space 1, quadratic z = z 0 ^ 2 := fun z => by simp [quadratic]
  have h1 : quadratic (fun _ : Fin 1 => (1:ℂ)) = 1 := by simp [hq]
  have h2 : quadratic (fun _ : Fin 1 => (-1:ℂ)) = 1 := by simp [hq]
  have hval : ∀ x : Quadric 1, x.val 0 = 1 ∨ x.val 0 = -1 := fun x =>
    mul_self_eq_one_iff.1 (by rw [← pow_two, ← hq]; exact x.2)
  have hext : ∀ x y : Quadric 1, x.val 0 = y.val 0 → x = y := by
    intro x y h
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]; exact h
  set p : Quadric 1 := ⟨_, h1⟩ with hp
  set m : Quadric 1 := ⟨_, h2⟩ with hm
  have hp0 : p.val 0 = 1 := rfl
  have hm0 : m.val 0 = -1 := rfl
  have hpm : p ≠ m := by
    intro h
    have : (1:ℂ) = -1 :=
      hp0.symm.trans ((congrArg (fun x : Quadric 1 => x.val 0) h).trans hm0)
    norm_num at this
  have hgne : (g m).val 0 ≠ (g p).val 0 := fun h => hpm (g.injective (hext _ _ h)).symm
  have hgm : (g m).val 0 = - (g p).val 0 := by
    rcases hval (g m) with h | h <;> rcases hval (g p) with h' | h' <;> rw [h, h'] at hgne ⊢ <;>
      simp at hgne ⊢
  refine ⟨fun z i => (g p).val 0 * z i, ?_, ?_, ?_⟩
  · exact differentiable_pi.2 fun i => (differentiable_apply i).const_mul _
  · intro x
    funext i
    rw [Subsingleton.elim i 0]
    simp only
    rcases hval x with h | h
    · rw [h, mul_one, hext x p h]
    · rw [h, hext x m h, hgm]; ring
  · intro z
    have : (g p).val 0 ^ 2 = 1 := by rw [← hq]; exact (g p).2
    rw [hq, hq]
    simp only
    rw [mul_pow, this, one_mul]

open OMA.S_mo_145621 in
theorem OMA.solution : type_of% @OMA.S_mo_145621.main := by
  intro n hn g hg
  obtain rfl | ⟨k, rfl⟩ : n = 1 ∨ ∃ k, n = k + 2 := by
    rcases n with _ | _ | k
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  · exact Oka.main_one g
  · classical
    let ex : (Quadric (k+2) → Quadric (k+2)) → Space (k+2) → Space (k+2) :=
      fun f z => if h : quadratic z = 1 then (f ⟨z, h⟩).val else z
    have hex : ∀ f z (h : quadratic z = 1), ex f z = (f ⟨z, h⟩).val := fun f z h => dif_pos h
    have hol : ∀ f, HolomorphicOnQuadric f → Oka.HolQ (ex f) := by
      intro f hf x hx
      obtain ⟨U, hU, hxU, F, hF, he⟩ := hf ⟨x, hx⟩
      exact ⟨U, hU, hxU, F, hF, fun y hy hy' => by rw [hex f y hy']; exact he ⟨y, hy'⟩ hy⟩
    have hq : ∀ f z, Oka.qf z = 1 → Oka.qf (ex f z) = 1 := by
      intro f z hz
      rw [hex f z hz]; exact (f ⟨z, hz⟩).2
    obtain ⟨F, hF, he, hqF⟩ := Oka.main_ge (hol g hg.1) (hol g.symm hg.2) (hq g) (hq g.symm) (by
      intro z hz
      have h1 := hex g.symm z hz
      have h2 := hq g.symm z hz
      rw [hex g _ h2]
      have h3 : (⟨ex g.symm z, h2⟩ : Quadric (k+2)) = g.symm ⟨z, hz⟩ := Subtype.ext h1
      rw [h3, Equiv.apply_symm_apply])
    refine ⟨F, hF, fun x => ?_, hqF⟩
    rw [he x.val x.2, hex g x.val x.2]

end PU

