import OMAStatements.S_mo_461119
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

open OMA.S_mo_461119
open MO461119 Set Metric Filter
open scoped UpperHalfPlane ComplexConjugate ENNReal BigOperators Topology

namespace OMA.P_mo_461119

lemma isOpen_halfPlane : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

lemma convex_halfPlane : Convex ℝ halfPlane := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).im
  have hx' : 0 < x.im := hx
  have hy' : 0 < y.im := hy
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    rw [hab, zero_mul, zero_add, one_mul]
    exact hy'
  · linarith [mul_pos ha' hx', mul_nonneg hb hy'.le]

lemma isConnected_halfPlane : IsConnected halfPlane :=
  ⟨⟨Complex.I, by change (0 : ℝ) < Complex.I.im; simp⟩, convex_halfPlane.isPreconnected⟩

lemma isOpen_halfPlaneProduct : IsOpen halfPlaneProduct :=
  isOpen_halfPlane.prod isOpen_halfPlane

lemma isConnected_halfPlaneProduct : IsConnected halfPlaneProduct :=
  isConnected_halfPlane.prod isConnected_halfPlane

lemma asHalfPlane_coe {z : ℂ} (hz : z ∈ halfPlane) : ((asHalfPlane z : ℍ) : ℂ) = z := by
  simp [asHalfPlane, hz]

lemma asHalfPlane_im {z : ℂ} (hz : z ∈ halfPlane) : (asHalfPlane z).im = z.im := by
  rw [UpperHalfPlane.im, asHalfPlane_coe hz]

lemma tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have h : 0 < Real.sinh (y - x) := Real.sinh_pos_iff.mpr (sub_pos.mpr hxy)
  rw [Real.sinh_sub] at h
  linarith

lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  exact Real.sinh_lt_cosh x

lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

lemma one_sub_ne_zero_of_mem_unitDisc {ζ : ℂ} (hζ : ζ ∈ unitDisc) : 1 - ζ ≠ 0 := by
  intro h
  have h1 : ζ = 1 := (sub_eq_zero.mp h).symm
  rw [unitDisc, mem_ball_zero_iff, h1, norm_one] at hζ
  exact lt_irrefl 1 hζ

lemma normSq_lt_one_of_mem_unitDisc {ζ : ℂ} (hζ : ζ ∈ unitDisc) : Complex.normSq ζ < 1 := by
  rw [unitDisc, mem_ball_zero_iff] at hζ
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg ζ]

lemma mem_unitDisc_of_normSq_lt_one {ζ : ℂ} (hζ : Complex.normSq ζ < 1) : ζ ∈ unitDisc := by
  rw [unitDisc, mem_ball_zero_iff]
  rw [Complex.normSq_eq_norm_sq] at hζ
  nlinarith [norm_nonneg ζ]

lemma uncayley_im (w ζ : ℂ) :
    (uncayley w ζ).im = w.im * (1 - Complex.normSq ζ) / Complex.normSq (1 - ζ) := by
  simp only [uncayley, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
    Complex.normSq_apply]
  ring

lemma uncayley_mem_halfPlane {w ζ : ℂ} (hw : w ∈ halfPlane) (hζ : ζ ∈ unitDisc) :
    uncayley w ζ ∈ halfPlane := by
  change 0 < (uncayley w ζ).im
  rw [uncayley_im]
  have h1 : 0 < w.im := hw
  have h2 : 0 < 1 - Complex.normSq ζ := sub_pos.mpr (normSq_lt_one_of_mem_unitDisc hζ)
  have h3 : 0 < Complex.normSq (1 - ζ) :=
    Complex.normSq_pos.mpr (one_sub_ne_zero_of_mem_unitDisc hζ)
  positivity

lemma differentiableOn_uncayley (w : ℂ) : DifferentiableOn ℂ (uncayley w) unitDisc := by
  intro ζ hζ
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold uncayley
  exact ((differentiableAt_const w).sub ((differentiableAt_const (conj w)).mul differentiableAt_id)).div
    ((differentiableAt_const 1).sub differentiableAt_id) (one_sub_ne_zero_of_mem_unitDisc hζ)

lemma uncayley_zero (w : ℂ) : uncayley w 0 = w := by
  simp [uncayley]

noncomputable def cayley (w z : ℂ) : ℂ := (z - w) / (z - conj w)

lemma sub_conj_ne_zero_of_mem_halfPlane {w z : ℂ} (hw : w ∈ halfPlane) (hz : z ∈ halfPlane) :
    z - conj w ≠ 0 := by
  intro h
  have him : (z - conj w).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add] at him
  have hw' : 0 < w.im := hw
  have hz' : 0 < z.im := hz
  linarith

lemma norm_cayley_eq_tanh {w z : ℂ} (hw : w ∈ halfPlane) (hz : z ∈ halfPlane) :
    ‖cayley w z‖ = Real.tanh (dist (asHalfPlane z) (asHalfPlane w) / 2) := by
  rw [UpperHalfPlane.tanh_half_dist, asHalfPlane_coe hz, asHalfPlane_coe hw]
  simp [cayley, Complex.dist_eq]

lemma cayley_mem_unitDisc {w z : ℂ} (hw : w ∈ halfPlane) (hz : z ∈ halfPlane) :
    cayley w z ∈ unitDisc := by
  rw [unitDisc, mem_ball_zero_iff, norm_cayley_eq_tanh hw hz]
  exact tanh_lt_one _

lemma differentiableOn_cayley {w : ℂ} (hw : w ∈ halfPlane) :
    DifferentiableOn ℂ (cayley w) halfPlane := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold cayley
  exact (differentiableAt_id.sub (differentiableAt_const w)).div
    (differentiableAt_id.sub (differentiableAt_const (conj w)))
    (sub_conj_ne_zero_of_mem_halfPlane hw hz)

lemma cayley_self (w : ℂ) : cayley w w = 0 := by
  simp [cayley]

lemma uncayley_cayley {w z : ℂ} (hw : w ∈ halfPlane) (hz : z ∈ halfPlane) :
    uncayley w (cayley w z) = z := by
  have h1 : z - conj w ≠ 0 := sub_conj_ne_zero_of_mem_halfPlane hw hz
  have h2 : w - conj w ≠ 0 := sub_conj_ne_zero_of_mem_halfPlane hw hw
  unfold uncayley cayley
  field_simp [h1, h2]
  ring

noncomputable def mobius (a ζ : ℂ) : ℂ := (ζ + a) / (1 + conj a * ζ)

lemma mobius_denom_ne_zero {a ζ : ℂ} (ha : a ∈ unitDisc) (hζ : ζ ∈ unitDisc) :
    1 + conj a * ζ ≠ 0 := by
  intro h
  have h1 : ‖conj a * ζ‖ = 1 := by
    have : conj a * ζ = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  rw [unitDisc, mem_ball_zero_iff] at ha hζ
  have : ‖a‖ * ‖ζ‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg ζ]
  linarith

lemma mobius_mem_unitDisc {a ζ : ℂ} (ha : a ∈ unitDisc) (hζ : ζ ∈ unitDisc) :
    mobius a ζ ∈ unitDisc := by
  apply mem_unitDisc_of_normSq_lt_one
  unfold mobius
  rw [map_div₀]
  have hd : 0 < Complex.normSq (1 + conj a * ζ) :=
    Complex.normSq_pos.mpr (mobius_denom_ne_zero ha hζ)
  rw [div_lt_one hd]
  have hdiff : Complex.normSq (1 + conj a * ζ) - Complex.normSq (ζ + a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq ζ) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have hpos : 0 < (1 - Complex.normSq a) * (1 - Complex.normSq ζ) :=
    mul_pos (sub_pos.mpr (normSq_lt_one_of_mem_unitDisc ha))
      (sub_pos.mpr (normSq_lt_one_of_mem_unitDisc hζ))
  linarith

lemma differentiableOn_mobius {a : ℂ} (ha : a ∈ unitDisc) :
    DifferentiableOn ℂ (mobius a) unitDisc := by
  intro ζ hζ
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold mobius
  exact (differentiableAt_id.add (differentiableAt_const a)).div
    ((differentiableAt_const 1).add ((differentiableAt_const (conj a)).mul differentiableAt_id))
    (mobius_denom_ne_zero ha hζ)

lemma mobius_zero (a : ℂ) : mobius a 0 = a := by
  simp [mobius]

lemma mobius_neg_mem {a : ℂ} (ha : a ∈ unitDisc) : -a ∈ unitDisc := by
  simpa [unitDisc, mem_ball_zero_iff] using ha

lemma mobius_comp_neg {a ζ : ℂ} (ha : a ∈ unitDisc) (hζ : ζ ∈ unitDisc) :
    mobius a (mobius (-a) ζ) = ζ := by
  have h1 : 1 - conj a * ζ ≠ 0 := by
    have h := mobius_denom_ne_zero (mobius_neg_mem ha) hζ
    simpa [map_neg, sub_eq_add_neg] using h
  have h2 : (1 : ℂ) - a * conj a ≠ 0 := by
    intro h
    have hre : ((1 : ℂ) - a * conj a).re = 0 := by rw [h]; simp
    have hns : (a * conj a).re = Complex.normSq a := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.one_re, hns] at hre
    linarith [normSq_lt_one_of_mem_unitDisc ha]
  have hden2 : 1 + conj a * ((ζ - a) / (1 - conj a * ζ)) ≠ 0 := by
    have h := mobius_denom_ne_zero ha (mobius_mem_unitDisc (mobius_neg_mem ha) hζ)
    simpa [mobius, map_neg, sub_eq_add_neg] using h
  unfold mobius
  simp only [map_neg, neg_mul, ← sub_eq_add_neg]
  rw [div_eq_iff hden2]
  have h1' : 1 - ζ * conj a ≠ 0 := by rwa [mul_comm]
  field_simp [h1, h1']
  ring

lemma tanh_half_poincare (a b : ↥unitDisc) :
    Real.tanh (poincare a b / 2) = ‖mobius (-a.1) b.1‖ := by
  unfold poincare fromUnitDisc
  have haI : uncayley Complex.I a.1 ∈ halfPlane :=
    uncayley_mem_halfPlane (by change (0 : ℝ) < Complex.I.im; simp) a.2
  have hbI : uncayley Complex.I b.1 ∈ halfPlane :=
    uncayley_mem_halfPlane (by change (0 : ℝ) < Complex.I.im; simp) b.2
  rw [UpperHalfPlane.tanh_half_dist, asHalfPlane_coe haI, asHalfPlane_coe hbI]
  have h1a : 1 - a.1 ≠ 0 := one_sub_ne_zero_of_mem_unitDisc a.2
  have h1b : 1 - b.1 ≠ 0 := one_sub_ne_zero_of_mem_unitDisc b.2
  have h1bc : 1 - conj b.1 ≠ 0 := by
    intro h
    apply h1b
    have := congr_arg conj h
    simpa using this
  have hnum : uncayley Complex.I a.1 - uncayley Complex.I b.1 =
      2 * Complex.I * (a.1 - b.1) / ((1 - a.1) * (1 - b.1)) := by
    unfold uncayley
    simp only [Complex.conj_I]
    field_simp [h1a, h1b]
    ring
  have hden : uncayley Complex.I a.1 - conj (uncayley Complex.I b.1) =
      2 * Complex.I * (1 - a.1 * conj b.1) / ((1 - a.1) * (1 - conj b.1)) := by
    unfold uncayley
    simp only [map_div₀, map_sub, map_mul, map_one, map_neg, Complex.conj_I, neg_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    field_simp [h1a, h1bc]
    ring
  rw [Complex.dist_eq, Complex.dist_eq, hnum, hden]
  simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hnorm_b : ‖1 - conj b.1‖ = ‖1 - b.1‖ := by
    have : 1 - conj b.1 = conj (1 - b.1) := by simp
    rw [this, Complex.norm_conj]
  have hnorm_ab : ‖a.1 - b.1‖ = ‖b.1 + -a.1‖ := by
    rw [← norm_neg]
    congr 1
    ring
  have hnorm_den : ‖1 - a.1 * conj b.1‖ = ‖1 + conj (-a.1) * b.1‖ := by
    have : 1 + conj (-a.1) * b.1 = conj (1 - a.1 * conj b.1) := by
      simp [mul_comm, sub_eq_add_neg]
    rw [this, Complex.norm_conj]
  rw [hnorm_b, hnorm_ab, hnorm_den]
  have h1a' : ‖1 - a.1‖ ≠ 0 := norm_ne_zero_iff.mpr h1a
  have h1b' : ‖1 - b.1‖ ≠ 0 := norm_ne_zero_iff.mpr h1b
  unfold mobius
  rw [norm_div]
  field_simp [h1a', h1b']

lemma schwarz_pick_halfPlane {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f unitDisc)
    (hm : MapsTo f unitDisc halfPlane) (a b : ↥unitDisc) :
    dist (asHalfPlane (f a.1)) (asHalfPlane (f b.1)) ≤ poincare a b := by
  let h : ℂ → ℂ := fun ζ => cayley (f a.1) (f (mobius a.1 ζ))
  have hfa : f a.1 ∈ halfPlane := hm a.2
  have hdiff : DifferentiableOn ℂ h (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (f ∘ mobius a.1) unitDisc :=
      hd.comp (differentiableOn_mobius a.2) (fun ζ hζ => mobius_mem_unitDisc a.2 hζ)
    have h2 : MapsTo (f ∘ mobius a.1) unitDisc halfPlane :=
      fun ζ hζ => hm (mobius_mem_unitDisc a.2 hζ)
    exact (differentiableOn_cayley hfa).comp h1 h2
  have hmaps : MapsTo h (ball 0 1) (closedBall 0 1) := by
    intro ζ hζ
    have hmem : h ζ ∈ unitDisc := cayley_mem_unitDisc hfa (hm (mobius_mem_unitDisc a.2 hζ))
    exact ball_subset_closedBall hmem
  have h0 : h 0 = 0 := by
    simp [h, mobius_zero, cayley_self]
  have hζ : mobius (-a.1) b.1 ∈ unitDisc := mobius_mem_unitDisc (mobius_neg_mem a.2) b.2
  have hnorm : ‖h (mobius (-a.1) b.1)‖ ≤ ‖mobius (-a.1) b.1‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hdiff hmaps h0 (by simpa [unitDisc, mem_ball_zero_iff] using hζ)
  have hval : h (mobius (-a.1) b.1) = cayley (f a.1) (f b.1) := by
    simp [h, mobius_comp_neg a.2 b.2]
  rw [hval, norm_cayley_eq_tanh hfa (hm b.2), ← tanh_half_poincare a b] at hnorm
  have hle : dist (asHalfPlane (f b.1)) (asHalfPlane (f a.1)) / 2 ≤ poincare a b / 2 :=
    tanh_strictMono.le_iff_le.mp hnorm
  rw [dist_comm] at hle
  linarith

lemma dist_le_of_discChain {x y : Point} {l : ℝ} (h : DiscChain halfPlaneProduct x y l) :
    max (dist (asHalfPlane x.1) (asHalfPlane y.1)) (dist (asHalfPlane x.2) (asHalfPlane y.2)) ≤ l := by
  induction h with
  | nil p => simp
  | @cons f hf a b z l tail ih =>
    have hf1 : DifferentiableOn ℂ (Prod.fst ∘ f) unitDisc :=
      differentiable_fst.comp_differentiableOn hf.1
    have hf2 : DifferentiableOn ℂ (Prod.snd ∘ f) unitDisc :=
      differentiable_snd.comp_differentiableOn hf.1
    have hm1 : MapsTo (Prod.fst ∘ f) unitDisc halfPlane := fun ζ hζ => (hf.2 hζ).1
    have hm2 : MapsTo (Prod.snd ∘ f) unitDisc halfPlane := fun ζ hζ => (hf.2 hζ).2
    have hsp1 := schwarz_pick_halfPlane hf1 hm1 a b
    have hsp2 := schwarz_pick_halfPlane hf2 hm2 a b
    dsimp only [Function.comp_apply] at hsp1 hsp2
    have h1 := dist_triangle (asHalfPlane (f a.1).1) (asHalfPlane (f b.1).1) (asHalfPlane z.1)
    have h2 := dist_triangle (asHalfPlane (f a.1).2) (asHalfPlane (f b.1).2) (asHalfPlane z.2)
    have ih1 : dist (asHalfPlane (f b.1).1) (asHalfPlane z.1) ≤ l := le_trans (le_max_left _ _) ih
    have ih2 : dist (asHalfPlane (f b.1).2) (asHalfPlane z.2) ≤ l := le_trans (le_max_right _ _) ih
    exact max_le (by linarith) (by linarith)

lemma discChain_max_dist {x y : Point} (hx : x ∈ halfPlaneProduct) (hy : y ∈ halfPlaneProduct) :
    DiscChain halfPlaneProduct x y
      (max (dist (asHalfPlane x.1) (asHalfPlane y.1)) (dist (asHalfPlane x.2) (asHalfPlane y.2))) := by
  set d₁ := dist (asHalfPlane x.1) (asHalfPlane y.1)
  set d₂ := dist (asHalfPlane x.2) (asHalfPlane y.2)
  set d := max d₁ d₂
  have hd_nonneg : 0 ≤ d := le_trans dist_nonneg (le_max_left d₁ d₂)
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hdpos
  · have h1 : d₁ = 0 := le_antisymm (le_trans (le_max_left d₁ d₂) hd0.symm.le) dist_nonneg
    have h2 : d₂ = 0 := le_antisymm (le_trans (le_max_right d₁ d₂) hd0.symm.le) dist_nonneg
    have hx1y1 : x.1 = y.1 := by
      have := dist_eq_zero.mp h1
      rw [← asHalfPlane_coe hx.1, ← asHalfPlane_coe hy.1, this]
    have hx2y2 : x.2 = y.2 := by
      have := dist_eq_zero.mp h2
      rw [← asHalfPlane_coe hx.2, ← asHalfPlane_coe hy.2, this]
    have hxy : x = y := Prod.ext hx1y1 hx2y2
    rw [← hd0, hxy]
    exact DiscChain.nil y
  · set r : ℝ := Real.tanh (d / 2)
    have hr_pos : 0 < r := tanh_pos_of_pos (half_pos hdpos)
    have hr_lt : r < 1 := tanh_lt_one (d / 2)
    set c₁ : ℂ := cayley x.1 y.1
    set c₂ : ℂ := cayley x.2 y.2
    have hc1_le : ‖c₁‖ ≤ r := by
      rw [norm_cayley_eq_tanh hx.1 hy.1, dist_comm]
      exact tanh_strictMono.monotone (by linarith [le_max_left d₁ d₂])
    have hc2_le : ‖c₂‖ ≤ r := by
      rw [norm_cayley_eq_tanh hx.2 hy.2, dist_comm]
      exact tanh_strictMono.monotone (by linarith [le_max_right d₁ d₂])
    let f : ℂ → Point := fun ζ =>
      (uncayley x.1 ((c₁ / (r : ℂ)) * ζ), uncayley x.2 ((c₂ / (r : ℂ)) * ζ))
    have hscale1 : MapsTo (fun ζ => (c₁ / (r : ℂ)) * ζ) unitDisc unitDisc := by
      intro ζ hζ
      rw [unitDisc, mem_ball_zero_iff] at hζ ⊢
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hdiv : ‖c₁‖ / r ≤ 1 := (div_le_one hr_pos).mpr hc1_le
      nlinarith [norm_nonneg ζ]
    have hscale2 : MapsTo (fun ζ => (c₂ / (r : ℂ)) * ζ) unitDisc unitDisc := by
      intro ζ hζ
      rw [unitDisc, mem_ball_zero_iff] at hζ ⊢
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hdiv : ‖c₂‖ / r ≤ 1 := (div_le_one hr_pos).mpr hc2_le
      nlinarith [norm_nonneg ζ]
    have hf : IsDisc halfPlaneProduct f := by
      refine ⟨?_, ?_⟩
      · refine DifferentiableOn.prodMk ?_ ?_
        · exact (differentiableOn_uncayley x.1).comp
            ((differentiableOn_const _).mul differentiableOn_id) hscale1
        · exact (differentiableOn_uncayley x.2).comp
            ((differentiableOn_const _).mul differentiableOn_id) hscale2
      · intro ζ hζ
        exact ⟨uncayley_mem_halfPlane hx.1 (hscale1 hζ), uncayley_mem_halfPlane hx.2 (hscale2 hζ)⟩
    have h0_mem : (0 : ℂ) ∈ unitDisc := by simp [unitDisc]
    have hr_mem : (r : ℂ) ∈ unitDisc := by
      rw [unitDisc, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt
    have hf0 : f 0 = x := by
      simp [f, uncayley_zero]
    have hfr : f (r : ℂ) = y := by
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      simp only [f, div_mul_cancel₀ _ hr0, c₁, c₂, uncayley_cayley hx.1 hy.1,
        uncayley_cayley hx.2 hy.2]
    have hpoinc : poincare ⟨0, h0_mem⟩ ⟨(r : ℂ), hr_mem⟩ = d := by
      have ht := tanh_half_poincare ⟨0, h0_mem⟩ ⟨(r : ℂ), hr_mem⟩
      simp only [neg_zero, map_zero, zero_mul, add_zero, div_one, mobius, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le] at ht
      have heq : poincare ⟨0, h0_mem⟩ ⟨(r : ℂ), hr_mem⟩ / 2 = d / 2 :=
        tanh_strictMono.injective ht
      linarith
    have hchain := DiscChain.cons f hf ⟨0, h0_mem⟩ ⟨(r : ℂ), hr_mem⟩ (DiscChain.nil (f (r : ℂ)))
    rw [hf0, hfr, hpoinc, add_zero] at hchain
    exact hchain

lemma kobayashi_halfPlaneProduct {x y : Point} (hx : x ∈ halfPlaneProduct)
    (hy : y ∈ halfPlaneProduct) :
    kobayashi halfPlaneProduct x y =
      max (dist (asHalfPlane x.1) (asHalfPlane y.1)) (dist (asHalfPlane x.2) (asHalfPlane y.2)) := by
  unfold kobayashi
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨_, fun l hl => dist_le_of_discChain hl⟩ (discChain_max_dist hx hy)
  · exact le_csInf ⟨_, discChain_max_dist hx hy⟩ (fun l hl => dist_le_of_discChain hl)

def witnessF (p : Point) : Point := (p.1, -conj p.2)

lemma neg_conj_mem_halfPlane {z : ℂ} (hz : z ∈ halfPlane) : -conj z ∈ halfPlane := by
  change 0 < (-conj z).im
  change 0 < z.im at hz
  simpa [Complex.neg_im, Complex.conj_im] using hz

lemma dist_neg_conj {z w : ℂ} (hz : z ∈ halfPlane) (hw : w ∈ halfPlane) :
    dist (asHalfPlane (-conj z)) (asHalfPlane (-conj w)) =
      dist (asHalfPlane z) (asHalfPlane w) := by
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq,
    asHalfPlane_coe (neg_conj_mem_halfPlane hz), asHalfPlane_coe (neg_conj_mem_halfPlane hw),
    asHalfPlane_coe hz, asHalfPlane_coe hw,
    asHalfPlane_im (neg_conj_mem_halfPlane hz), asHalfPlane_im (neg_conj_mem_halfPlane hw),
    asHalfPlane_im hz, asHalfPlane_im hw]
  have himz : (-conj z).im = z.im := by simp
  have himw : (-conj w).im = w.im := by simp
  have hdist : dist (-conj z) (-conj w) = dist z w := by
    rw [Complex.dist_eq, Complex.dist_eq]
    have hsub : -conj z - -conj w = conj (w - z) := by simp [sub_eq_add_neg, add_comm]
    rw [hsub, Complex.norm_conj, norm_sub_rev]
  rw [himz, himw, hdist]

lemma witnessF_bijOn : BijOn witnessF halfPlaneProduct halfPlaneProduct := by
  refine ⟨fun p hp => ⟨hp.1, neg_conj_mem_halfPlane hp.2⟩, ?_, ?_⟩
  · intro p _ q _ h
    have h1 : p.1 = q.1 := by simpa [witnessF] using congr_arg Prod.fst h
    have h2 : -conj p.2 = -conj q.2 := by simpa [witnessF] using congr_arg Prod.snd h
    have h2' : p.2 = q.2 := by
      have := congr_arg (fun z => -conj z) h2
      simpa using this
    exact Prod.ext h1 h2'
  · intro p hp
    refine ⟨witnessF p, ⟨hp.1, neg_conj_mem_halfPlane hp.2⟩, ?_⟩
    simp [witnessF]

lemma witnessF_kobayashi {x y : Point} (hx : x ∈ halfPlaneProduct) (hy : y ∈ halfPlaneProduct) :
    kobayashi halfPlaneProduct (witnessF x) (witnessF y) = kobayashi halfPlaneProduct x y := by
  have hFx : witnessF x ∈ halfPlaneProduct := ⟨hx.1, neg_conj_mem_halfPlane hx.2⟩
  have hFy : witnessF y ∈ halfPlaneProduct := ⟨hy.1, neg_conj_mem_halfPlane hy.2⟩
  rw [kobayashi_halfPlaneProduct hFx hFy, kobayashi_halfPlaneProduct hx hy]
  simp only [witnessF, dist_neg_conj hx.2 hy.2]

lemma witnessF_preserves : PreservesKobayashiLength halfPlaneProduct halfPlaneProduct witnessF := by
  intro a b g hg
  unfold kobayashiLength
  congr 1; ext n
  congr 1; ext t
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact witnessF_kobayashi (hg (t.1 i.castSucc)) (hg (t.1 i.succ))

noncomputable def witnessD (ζ : ℂ) : Point := (uncayley Complex.I ζ, uncayley Complex.I ζ)

lemma witnessD_isComplexGeodesic : IsComplexGeodesic halfPlaneProduct witnessD := by
  have hI : Complex.I ∈ halfPlane := by change (0 : ℝ) < Complex.I.im; simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (differentiableOn_uncayley Complex.I).prodMk (differentiableOn_uncayley Complex.I)
  · intro ζ hζ
    exact ⟨uncayley_mem_halfPlane hI hζ, uncayley_mem_halfPlane hI hζ⟩
  · intro a b
    have ha : witnessD a.1 ∈ halfPlaneProduct :=
      ⟨uncayley_mem_halfPlane hI a.2, uncayley_mem_halfPlane hI a.2⟩
    have hb : witnessD b.1 ∈ halfPlaneProduct :=
      ⟨uncayley_mem_halfPlane hI b.2, uncayley_mem_halfPlane hI b.2⟩
    rw [kobayashi_halfPlaneProduct ha hb]
    simp [witnessD, poincare, fromUnitDisc]

noncomputable def witnessG0 (t : ℝ) : Point :=
  ((Real.exp t : ℂ) * Complex.I, (Real.exp t : ℂ) * Complex.I)

noncomputable def witnessG1 (t : ℝ) : Point :=
  (1 + (Real.exp t : ℂ) * Complex.I, 1 + (Real.exp t : ℂ) * Complex.I)

lemma vertical_mem_halfPlane (a t : ℝ) : (a : ℂ) + (Real.exp t : ℂ) * Complex.I ∈ halfPlane := by
  change 0 < ((a : ℂ) + (Real.exp t : ℂ) * Complex.I).im
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  exact Real.exp_pos t

lemma vertical_dist (a s t : ℝ) :
    dist (asHalfPlane ((a : ℂ) + (Real.exp s : ℂ) * Complex.I))
      (asHalfPlane ((a : ℂ) + (Real.exp t : ℂ) * Complex.I)) = dist s t := by
  have hs := vertical_mem_halfPlane a s
  have ht := vertical_mem_halfPlane a t
  have hre : (asHalfPlane ((a : ℂ) + (Real.exp s : ℂ) * Complex.I)).re =
      (asHalfPlane ((a : ℂ) + (Real.exp t : ℂ) * Complex.I)).re := by
    rw [UpperHalfPlane.re, UpperHalfPlane.re, asHalfPlane_coe hs, asHalfPlane_coe ht]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
  rw [UpperHalfPlane.dist_of_re_eq hre, asHalfPlane_im hs, asHalfPlane_im ht]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Real.log_exp]

lemma witnessG0_isRealGeodesic : IsRealGeodesic halfPlaneProduct witnessG0 := by
  have hmem : ∀ t, witnessG0 t ∈ halfPlaneProduct := fun t => by
    have h := vertical_mem_halfPlane 0 t
    simp only [Complex.ofReal_zero, zero_add] at h
    exact ⟨h, h⟩
  refine ⟨hmem, fun s t => ?_⟩
  rw [kobayashi_halfPlaneProduct (hmem s) (hmem t)]
  have h := vertical_dist 0 s t
  simp only [Complex.ofReal_zero, zero_add] at h
  simp only [witnessG0, h, max_self]

lemma witnessG1_isRealGeodesic : IsRealGeodesic halfPlaneProduct witnessG1 := by
  have hmem : ∀ t, witnessG1 t ∈ halfPlaneProduct := fun t => by
    have h := vertical_mem_halfPlane 1 t
    simp only [Complex.ofReal_one] at h
    exact ⟨h, h⟩
  refine ⟨hmem, fun s t => ?_⟩
  rw [kobayashi_halfPlaneProduct (hmem s) (hmem t)]
  have h := vertical_dist 1 s t
  simp only [Complex.ofReal_one] at h
  simp only [witnessG1, h, max_self]

lemma witnessG0_ne_witnessG1 : witnessG0 ≠ witnessG1 := by
  intro h
  have h0 := congr_fun h 0
  have hre := congr_arg (fun p : Point => p.1.re) h0
  simp [witnessG0, witnessG1] at hre

lemma witnessG0_runsIn : RunsIn witnessG0 witnessD := by
  intro t
  have hI : Complex.I ∈ halfPlane := by change (0 : ℝ) < Complex.I.im; simp
  have ht : (Real.exp t : ℂ) * Complex.I ∈ halfPlane := by
    have h := vertical_mem_halfPlane 0 t
    simp only [Complex.ofReal_zero, zero_add] at h
    exact h
  refine ⟨cayley Complex.I ((Real.exp t : ℂ) * Complex.I), cayley_mem_unitDisc hI ht, ?_⟩
  simp only [witnessG0, witnessD, uncayley_cayley hI ht]

lemma witnessG1_runsIn : RunsIn witnessG1 witnessD := by
  intro t
  have hI : Complex.I ∈ halfPlane := by change (0 : ℝ) < Complex.I.im; simp
  have ht : 1 + (Real.exp t : ℂ) * Complex.I ∈ halfPlane := by
    have h := vertical_mem_halfPlane 1 t
    simp only [Complex.ofReal_one] at h
    exact h
  refine ⟨cayley Complex.I (1 + (Real.exp t : ℂ) * Complex.I), cayley_mem_unitDisc hI ht, ?_⟩
  simp only [witnessG1, witnessD, uncayley_cayley hI ht]

lemma witnessF_witnessG0 (t : ℝ) : witnessF (witnessG0 t) = witnessG0 t := by
  simp only [witnessF, witnessG0, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]

lemma no_common_geodesic :
    ¬ ∃ e, IsComplexGeodesic halfPlaneProduct e ∧
      RunsIn (witnessF ∘ witnessG0) e ∧ RunsIn (witnessF ∘ witnessG1) e := by
  rintro ⟨e, he, h0, h1⟩
  choose z hz_mem hz_eq using h0
  let z0 : ℂ := z 0
  have hz0 : z0 ∈ unitDisc := hz_mem 0
  let a : ℕ → ℂ := fun n => z (1 / (n + 1 : ℝ))
  have ha_mem : ∀ n, a n ∈ unitDisc := fun n => hz_mem _
  have ha_ne : ∀ n, a n ≠ z0 := by
    intro n heq
    have hval := congr_arg e heq
    change e (z (1 / (n + 1 : ℝ))) = e (z 0) at hval
    rw [← hz_eq (1 / (n + 1 : ℝ)), ← hz_eq 0] at hval
    simp only [Function.comp_apply, witnessF_witnessG0, witnessG0] at hval
    have him : ((Real.exp (1 / (n + 1 : ℝ)) : ℂ) * Complex.I).im =
        ((Real.exp 0 : ℂ) * Complex.I).im := congr_arg (fun p : Point => p.1.im) hval
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at him
    have harg : (1 : ℝ) / (n + 1 : ℝ) = 0 := Real.exp_injective him
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  have ha_poinc : ∀ n, poincare ⟨z0, hz0⟩ ⟨a n, ha_mem n⟩ = 1 / (n + 1 : ℝ) := by
    intro n
    rw [← he.2 ⟨z0, hz0⟩ ⟨a n, ha_mem n⟩]
    have hez0 : e z0 = witnessG0 0 := by
      simpa [z0, witnessF_witnessG0] using (hz_eq 0).symm
    have hean : e (a n) = witnessG0 (1 / (n + 1 : ℝ)) := by
      simpa [a, witnessF_witnessG0] using (hz_eq (1 / (n + 1 : ℝ))).symm
    rw [hez0, hean, witnessG0_isRealGeodesic.2 0 (1 / (n + 1 : ℝ)), Real.dist_eq, zero_sub,
      abs_neg, abs_of_pos (by positivity)]
  have hmob_tendsto : Tendsto (fun n => mobius (-z0) (a n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ => ‖mobius (-z0) (a n)‖) =
        fun n : ℕ => Real.tanh ((1 / ((n : ℝ) + 1)) / 2) := by
      ext n
      rw [← tanh_half_poincare ⟨z0, hz0⟩ ⟨a n, ha_mem n⟩, ha_poinc n]
    rw [hnorm]
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) / 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 : ℝ)
    have h2 : Continuous Real.tanh := by
      have htanh : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [htanh]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
    simpa [Function.comp_def, Real.tanh_zero] using (h2.tendsto 0).comp h1
  have ha_tendsto : Tendsto a atTop (𝓝 z0) := by
    have hcont : ContinuousAt (mobius z0) 0 :=
      (differentiableOn_mobius hz0).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (by simp [unitDisc]))
    have hcomp : Tendsto (fun n => mobius z0 (mobius (-z0) (a n))) atTop (𝓝 (mobius z0 0)) :=
      hcont.tendsto.comp hmob_tendsto
    rw [mobius_zero] at hcomp
    refine hcomp.congr fun n => ?_
    exact mobius_comp_neg hz0 (ha_mem n)
  have ha_within : Tendsto a atTop (𝓝[≠] z0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto
      (Eventually.of_forall fun n => ha_ne n)
  have hfreq : ∃ᶠ w in 𝓝[≠] z0, (Prod.fst ∘ e) w = (Prod.snd ∘ e) w := by
    refine ha_within.frequently ?_
    refine Eventually.frequently (Eventually.of_forall fun n => ?_)
    have hean : e (a n) = witnessG0 (1 / (n + 1 : ℝ)) := by
      simpa [a, witnessF_witnessG0] using (hz_eq (1 / (n + 1 : ℝ))).symm
    simp [hean, witnessG0]
  have hf1 : AnalyticOnNhd ℂ (Prod.fst ∘ e) unitDisc :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
      (differentiable_fst.comp_differentiableOn he.1.1)
  have hf2 : AnalyticOnNhd ℂ (Prod.snd ∘ e) unitDisc :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
      (differentiable_snd.comp_differentiableOn he.1.1)
  have heqOn : EqOn (Prod.fst ∘ e) (Prod.snd ∘ e) unitDisc :=
    hf1.eqOn_of_preconnected_of_frequently_eq hf2 (convex_ball (0 : ℂ) 1).isPreconnected hz0 hfreq
  obtain ⟨w, hw_mem, hw_eq⟩ := h1 0
  have h12 : (e w).1 = (e w).2 := heqOn hw_mem
  rw [← hw_eq] at h12
  simp only [Function.comp_apply, witnessF, witnessG1, map_add, map_one, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_add, neg_neg] at h12
  have hre := congr_arg Complex.re h12
  simp at hre
  linarith

end OMA.P_mo_461119

theorem OMA.solution : type_of% @OMA.S_mo_461119.main := by
  refine ⟨OMA.P_mo_461119.isOpen_halfPlaneProduct, OMA.P_mo_461119.isConnected_halfPlaneProduct,
    OMA.P_mo_461119.witnessF, OMA.P_mo_461119.witnessG0, OMA.P_mo_461119.witnessG1,
    OMA.P_mo_461119.witnessD,
    OMA.P_mo_461119.witnessF_bijOn, OMA.P_mo_461119.witnessF_preserves,
    OMA.P_mo_461119.witnessG0_isRealGeodesic, OMA.P_mo_461119.witnessG1_isRealGeodesic,
    OMA.P_mo_461119.witnessG0_ne_witnessG1, OMA.P_mo_461119.witnessD_isComplexGeodesic,
    OMA.P_mo_461119.witnessG0_runsIn, OMA.P_mo_461119.witnessG1_runsIn,
    OMA.P_mo_461119.no_common_geodesic⟩
