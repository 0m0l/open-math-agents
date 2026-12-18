import OMAStatements.S_mo_461054
import Mathlib

-- Problem: Can a square be partitioned into mutually non-congruent triangles all of same area and perimeter?
-- Statement: statements/mo-461054.lean (declaration OMA.S_mo_461054.main)
-- Credit: @mjkang-estrella
-- Proof outline: angle counting via local area densities (each tile's angle at a point is read
-- off from the area of its intersection with small discs), the Kupavskii-Pach-Tardos side
-- charging (arXiv:1711.04504, Theorem 6) for the counting inequality, Heron's formula for
-- the congruence step, and an edge-midpoint argument for the triangle case.

open MeasureTheory Set Metric Filter Topology Real

noncomputable section

namespace Tri461054

/-- cross product (twice the signed area) -/
def cr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- twice the signed area of a triangle -/
def D (T : Fin 3 → ℂ) : ℝ := cr (T 1 - T 0) (T 2 - T 0)

/-- barycentric coordinate -/
def bc (T : Fin 3 → ℂ) (j : Fin 3) (x : ℂ) : ℝ := cr (T (j + 1) - x) (T (j + 2) - x) / D T

/-- linear part of the barycentric coordinate -/
def lin (T : Fin 3 → ℂ) (j : Fin 3) (y : ℂ) : ℝ := cr (T (j + 2) - T (j + 1)) y / D T

def hull (T : Fin 3 → ℂ) : Set ℂ := convexHull ℝ (Set.range T)

lemma cr_self (u : ℂ) : cr u u = 0 := by unfold cr; ring

lemma cr_anti (u v : ℂ) : cr u v = - cr v u := by unfold cr; ring

lemma abs_cr_le (u v : ℂ) : |cr u v| ≤ ‖u‖ * ‖v‖ := by
  unfold cr
  rw [abs_le]
  have h1 : (u.re * v.im - u.im * v.re) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (u.re * v.re + u.im * v.im)]
  have h0 : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  constructor <;> nlinarith [sq_nonneg (u.re * v.im - u.im * v.re + ‖u‖ * ‖v‖),
    sq_nonneg (u.re * v.im - u.im * v.re - ‖u‖ * ‖v‖)]

lemma D_ne_zero_of_ai {T : Fin 3 → ℂ} (h : AffineIndependent ℝ T) : D T ≠ 0 := by
  intro hD
  rw [affineIndependent_iff] at h
  unfold D cr at hD
  set u := T 1 - T 0
  set v := T 2 - T 0
  have key : ∀ a b : ℝ, (a : ℂ) * u + (b : ℂ) * v = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have := h Finset.univ ![-(a + b), a, b] (by simp [Fin.sum_univ_three])
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.real_smul]
        rw [← hab]; simp only [u, v]; push_cast; ring)
    exact ⟨this 1 (by simp), this 2 (by simp)⟩
  by_cases h1 : v.im = 0 ∧ u.im = 0
  · by_cases h2 : v.re = 0 ∧ u.re = 0
    · have hu : u = 0 := Complex.ext h2.2 h1.2
      have := key 1 0 (by simp [hu])
      norm_num at this
    · have := key v.re (-u.re) (by
        apply Complex.ext <;> simp <;> nlinarith [h1.1, h1.2])
      exact h2 ⟨this.1, by linarith [this.2]⟩
  · have := key v.im (-u.im) (by
      apply Complex.ext <;> simp <;> nlinarith)
    exact h1 ⟨this.1, by linarith [this.2]⟩

section
variable {T : Fin 3 → ℂ}

@[simp] lemma f01 : (0 : Fin 3) + 1 = 1 := rfl
@[simp] lemma f02 : (0 : Fin 3) + 2 = 2 := rfl
@[simp] lemma f11 : (1 : Fin 3) + 1 = 2 := rfl
@[simp] lemma f12 : (1 : Fin 3) + 2 = 0 := rfl
@[simp] lemma f21 : (2 : Fin 3) + 1 = 0 := rfl
@[simp] lemma f22 : (2 : Fin 3) + 2 = 1 := rfl

lemma fin3_add1 (j : Fin 3) : j + 1 + 1 = j + 2 := by fin_cases j <;> rfl
lemma fin3_add12 (j : Fin 3) : j + 1 + 2 = j := by fin_cases j <;> rfl
lemma fin3_add21 (j : Fin 3) : j + 2 + 1 = j := by fin_cases j <;> rfl
lemma fin3_add22 (j : Fin 3) : j + 2 + 2 = j + 1 := by fin_cases j <;> rfl

lemma D_rot (T : Fin 3 → ℂ) (m : Fin 3) : cr (T (m + 1) - T m) (T (m + 2) - T m) = D T := by
  fin_cases m <;> simp [D, cr] <;> ring

lemma bc_sum (hD : D T ≠ 0) (x : ℂ) : bc T 0 x + bc T 1 x + bc T 2 x = 1 := by
  simp only [bc, f01, f02, f11, f12, f21, f22]
  rw [← add_div, ← add_div, div_eq_one_iff_eq hD]
  simp only [D, cr, Complex.sub_re, Complex.sub_im]; ring

lemma bc_combo (hD : D T ≠ 0) (x : ℂ) :
    x = (bc T 0 x : ℂ) * T 0 + (bc T 1 x : ℂ) * T 1 + (bc T 2 x : ℂ) * T 2 := by
  have key : (cr (T 1 - x) (T 2 - x) : ℂ) * T 0 + (cr (T 2 - x) (T 0 - x) : ℂ) * T 1 +
      (cr (T 0 - x) (T 1 - x) : ℂ) * T 2 = (D T : ℂ) * x := by
    apply Complex.ext <;> simp [cr, D] <;> ring
  have hD' : (D T : ℂ) ≠ 0 := by exact_mod_cast hD
  simp only [bc, f01, f02, f11, f12, f21, f22]
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, key,
    mul_div_cancel_left₀ _ hD']

lemma bc_add (j : Fin 3) (x y : ℂ) : bc T j (x + y) = bc T j x + lin T j y := by
  simp only [bc, lin]
  rw [← add_div]; congr 1
  simp only [cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; ring

lemma lin_add (j : Fin 3) (y z : ℂ) : lin T j (y + z) = lin T j y + lin T j z := by
  simp only [lin, ← add_div]; congr 1
  simp only [cr, Complex.add_re, Complex.add_im]; ring

lemma lin_smul (j : Fin 3) (a : ℝ) (y : ℂ) : lin T j (a * y) = a * lin T j y := by
  simp only [lin, mul_div_assoc']; congr 1
  simp only [cr, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

lemma lin_neg (j : Fin 3) (y : ℂ) : lin T j (-y) = - lin T j y := by
  simp only [lin]; rw [← neg_div]; congr 1
  simp only [cr, Complex.neg_re, Complex.neg_im]; ring

lemma lin_sub (j : Fin 3) (y z : ℂ) : lin T j (y - z) = lin T j y - lin T j z := by
  rw [sub_eq_add_neg, lin_add, lin_neg]; ring

lemma bc_sub (j : Fin 3) (x p : ℂ) : bc T j x = bc T j p + lin T j (x - p) := by
  rw [← bc_add]; congr 1; ring

lemma bc_affine (j : Fin 3) (x y : ℂ) (a b : ℝ) (hab : a + b = 1) :
    bc T j (a • x + b • y) = a * bc T j x + b * bc T j y := by
  have : a • x + b • y = x + (b : ℂ) * (y - x) := by
    rw [Complex.real_smul, Complex.real_smul]
    have : (a : ℂ) = 1 - b := by
      have : a = 1 - b := by linarith
      rw [this]; push_cast; ring
    rw [this]; ring
  rw [this, bc_add, lin_smul, bc_sub j y x]
  have : a = 1 - b := by linarith
  subst this; ring

lemma bc_self (hD : D T ≠ 0) (j : Fin 3) : bc T j (T j) = 1 := by
  simp only [bc]
  rw [div_eq_one_iff_eq hD]
  fin_cases j <;> simp [D, cr] <;> ring

lemma bc_other1 (j : Fin 3) : bc T j (T (j + 1)) = 0 := by
  simp [bc, cr]

lemma bc_other2 (j : Fin 3) : bc T j (T (j + 2)) = 0 := by
  simp [bc, cr]

lemma bc_vertex (hD : D T ≠ 0) (j m : Fin 3) : bc T j (T m) = if j = m then 1 else 0 := by
  split_ifs with h
  · subst h; exact bc_self hD j
  · fin_cases j <;> fin_cases m <;> simp at h ⊢ <;>
      first
      | exact bc_other1 (T := T) _
      | exact bc_other2 (T := T) _

lemma continuous_bc (j : Fin 3) : Continuous (bc T j) := by
  unfold bc cr
  fun_prop

lemma continuous_lin (j : Fin 3) : Continuous (lin T j) := by
  unfold lin cr
  fun_prop

lemma mem_hull_iff (hD : D T ≠ 0) (x : ℂ) : x ∈ hull T ↔ ∀ j, 0 ≤ bc T j x := by
  constructor
  · intro hx
    have hsub : hull T ⊆ {x | ∀ j, 0 ≤ bc T j x} := by
      apply convexHull_min
      · rintro _ ⟨m, rfl⟩ j
        rw [bc_vertex hD]; split_ifs <;> norm_num
      · intro x hx y hy a b ha hb hab j
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [bc_affine j x y a b hab]
        have := hx j; have := hy j; positivity
    exact hsub hx
  · intro h
    rw [bc_combo hD x]
    have hs : ∑ j, bc T j x = 1 := by rw [Fin.sum_univ_three]; exact bc_sum hD x
    have := (convex_convexHull ℝ (Set.range T)).sum_mem (t := Finset.univ) (w := fun j => bc T j x)
      (z := T) (fun j _ => h j) hs (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
    simp only [Fin.sum_univ_three, Complex.real_smul] at this
    exact this

lemma mem_interior_iff (hD : D T ≠ 0) (x : ℂ) : x ∈ interior (hull T) ↔ ∀ j, 0 < bc T j x := by
  constructor
  · intro hx j
    have hx' := interior_subset hx
    rw [mem_hull_iff hD] at hx'
    rcases (hx' j).lt_or_eq with h | h
    · exact h
    exfalso
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    have hd : T (j + 2) - T (j + 1) ≠ 0 := by
      intro hd0
      apply hD
      have := D_rot T (j + 1)
      rw [fin3_add1, fin3_add12] at this
      rw [← this, hd0]; simp [cr]
    set d := T (j + 2) - T (j + 1) with hd_def
    set w : ℂ := -(D T : ℂ) * (Complex.I * d) with hw
    have hlw : lin T j w = - Complex.normSq d := by
      simp only [lin, ← hd_def]
      rw [div_eq_iff hD, hw]; simp [cr, Complex.normSq_apply]; ring
    set s : ℝ := ε / (2 * (‖w‖ + 1)) with hs_def
    have hs : 0 < s := by positivity
    have hy : x + (s : ℂ) * w ∈ ball x ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs, hs_def]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h1 := (mem_hull_iff hD _).1 (hball hy) j
    rw [bc_add, lin_smul, hlw, ← h] at h1
    have : 0 < Complex.normSq d := Complex.normSq_pos.2 hd
    nlinarith
  · intro h
    have hopen : IsOpen {x | ∀ j, 0 < bc T j x} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_bc j)
    have hsub : {x | ∀ j, 0 < bc T j x} ⊆ hull T := fun y hy =>
      (mem_hull_iff hD y).2 fun j => (hy j).le
    exact interior_maximal hsub hopen h

end


section vols
lemma lint_Ioo (r : ℝ) (hr : 0 < r) :
    ∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal x = ENNReal.ofReal (r ^ 2 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_id]
    congr 1; ring
  · exact (continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hx.1.le

lemma polar_vol (S : Set ℂ) (hS : MeasurableSet S) (r : ℝ) (hr : 0 < r) (I : Set ℝ)
    (hI : I ⊆ Ioo (-π) π) (hIm : MeasurableSet I)
    (hmem : ∀ ρ ψ : ℝ, 0 < ρ → ψ ∈ Ioo (-π) π →
      ((ρ * (Real.cos ψ + Real.sin ψ * Complex.I) : ℂ) ∈ S ↔ ρ < r ∧ ψ ∈ I)) :
    volume S = ENNReal.ofReal (r ^ 2 / 2) * volume I := by
  rw [← lintegral_indicator_one hS, ← Complex.lintegral_comp_polarCoord_symm]
  have htm : MeasurableSet (polarCoord.target) := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hbox : MeasurableSet (Ioo 0 r ×ˢ I) := measurableSet_Ioo.prod hIm
  rw [setLIntegral_congr_fun htm (g := (Ioo 0 r ×ˢ I).indicator (fun p => ENNReal.ofReal p.1))]
  · rw [setLIntegral_indicator hbox, inter_eq_left.2]
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have := lintegral_prod_mul (μ := volume.restrict (Ioo (0:ℝ) r)) (ν := volume.restrict I)
        (f := fun x => ENNReal.ofReal x) (g := fun _ => 1)
        (by fun_prop) aemeasurable_const
      simp only [mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, one_mul] at this
      rw [this, lint_Ioo r hr]
    · rintro ⟨ρ, ψ⟩ ⟨h1, h2⟩
      rw [polarCoord_target]
      exact ⟨h1.1, hI h2⟩
  · rintro ⟨ρ, ψ⟩ hp
    rw [polarCoord_target] at hp
    obtain ⟨h1, h2⟩ := hp
    simp only [mem_Ioi] at h1
    have := hmem ρ ψ h1 h2
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
    by_cases h : ρ < r ∧ ψ ∈ I
    · rw [indicator_of_mem (this.2 h), indicator_of_mem (show (ρ, ψ) ∈ Ioo 0 r ×ˢ I from
        ⟨⟨h1, h.1⟩, h.2⟩)]
      simp
    · rw [indicator_of_notMem (fun h' => h (this.1 h')), indicator_of_notMem]
      · simp
      · rintro ⟨⟨_, h3⟩, h4⟩; exact h ⟨h3, h4⟩

lemma sin_nonneg_iff_of_mem {ψ : ℝ} (h : ψ ∈ Ioo (-π) π) : 0 ≤ Real.sin ψ ↔ 0 ≤ ψ := by
  constructor
  · intro hs
    by_contra hn
    push Not at hn
    have := Real.sin_neg_of_neg_of_neg_pi_lt hn h.1
    linarith
  · intro hp
    exact Real.sin_nonneg_of_nonneg_of_le_pi hp h.2.le

lemma vol_half_std (r : ℝ) (hr : 0 < r) :
    volume {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} = ENNReal.ofReal (π * r ^ 2 / 2) := by
  have hS : MeasurableSet {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by measurability
  have hI : Ico 0 π ⊆ Ioo (-π) π := fun x hx => ⟨by linarith [hx.1, pi_pos], hx.2⟩
  rw [polar_vol _ hS r hr (Ico 0 π) hI measurableSet_Ico]
  · rw [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · intro ρ ψ hρ hψ
    simp only [mem_setOf_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have h1 : ‖(Real.cos ψ : ℂ) + Real.sin ψ * Complex.I‖ = 1 := by
      push_cast; rw [← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_im, Complex.I_im,
      Complex.I_re, Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    simp only [mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, hψ.2⟩
      rw [← sin_nonneg_iff_of_mem hψ]
      exact nonneg_of_mul_nonneg_right (by linarith [mul_comm ρ (Real.sin ψ)]) hρ
    · rintro ⟨h1, h2, _⟩
      refine ⟨h1, ?_⟩
      have := (sin_nonneg_iff_of_mem hψ).2 h2
      positivity


lemma vol_sector_std (v : ℂ) (hv : 0 < v.im) (r : ℝ) (hr : 0 < r) :
    volume {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im ∧ 0 ≤ cr z v} =
      ENNReal.ofReal (Complex.arg v * r ^ 2 / 2) := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hφ0 : 0 < Complex.arg v := by
    rcases (Complex.arg_nonneg_iff.2 hv.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have := Complex.norm_mul_sin_arg v
      rw [← h, Real.sin_zero, mul_zero] at this
      linarith
  have hφπ : Complex.arg v < π := Complex.arg_lt_pi_iff.2 (Or.inr hv.ne')
  have hS : MeasurableSet {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im ∧ 0 ≤ cr z v} := by
    unfold cr; measurability
  have hI : Icc 0 (Complex.arg v) ⊆ Ioo (-π) π :=
    fun x hx => ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  rw [polar_vol _ hS r hr _ hI measurableSet_Icc]
  · rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · intro ρ ψ hρ hψ
    simp only [mem_setOf_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have h1 : ‖(Real.cos ψ : ℂ) + Real.sin ψ * Complex.I‖ = 1 := by
      push_cast; rw [← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one]
    have hre := Complex.norm_mul_cos_arg v
    have him := Complex.norm_mul_sin_arg v
    set φ := Complex.arg v
    have hcr : cr (↑ρ * (↑(Real.cos ψ) + ↑(Real.sin ψ) * Complex.I)) v =
        ρ * ‖v‖ * Real.sin (φ - ψ) := by
      simp only [cr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_im, Complex.I_re, Complex.add_re, Complex.mul_re]
      rw [Real.sin_sub, ← hre, ← him]; ring
    rw [hcr]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_im, Complex.I_re, Complex.add_re, Complex.mul_re]
    simp only [mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero, mem_Icc]
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hψ0 : 0 ≤ ψ := (sin_nonneg_iff_of_mem hψ).1
        (nonneg_of_mul_nonneg_right (by linarith [mul_comm ρ (Real.sin ψ)]) hρ)
      refine ⟨h1, hψ0, ?_⟩
      have hs : 0 ≤ Real.sin (φ - ψ) :=
        nonneg_of_mul_nonneg_right h3 (by positivity)
      have hm : φ - ψ ∈ Ioo (-π) π := ⟨by linarith [(mem_Ioo.1 hψ).2], by linarith⟩
      linarith [(sin_nonneg_iff_of_mem hm).1 hs]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · have := (sin_nonneg_iff_of_mem hψ).2 h2
        positivity
      · have hm : φ - ψ ∈ Ioo (-π) π := ⟨by linarith [(mem_Ioo.1 hψ).2], by linarith⟩
        have := (sin_nonneg_iff_of_mem hm).2 (by linarith)
        positivity

lemma cr_rot (ζ a b : ℂ) (hζ : ‖ζ‖ = 1) : cr (ζ * a) (ζ * b) = cr a b := by
  have h2 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ
    rw [hζ, Complex.normSq_apply] at this; nlinarith
  simp only [cr, Complex.mul_re, Complex.mul_im]
  linear_combination (a.re * b.im - a.im * b.re) * h2

lemma rot_norm_one (u : ℂ) : ‖Complex.exp (↑(-Complex.arg u) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma rot_self (u : ℂ) : Complex.exp (↑(-Complex.arg u) * Complex.I) * u = (‖u‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I u
  have h0 : (↑(-Complex.arg u) * Complex.I + ↑(Complex.arg u) * Complex.I) = 0 := by push_cast; ring
  calc _ = Complex.exp (↑(-Complex.arg u) * Complex.I) *
        (‖u‖ * Complex.exp (Complex.arg u * Complex.I)) := by rw [h]
    _ = ‖u‖ * Complex.exp (↑(-Complex.arg u) * Complex.I + ↑(Complex.arg u) * Complex.I) := by
        rw [Complex.exp_add]; ring
    _ = ‖u‖ := by rw [h0, Complex.exp_zero, mul_one]

lemma vol_rot (S : Set ℂ) (hS : MeasurableSet S) (ζ : Circle) :
    volume ((fun y => (ζ : ℂ) * y) ⁻¹' S) = volume S := by
  have := (rotation ζ).measurePreserving
  exact this.measure_preimage hS.nullMeasurableSet

lemma angle_real_left (a : ℝ) (ha : 0 < a) (w : ℂ) (hw : 0 < w.im) :
    InnerProductGeometry.angle (a : ℂ) w = Complex.arg w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  unfold InnerProductGeometry.angle
  rw [Complex.inner]
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [show w.re * a / (a * ‖w‖) = w.re / ‖w‖ by field_simp, ← Complex.cos_arg hw0,
    Real.arccos_cos (Complex.arg_nonneg_iff.2 hw.le) (Complex.arg_le_pi w)]

lemma vol_sector (u v : ℂ) (h : 0 < cr u v) (r : ℝ) (hr : 0 < r) :
    volume {y : ℂ | ‖y‖ < r ∧ 0 ≤ cr u y ∧ 0 ≤ cr y v} =
      ENNReal.ofReal (InnerProductGeometry.angle u v * r ^ 2 / 2) := by
  have hu0 : u ≠ 0 := fun h0 => by simp [h0, cr] at h
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set ζ : Circle := Circle.exp (-Complex.arg u) with hζ
  have hζc : (ζ : ℂ) = Complex.exp (↑(-Complex.arg u) * Complex.I) := by
    rw [hζ, Circle.coe_exp]
  have hζn : ‖(ζ : ℂ)‖ = 1 := by rw [hζc]; exact rot_norm_one u
  have hζu : (ζ : ℂ) * u = (‖u‖ : ℂ) := by rw [hζc]; exact rot_self u
  set w := (ζ : ℂ) * v
  have hcrw : cr (‖u‖ : ℂ) w = cr u v := by rw [← hζu, cr_rot _ _ _ hζn]
  have hw : 0 < w.im := by
    have : cr (‖u‖ : ℂ) w = ‖u‖ * w.im := by simp [cr]
    rw [hcrw] at this
    exact pos_of_mul_pos_right (this ▸ h) hun.le
  have hset : {y : ℂ | ‖y‖ < r ∧ 0 ≤ cr u y ∧ 0 ≤ cr y v} =
      (fun y => (ζ : ℂ) * y) ⁻¹' {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im ∧ 0 ≤ cr z w} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, norm_mul, hζn, one_mul]
    rw [← cr_rot (ζ : ℂ) y v hζn, ← cr_rot (ζ : ℂ) u y hζn, hζu]
    have : cr (‖u‖ : ℂ) ((ζ : ℂ) * y) = ‖u‖ * ((ζ : ℂ) * y).im := by simp [cr]
    rw [this]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, nonneg_of_mul_nonneg_right b hun, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, by positivity, c⟩
  have hS : MeasurableSet {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im ∧ 0 ≤ cr z w} := by
    unfold cr; measurability
  rw [hset, vol_rot _ hS, vol_sector_std w hw r hr]
  have := LinearIsometry.angle_map (rotation ζ).toLinearIsometry u v
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, rotation_apply] at this
  rw [← this, hζu, angle_real_left _ hun w hw]

lemma vol_half (d : ℂ) (hd : d ≠ 0) (r : ℝ) (hr : 0 < r) :
    volume {y : ℂ | ‖y‖ < r ∧ 0 ≤ cr d y} = ENNReal.ofReal (π * r ^ 2 / 2) := by
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  set ζ : Circle := Circle.exp (-Complex.arg d) with hζ
  have hζc : (ζ : ℂ) = Complex.exp (↑(-Complex.arg d) * Complex.I) := by
    rw [hζ, Circle.coe_exp]
  have hζn : ‖(ζ : ℂ)‖ = 1 := by rw [hζc]; exact rot_norm_one d
  have hζd : (ζ : ℂ) * d = (‖d‖ : ℂ) := by rw [hζc]; exact rot_self d
  have hset : {y : ℂ | ‖y‖ < r ∧ 0 ≤ cr d y} =
      (fun y => (ζ : ℂ) * y) ⁻¹' {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, norm_mul, hζn, one_mul]
    rw [← cr_rot (ζ : ℂ) d y hζn, hζd]
    have : cr (‖d‖ : ℂ) ((ζ : ℂ) * y) = ‖d‖ * ((ζ : ℂ) * y).im := by simp [cr]
    rw [this]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, nonneg_of_mul_nonneg_right b hdn⟩
    · rintro ⟨a, b⟩; exact ⟨a, by positivity⟩
  have hS : MeasurableSet {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by measurability
  rw [hset, vol_rot _ hS, vol_half_std r hr]

lemma vol_disk (r : ℝ) (hr : 0 < r) :
    volume {y : ℂ | ‖y‖ < r} = ENNReal.ofReal (2 * π * r ^ 2 / 2) := by
  have : {y : ℂ | ‖y‖ < r} = ball 0 r := by ext; simp
  rw [this, Complex.volume_ball, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end vols

section local3
open Classical

variable {T : Fin 3 → ℂ}

lemma fin3_cases (j j' : Fin 3) : j' = j ∨ j' = j + 1 ∨ j' = j + 2 := by
  fin_cases j <;> fin_cases j' <;> simp

lemma T_inj (hD : D T ≠ 0) {i j : Fin 3} (h : T i = T j) : i = j := by
  by_contra hne
  have := bc_vertex hD i j
  rw [← h, bc_self hD, if_neg hne] at this
  exact one_ne_zero this

lemma T_mem_hull (m : Fin 3) : T m ∈ hull T := subset_convexHull ℝ _ ⟨m, rfl⟩

def ang (T : Fin 3 → ℂ) (m : Fin 3) : ℝ :=
  InnerProductGeometry.angle (T (m + 1) - T m) (T (m + 2) - T m)

def side (T : Fin 3 → ℂ) (p : ℂ) : Prop := p ∈ hull T ∧ p ∉ interior (hull T) ∧ p ∉ range T

def θ (T : Fin 3 → ℂ) (p : ℂ) : ℝ :=
  (∑ m, if T m = p then ang T m else 0) + (if p ∈ interior (hull T) then 2 * π else 0) +
    (if side T p then π else 0)

lemma lin_bound (j : Fin 3) (y : ℂ) : |lin T j y| ≤ ‖T (j + 2) - T (j + 1)‖ / |D T| * ‖y‖ := by
  unfold lin; rw [abs_div]
  rcases eq_or_ne (D T) 0 with h | h
  · simp [h]
  · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (abs_pos.2 h)]; exact abs_cr_le _ _

lemma ev_small (p : ℂ) : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ ∀ j, bc T j p ≠ 0 → ∀ x ∈ ball p r,
    |lin T j (x - p)| < |bc T j p| := by
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := eventually_mem_nhdsWithin
  refine hpos.and ?_
  rw [Filter.eventually_all]
  intro j
  by_cases hj : bc T j p = 0
  · exact Filter.Eventually.of_forall fun _ h => absurd hj h
  · set K := ‖T (j + 2) - T (j + 1)‖ / |D T|
    have hK : 0 ≤ K := by positivity
    have hb : 0 < |bc T j p| := abs_pos.2 hj
    have hc : 0 < |bc T j p| / (K + 1) := by positivity
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc), hpos]
      with r hr hr0 _ x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [lt_div_iff₀ (by positivity)] at hr
    calc |lin T j (x - p)| ≤ K * ‖x - p‖ := lin_bound j _
      _ ≤ K * r := mul_le_mul_of_nonneg_left hx.le hK
      _ < |bc T j p| := by nlinarith

lemma trich (hD : D T ≠ 0) {p : ℂ} (hp : p ∈ hull T) :
    (∀ j, 0 < bc T j p) ∨ (∃ j, bc T j p = 0 ∧ 0 < bc T (j + 1) p ∧ 0 < bc T (j + 2) p) ∨
      (∃ m, bc T (m + 1) p = 0 ∧ bc T (m + 2) p = 0 ∧ p = T m) := by
  have h := (mem_hull_iff hD p).1 hp
  have hs := bc_sum hD p
  have hc := bc_combo hD p
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rcases h0.lt_or_eq with a | a <;> rcases h1.lt_or_eq with b | b <;>
    rcases h2.lt_or_eq with c | c
  · left; intro j; fin_cases j <;> assumption
  · right; left; exact ⟨2, c.symm, by simpa using a, by simpa using b⟩
  · right; left; exact ⟨1, b.symm, by simpa using c, by simpa using a⟩
  · right; right; refine ⟨0, by simpa using b.symm, by simpa using c.symm, ?_⟩
    rw [hc, ← b, ← c]; simp
    have : bc T 0 p = 1 := by linarith
    rw [this]; simp
  · right; left; exact ⟨0, a.symm, by simpa using b, by simpa using c⟩
  · right; right; refine ⟨1, by simpa using c.symm, by simpa using a.symm, ?_⟩
    rw [hc, ← a, ← c]; simp
    have : bc T 1 p = 1 := by linarith
    rw [this]; simp
  · right; right; refine ⟨2, by simpa using a.symm, by simpa using b.symm, ?_⟩
    rw [hc, ← a, ← b]; simp
    have : bc T 2 p = 1 := by linarith
    rw [this]; simp
  · exfalso; linarith

lemma ang_pos (hD : D T ≠ 0) (m : Fin 3) : 0 < ang T m := by
  rcases (InnerProductGeometry.angle_nonneg (T (m + 1) - T m) (T (m + 2) - T m)).lt_or_eq
    with h | h
  · exact h
  exfalso
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm (T (m + 1) - T m) (T (m + 2) - T m)
  rw [← h, Real.cos_zero, one_mul, Complex.inner] at hc
  have hD' := D_rot T m
  set u := T (m + 1) - T m
  set v := T (m + 2) - T m
  have hl : (‖u‖ * ‖v‖) ^ 2 = (v * (starRingEnd ℂ) u).re ^ 2 + cr u v ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [cr]; ring
  rw [hc, hD'] at hl
  have : D T ^ 2 = 0 := by linarith
  exact hD (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

lemma θ_vertex (hD : D T ≠ 0) (m : Fin 3) : θ T (T m) = ang T m := by
  unfold θ
  have h1 : (∑ m', if T m' = T m then ang T m' else 0) = ang T m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; rw [if_neg]; exact fun h => hb (T_inj hD h)
    · simp
  have h2 : T m ∉ interior (hull T) := by
    rw [mem_interior_iff hD]; push Not; exact ⟨m + 1, by rw [bc_vertex hD]; simp⟩
  have h3 : ¬ side T (T m) := fun h => h.2.2 ⟨m, rfl⟩
  rw [h1, if_neg h2, if_neg h3]; ring

lemma not_vertex_of_pos (hD : D T ≠ 0) {p : ℂ} {j : Fin 3} (h1 : 0 < bc T (j + 1) p)
    (h2 : 0 < bc T (j + 2) p) : p ∉ range T := by
  rintro ⟨m, rfl⟩
  rw [bc_vertex hD] at h1 h2
  split_ifs at h1 h2 with e1 e2 <;> try linarith
  rw [← e1] at e2
  fin_cases j <;> simp at e2

lemma θ_interior (hD : D T ≠ 0) {p : ℂ} (hp : ∀ j, 0 < bc T j p) : θ T p = 2 * π := by
  unfold θ
  have hi : p ∈ interior (hull T) := (mem_interior_iff hD p).2 hp
  have hv : p ∉ range T := not_vertex_of_pos (j := 0) hD (hp _) (hp _)
  have h1 : (∑ m', if T m' = p then ang T m' else 0) = 0 :=
    Finset.sum_eq_zero fun m _ => if_neg fun h => hv ⟨m, h⟩
  have h3 : ¬ side T p := fun h => h.2.1 hi
  rw [h1, if_pos hi, if_neg h3]; ring

lemma side_iff (hD : D T ≠ 0) {p : ℂ} {j : Fin 3} (h0 : bc T j p = 0) (h1 : 0 < bc T (j + 1) p)
    (h2 : 0 < bc T (j + 2) p) : side T p := by
  refine ⟨?_, ?_, not_vertex_of_pos hD h1 h2⟩
  · rw [mem_hull_iff hD]; intro j'
    rcases fin3_cases j j' with rfl | rfl | rfl <;> linarith
  · rw [mem_interior_iff hD]; push Not; exact ⟨j, h0.le⟩

lemma θ_side (hD : D T ≠ 0) {p : ℂ} (hs : side T p) : θ T p = π := by
  unfold θ
  have h1 : (∑ m', if T m' = p then ang T m' else 0) = 0 :=
    Finset.sum_eq_zero fun m _ => if_neg fun h => hs.2.2 ⟨m, h⟩
  rw [h1, if_neg hs.2.1, if_pos hs]; ring

lemma θ_out {p : ℂ} (hp : p ∉ hull T) : θ T p = 0 := by
  unfold θ
  have h1 : (∑ m', if T m' = p then ang T m' else 0) = 0 :=
    Finset.sum_eq_zero fun m _ => if_neg fun (h : T m = p) => hp (h ▸ T_mem_hull m)
  have h2 : p ∉ interior (hull T) := fun h => hp (interior_subset h)
  have h3 : ¬ side T p := fun h => hp h.1
  rw [h1, if_neg h2, if_neg h3]; ring

lemma θ_nonneg (hD : D T ≠ 0) (p : ℂ) : 0 ≤ θ T p := by
  by_cases hp : p ∈ hull T
  · rcases trich hD hp with h | ⟨j, h0, h1, h2⟩ | ⟨m, -, -, rfl⟩
    · rw [θ_interior hD h]; positivity
    · rw [θ_side hD (side_iff hD h0 h1 h2)]; positivity
    · rw [θ_vertex hD]; exact (ang_pos hD m).le
  · rw [θ_out hp]

lemma θ_le (hD : D T ≠ 0) (p : ℂ) : θ T p ≤ 2 * π := by
  by_cases hp : p ∈ hull T
  · rcases trich hD hp with h | ⟨j, h0, h1, h2⟩ | ⟨m, -, -, rfl⟩
    · rw [θ_interior hD h]
    · rw [θ_side hD (side_iff hD h0 h1 h2)]; linarith [pi_pos]
    · rw [θ_vertex hD]; unfold ang
      linarith [InnerProductGeometry.angle_le_pi (T (m + 1) - T m) (T (m + 2) - T m), pi_pos]
  · rw [θ_out hp]; positivity

lemma local_vol (hD : D T ≠ 0) (p : ℂ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), volume (hull T ∩ ball p r) = ENNReal.ofReal (θ T p * r ^ 2 / 2) := by
  filter_upwards [ev_small (T := T) p] with r ⟨hr, hsmall⟩
  have hposx : ∀ j, 0 < bc T j p → ∀ x ∈ ball p r, 0 < bc T j x := fun j hj x hx => by
    have := hsmall j hj.ne' x hx
    rw [bc_sub j x p]; rw [abs_of_pos hj] at this
    linarith [neg_abs_le (lin T j (x - p))]
  have hnegx : ∀ j, bc T j p < 0 → ∀ x ∈ ball p r, bc T j x < 0 := fun j hj x hx => by
    have := hsmall j hj.ne x hx
    rw [bc_sub j x p]; rw [abs_of_neg hj] at this
    linarith [le_abs_self (lin T j (x - p))]
  by_cases hp : p ∈ hull T
  · have hp' := (mem_hull_iff hD p).1 hp
    have hset : hull T ∩ ball p r = (fun x => x + (-p)) ⁻¹'
        {y | ‖y‖ < r ∧ ∀ j, bc T j p = 0 → 0 ≤ lin T j y} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_ball, dist_eq_norm,
        ← sub_eq_add_neg]
      rw [mem_hull_iff hD]
      constructor
      · rintro ⟨hx, hd⟩
        refine ⟨hd, fun j hj => ?_⟩
        have := hx j; rwa [bc_sub j x p, hj, zero_add] at this
      · rintro ⟨hd, hz⟩
        refine ⟨fun j => ?_, hd⟩
        rcases (hp' j).lt_or_eq with h | h
        · exact (hposx j h x (by rwa [mem_ball, dist_eq_norm])).le
        · rw [bc_sub j x p, ← h, zero_add]; exact hz j h.symm
    rw [hset, measure_preimage_add_right]
    rcases trich hD hp with h | ⟨j, h0, h1, h2⟩ | ⟨m, h1, h2, rfl⟩
    · rw [θ_interior hD h]
      have : {y : ℂ | ‖y‖ < r ∧ ∀ j, bc T j p = 0 → 0 ≤ lin T j y} = {y | ‖y‖ < r} := by
        ext y; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
        intro _ j hj; exact absurd hj (h j).ne'
      rw [this, vol_disk r hr]
    · rw [θ_side hD (side_iff hD h0 h1 h2)]
      have hd : T (j + 2) - T (j + 1) ≠ 0 := by
        intro hd0; apply hD
        have := D_rot T (j + 1)
        rw [fin3_add1, fin3_add12] at this
        rw [← this, hd0]; simp [cr]
      have : {y : ℂ | ‖y‖ < r ∧ ∀ j, bc T j p = 0 → 0 ≤ lin T j y} =
          {y | ‖y‖ < r ∧ 0 ≤ lin T j y} := by
        ext y; simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, b j h0⟩
        · rintro ⟨a, b⟩; refine ⟨a, fun j' hj' => ?_⟩
          rcases fin3_cases j j' with rfl | rfl | rfl
          · exact b
          · linarith
          · linarith
      rw [this]
      rcases lt_or_gt_of_ne hD with hneg | hpos
      · have : {y : ℂ | ‖y‖ < r ∧ 0 ≤ lin T j y} =
            {y | ‖y‖ < r ∧ 0 ≤ cr (-(T (j + 2) - T (j + 1))) y} := by
          ext y; simp only [mem_ofPred_eq, lin, le_div_iff_of_neg hneg, zero_mul]
          constructor
          · rintro ⟨a, b⟩; refine ⟨a, ?_⟩; simp only [cr, Complex.neg_re, Complex.neg_im] at b ⊢
            linarith
          · rintro ⟨a, b⟩; refine ⟨a, ?_⟩; simp only [cr, Complex.neg_re, Complex.neg_im] at b ⊢
            linarith
        rw [this, vol_half _ (neg_ne_zero.2 hd) r hr]
      · have : {y : ℂ | ‖y‖ < r ∧ 0 ≤ lin T j y} =
            {y | ‖y‖ < r ∧ 0 ≤ cr (T (j + 2) - T (j + 1)) y} := by
          ext y; simp only [mem_ofPred_eq, lin, le_div_iff₀ hpos, zero_mul]
        rw [this, vol_half _ hd r hr]
    · rw [θ_vertex hD]
      have hbm : bc T m (T m) ≠ 0 := by rw [bc_self hD]; norm_num
      have : {y : ℂ | ‖y‖ < r ∧ ∀ j, bc T j (T m) = 0 → 0 ≤ lin T j y} =
          {y | ‖y‖ < r ∧ 0 ≤ lin T (m + 1) y ∧ 0 ≤ lin T (m + 2) y} := by
        ext y; simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, b _ h1, b _ h2⟩
        · rintro ⟨a, b, c⟩; refine ⟨a, fun j' hj' => ?_⟩
          rcases fin3_cases m j' with rfl | rfl | rfl
          · exact absurd hj' hbm
          · exact b
          · exact c
      rw [this]
      have hl1 : ∀ y, lin T (m + 1) y = cr y (T (m + 2) - T m) / D T := fun y => by
        simp only [lin, fin3_add12, fin3_add1]; congr 1; simp only [cr, Complex.sub_re,
          Complex.sub_im]; ring
      have hl2 : ∀ y, lin T (m + 2) y = cr (T (m + 1) - T m) y / D T := fun y => by
        simp only [lin, fin3_add22, fin3_add21]
      have hDr := D_rot T m
      unfold ang
      rcases lt_or_gt_of_ne hD with hneg | hpos
      · have : {y : ℂ | ‖y‖ < r ∧ 0 ≤ lin T (m + 1) y ∧ 0 ≤ lin T (m + 2) y} =
            {y | ‖y‖ < r ∧ 0 ≤ cr (T (m + 2) - T m) y ∧ 0 ≤ cr y (T (m + 1) - T m)} := by
          ext y; simp only [mem_ofPred_eq, hl1, hl2, le_div_iff_of_neg hneg, zero_mul]
          rw [cr_anti y, cr_anti (T (m + 1) - T m) y]
          constructor
          · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
          · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
        rw [this, vol_sector _ _ (by rw [cr_anti, hDr]; linarith) r hr,
          InnerProductGeometry.angle_comm]
      · have : {y : ℂ | ‖y‖ < r ∧ 0 ≤ lin T (m + 1) y ∧ 0 ≤ lin T (m + 2) y} =
            {y | ‖y‖ < r ∧ 0 ≤ cr (T (m + 1) - T m) y ∧ 0 ≤ cr y (T (m + 2) - T m)} := by
          ext y; simp only [mem_ofPred_eq, hl1, hl2, le_div_iff₀ hpos, zero_mul]
          constructor
          · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
          · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
        rw [this, vol_sector _ _ (by rw [hDr]; exact hpos) r hr]
  · rw [θ_out hp, zero_mul, zero_div, ENNReal.ofReal_zero]
    have hp' : ∃ j, bc T j p < 0 := by
      by_contra hc; push Not at hc; exact hp ((mem_hull_iff hD p).2 hc)
    obtain ⟨j, hj⟩ := hp'
    have : hull T ∩ ball p r = ∅ := by
      ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx hb
      have := hnegx j hj x hb
      have := (mem_hull_iff hD x).1 hx j
      linarith
    rw [this, measure_empty]

end local3

section tiling
open Classical

lemma hull_closed (T : Fin 3 → ℂ) : IsClosed (hull T) :=
  (Set.Finite.isCompact_convexHull ℝ (Set.finite_range T)).isClosed

lemma hull_convex (T : Fin 3 → ℂ) : Convex ℝ (hull T) := convex_convexHull ℝ _

lemma inter_null {A B : Set ℂ} (hA : Convex ℝ A) (hB : Convex ℝ B) (hAc : IsClosed A)
    (hBc : IsClosed B) (h : Disjoint (interior A) (interior B)) : volume (A ∩ B) = 0 := by
  have hC : Convex ℝ (A ∩ B) := hA.inter hB
  have hint : interior (A ∩ B) = ∅ := by
    rw [interior_inter]; exact h.eq_bot
  have hfr : frontier (A ∩ B) = A ∩ B := by
    rw [frontier, hint, diff_empty, (hAc.inter hBc).closure_eq]
  rw [← hfr]; exact hC.addHaar_frontier volume

lemma vol_ball' (p : ℂ) (r : ℝ) (hr : 0 < r) :
    volume (ball p r) = ENNReal.ofReal (2 * π * r ^ 2 / 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma ang_sum {T : Fin 3 → ℂ} (hD1 : D T ≠ 0) : ang T 0 + ang T 1 + ang T 2 = π := by
  have hne : T 0 ≠ T 1 := fun h => by
    have := T_inj hD1 h; exact absurd this (by decide)
  have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (T 2) hne
  simp only [ang, f01, f02, f11, f12, f21, f22]
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at this
  linarith [InnerProductGeometry.angle_comm (T 2 - T 1) (T 0 - T 1)]

variable {t : ℕ} (T : Fin t → Fin 3 → ℂ)

def σ (p : ℂ) : ℝ := ∑ i, θ (T i) p

variable {T}

lemma σ_nonneg (hD : ∀ i, D (T i) ≠ 0) (p : ℂ) : 0 ≤ σ T p :=
  Finset.sum_nonneg fun i _ => θ_nonneg (hD i) p

lemma union_vol (hD : ∀ i, D (T i) ≠ 0)
    (hdisj : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))))
    (p : ℂ) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      volume ((⋃ i, hull (T i)) ∩ ball p r) = ENNReal.ofReal (σ T p * r ^ 2 / 2) := by
  filter_upwards [Filter.eventually_all.2 fun i => local_vol (hD i) p] with r hr
  rw [iUnion_inter, measure_iUnion₀]
  · rw [tsum_fintype]
    simp_rw [hr]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · congr 1; unfold σ; rw [Finset.sum_mul, Finset.sum_div]
    · intro i _; have := θ_nonneg (hD i) p; positivity
  · intro i j hij
    apply measure_mono_null _ (inter_null (hull_convex (T i)) (hull_convex (T j))
      (hull_closed _) (hull_closed _) (hdisj hij))
    intro x hx; exact ⟨hx.1.1, hx.2.1⟩
  · intro i; exact ((hull_closed _).measurableSet.inter measurableSet_ball).nullMeasurableSet

lemma ev_pick {P Q : ℝ → Prop} (hP : ∀ᶠ r in 𝓝[>] (0:ℝ), P r) (hQ : ∀ᶠ r in 𝓝[>] (0:ℝ), Q r) :
    ∃ r, 0 < r ∧ P r ∧ Q r := by
  have := (hP.and hQ).and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := this.exists
  exact ⟨r, h3, h1, h2⟩

variable (hD : ∀ i, D (T i) ≠ 0)
  (hdisj : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))))
include hD hdisj

lemma σ_le {p : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᶠ r in 𝓝[>] (0:ℝ),
    volume ((⋃ i, hull (T i)) ∩ ball p r) ≤ ENNReal.ofReal (c * r ^ 2 / 2)) : σ T p ≤ c := by
  obtain ⟨r, hr, h1, h2⟩ := ev_pick (union_vol hD hdisj p) h
  rw [h1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have : 0 < r ^ 2 / 2 := by positivity
  nlinarith

lemma σ_ge {p : ℂ} {c : ℝ} (h : ∀ᶠ r in 𝓝[>] (0:ℝ),
    ENNReal.ofReal (c * r ^ 2 / 2) ≤ volume ((⋃ i, hull (T i)) ∩ ball p r)) : c ≤ σ T p := by
  obtain ⟨r, hr, h1, h2⟩ := ev_pick (union_vol hD hdisj p) h
  have := σ_nonneg hD p
  rw [h1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have : 0 < r ^ 2 / 2 := by positivity
  nlinarith

lemma σ_interior {p : ℂ} (hp : p ∈ interior (⋃ i, hull (T i))) : σ T p = 2 * π := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  obtain ⟨ε, hε, hball⟩ := hp
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), r < ε :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)
  have hsub : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ (⋃ i, hull (T i)) ∩ ball p r = ball p r := by
    filter_upwards [hev, eventually_mem_nhdsWithin] with r hr hr0
    refine ⟨hr0, inter_eq_right.2 ((ball_subset_ball hr.le).trans hball)⟩
  apply le_antisymm
  · apply σ_le hD hdisj (by positivity)
    filter_upwards [hsub] with r ⟨hr0, hr⟩
    rw [hr, vol_ball' p r hr0]
  · apply σ_ge hD hdisj
    filter_upwards [hsub] with r ⟨hr0, hr⟩
    rw [hr, vol_ball' p r hr0]

lemma σ_le_half {p d : ℂ} (hd : d ≠ 0)
    (hP : ∀ x ∈ (⋃ i, hull (T i)), 0 ≤ cr d (x - p)) : σ T p ≤ π := by
  apply σ_le hD hdisj pi_pos.le
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  calc volume ((⋃ i, hull (T i)) ∩ ball p r)
      ≤ volume ((fun x => x + (-p)) ⁻¹' {y : ℂ | ‖y‖ < r ∧ 0 ≤ cr d y}) := by
        apply measure_mono
        intro x ⟨hx1, hx2⟩
        simp only [mem_preimage, mem_ofPred_eq, ← sub_eq_add_neg]
        exact ⟨by rwa [mem_ball, dist_eq_norm] at hx2, hP x hx1⟩
    _ = ENNReal.ofReal (π * r ^ 2 / 2) := by rw [measure_preimage_add_right, vol_half d hd r hr]

lemma σ_ge_sub {p : ℂ} {T' : Fin 3 → ℂ} (hD' : D T' ≠ 0) (hsub : hull T' ⊆ ⋃ i, hull (T i)) :
    θ T' p ≤ σ T p := by
  apply σ_ge hD hdisj
  filter_upwards [local_vol hD' p] with r hr
  rw [← hr]; exact measure_mono (inter_subset_inter_left _ hsub)

end tiling

section sides
open Classical
variable {T : Fin 3 → ℂ}

lemma bc_side_eq (s : Fin 3) (y : ℂ) :
    bc T s y = cr (T (s + 2) - T (s + 1)) (y - T (s + 1)) / D T := by
  unfold bc; congr 1; simp only [cr, Complex.sub_re, Complex.sub_im]; ring

lemma mem_openSeg_iff (hD : D T ≠ 0) (s : Fin 3) (p : ℂ) :
    p ∈ openSegment ℝ (T (s + 1)) (T (s + 2)) ↔
      bc T s p = 0 ∧ 0 < bc T (s + 1) p ∧ 0 < bc T (s + 2) p := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rw [bc_affine _ _ _ _ _ hab, bc_affine _ _ _ _ _ hab, bc_affine _ _ _ _ _ hab]
    simp only [bc_vertex hD]
    fin_cases s <;> simp <;> constructor <;> assumption
  · rintro ⟨h0, h1, h2⟩
    have hs := bc_sum hD p
    have hc := bc_combo hD p
    refine ⟨bc T (s + 1) p, bc T (s + 2) p, h1, h2, ?_, ?_⟩
    · fin_cases s <;> simp at h0 h1 h2 ⊢ <;> linarith
    · rw [Complex.real_smul, Complex.real_smul]
      conv_rhs => rw [hc]
      fin_cases s <;> simp at h0 ⊢ <;> rw [h0] <;> simp <;> ring

lemma side_iff_exists (hD : D T ≠ 0) (p : ℂ) :
    side T p ↔ ∃ s, p ∈ openSegment ℝ (T (s + 1)) (T (s + 2)) := by
  constructor
  · intro hs
    rcases trich hD hs.1 with h | ⟨j, h0, h1, h2⟩ | ⟨m, -, -, rfl⟩
    · exact absurd ((mem_interior_iff hD p).2 h) hs.2.1
    · exact ⟨j, (mem_openSeg_iff hD j p).2 ⟨h0, h1, h2⟩⟩
    · exact absurd ⟨m, rfl⟩ hs.2.2
  · rintro ⟨s, h⟩
    obtain ⟨h0, h1, h2⟩ := (mem_openSeg_iff hD s p).1 h
    exact side_iff hD h0 h1 h2

lemma openSeg_unique (hD : D T ≠ 0) {s s' : Fin 3} {p : ℂ}
    (h : p ∈ openSegment ℝ (T (s + 1)) (T (s + 2)))
    (h' : p ∈ openSegment ℝ (T (s' + 1)) (T (s' + 2))) : s = s' := by
  obtain ⟨h0, h1, h2⟩ := (mem_openSeg_iff hD s p).1 h
  obtain ⟨h0', -, -⟩ := (mem_openSeg_iff hD s' p).1 h'
  rcases fin3_cases s s' with rfl | rfl | rfl
  · rfl
  · linarith
  · linarith

lemma openSeg_sub_hull (s : Fin 3) : openSegment ℝ (T (s + 1)) (T (s + 2)) ⊆ hull T :=
  (openSegment_subset_segment ℝ _ _).trans
    ((hull_convex T).segment_subset (T_mem_hull _) (T_mem_hull _))

lemma side_of_openSeg (hD : D T ≠ 0) {s : Fin 3} {p : ℂ}
    (h : p ∈ openSegment ℝ (T (s + 1)) (T (s + 2))) : side T p :=
  (side_iff_exists hD p).2 ⟨s, h⟩

lemma T_ne (hD : D T ≠ 0) (s : Fin 3) : T (s + 1) ≠ T (s + 2) := by
  intro h; have := T_inj hD h; fin_cases s <;> simp at this

end sides

section line

def par (a d y : ℂ) : ℝ := ((y - a) * (starRingEnd ℂ) d).re / Complex.normSq d

lemma par_affine (a d x y : ℂ) (l m : ℝ) (h : l + m = 1) :
    par a d (l • x + m • y) = l * par a d x + m * par a d y := by
  unfold par
  have : l • x + m • y - a = (l : ℂ) * (x - a) + (m : ℂ) * (y - a) := by
    rw [Complex.real_smul, Complex.real_smul]
    have : (l : ℂ) + m = 1 := by exact_mod_cast h
    linear_combination a * this
  rw [this]
  simp only [add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
  ring

lemma par_pt (a d : ℂ) (hd : d ≠ 0) (c : ℝ) : par a d (a + c * d) = c := by
  unfold par
  rw [add_sub_cancel_left, mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul]
  rw [Complex.ofReal_re, mul_div_assoc, div_self (Complex.normSq_pos.2 hd).ne', mul_one]

lemma on_line (a d y : ℂ) (hd : d ≠ 0) (h : cr d (y - a) = 0) :
    y = a + (par a d y : ℂ) * d := by
  have hn : (Complex.normSq d : ℝ) ≠ 0 := (Complex.normSq_pos.2 hd).ne'
  have him : ((y - a) * (starRingEnd ℂ) d).im = 0 := by
    simp only [cr, Complex.sub_re, Complex.sub_im] at h
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    linarith
  have hreal : (y - a) * (starRingEnd ℂ) d = (((y - a) * (starRingEnd ℂ) d).re : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  have key : (y - a) * (Complex.normSq d : ℂ) = (((y - a) * (starRingEnd ℂ) d).re : ℂ) * d := by
    rw [← hreal, ← Complex.mul_conj]; ring
  unfold par
  have hn' : (Complex.normSq d : ℂ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp
  linear_combination key

lemma cr_pt (a d : ℂ) (c : ℝ) : cr d (a + c * d - a) = 0 := by
  simp [cr]; ring

lemma openSeg_param (a d : ℂ) (p1 p2 c : ℝ) (h : (p1 < c ∧ c < p2) ∨ (p2 < c ∧ c < p1)) :
    a + (c : ℂ) * d ∈ openSegment ℝ (a + (p1 : ℂ) * d) (a + (p2 : ℂ) * d) := by
  have key : ∀ q1 q2 : ℝ, q1 < c → c < q2 →
      a + (c : ℂ) * d ∈ openSegment ℝ (a + (q1 : ℂ) * d) (a + (q2 : ℂ) * d) := by
    intro q1 q2 h1 h2
    refine ⟨(q2 - c) / (q2 - q1), (c - q1) / (q2 - q1), by apply div_pos <;> linarith,
      by apply div_pos <;> linarith,
      by rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring, ?_⟩
    rw [Complex.real_smul, Complex.real_smul]
    have : (q2 : ℂ) - q1 ≠ 0 := by exact_mod_cast (show q2 - q1 ≠ 0 by linarith)
    push_cast
    field_simp
    ring
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key p1 p2 h1 h2
  · rw [openSegment_symm]; exact key p2 p1 h1 h2

lemma seg_param (a d : ℂ) (p1 p2 c : ℝ) (h : (p1 ≤ c ∧ c ≤ p2) ∨ (p2 ≤ c ∧ c ≤ p1)) :
    a + (c : ℂ) * d ∈ segment ℝ (a + (p1 : ℂ) * d) (a + (p2 : ℂ) * d) := by
  rcases eq_or_ne c p1 with rfl | h1
  · exact left_mem_segment _ _ _
  rcases eq_or_ne c p2 with rfl | h2
  · exact right_mem_segment _ _ _
  apply openSegment_subset_segment
  apply openSeg_param
  rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · left; exact ⟨lt_of_le_of_ne a1 (Ne.symm h1), lt_of_le_of_ne a2 h2⟩
  · right; exact ⟨lt_of_le_of_ne a1 (Ne.symm h2), lt_of_le_of_ne a2 h1⟩

lemma par_openSeg (a d : ℂ) {x y z : ℂ} (hz : z ∈ openSegment ℝ x y) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ l + m = 1 ∧ par a d z = l * par a d x + m * par a d y := by
  obtain ⟨l, m, hl, hm, hlm, rfl⟩ := hz
  exact ⟨l, m, hl, hm, hlm, par_affine a d x y l m hlm⟩

lemma par_seg (a d : ℂ) {x y z : ℂ} (hz : z ∈ segment ℝ x y) :
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ l + m = 1 ∧ par a d z = l * par a d x + m * par a d y := by
  obtain ⟨l, m, hl, hm, hlm, rfl⟩ := hz
  exact ⟨l, m, hl, hm, hlm, par_affine a d x y l m hlm⟩

lemma cr_affine (d a x y : ℂ) (l m : ℝ) (h : l + m = 1) :
    cr d (l • x + m • y - a) = l * cr d (x - a) + m * cr d (y - a) := by
  have hm : m = 1 - l := by linarith
  subst hm
  simp only [cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

lemma openSeg_infinite {x y : ℂ} (h : x ≠ y) : (openSegment ℝ x y).Infinite := by
  rw [openSegment_eq_image_lineMap]
  apply Set.Infinite.image
  · intro a _ b _ hab
    exact (AffineMap.lineMap_injective ℝ h) hab
  · exact Set.Ioo_infinite (by norm_num)

end line

section count
open Classical
variable {t : ℕ} {T : Fin t → Fin 3 → ℂ}

def Vs (T : Fin t → Fin 3 → ℂ) : Finset ℂ :=
  Finset.univ.image (fun q : Fin t × Fin 3 => T q.1 q.2)

lemma mem_Vs (i : Fin t) (m : Fin 3) : T i m ∈ Vs T :=
  Finset.mem_image.2 ⟨(i, m), Finset.mem_univ _, rfl⟩

lemma mem_Vs_iff {p : ℂ} : p ∈ Vs T ↔ ∃ i m, T i m = p := by
  unfold Vs; simp

def nS (T : Fin t → Fin 3 → ℂ) (i : Fin t) : ℕ := ((Vs T).filter (side (T i))).card
def nI (T : Fin t → Fin 3 → ℂ) (i : Fin t) : ℕ :=
  ((Vs T).filter (· ∈ interior (hull (T i)))).card
def nn (T : Fin t → Fin 3 → ℂ) (p : ℂ) : ℕ := (Finset.univ.filter (fun i => side (T i) p)).card
def ii (T : Fin t → Fin 3 → ℂ) (p : ℂ) : ℕ :=
  (Finset.univ.filter (fun i => p ∈ interior (hull (T i)))).card

lemma sum_θ_V {i : Fin t} (hD1 : D (T i) ≠ 0) :
    ∑ p ∈ Vs T, θ (T i) p = π + π * nS T i + 2 * π * nI T i := by
  unfold θ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have h1 : ∑ m, ∑ p ∈ Vs T, (if T i m = p then ang (T i) m else 0) = π := by
    have : ∀ m, ∑ p ∈ Vs T, (if T i m = p then ang (T i) m else 0) = ang (T i) m := by
      intro m
      rw [Finset.sum_ite_eq (Vs T) (T i m) (fun _ => ang (T i) m), if_pos (mem_Vs i m)]
    simp_rw [this]
    rw [Fin.sum_univ_three]; exact ang_sum hD1
  rw [h1, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  unfold nS nI; ring

lemma θ_int_of_mem_interior {T' : Fin 3 → ℂ} (hD : D T' ≠ 0) {p : ℂ}
    (h : p ∈ interior (hull T')) : θ T' p = 2 * π :=
  θ_interior hD ((mem_interior_iff hD p).1 h)

lemma σ_gt_count (hD : ∀ i, D (T i) ≠ 0) {p : ℂ} (hp : p ∈ Vs T) :
    π * nn T p + 2 * π * ii T p < σ T p := by
  obtain ⟨i0, m0, rfl⟩ := mem_Vs_iff.1 hp
  have key : ∀ i, π * (if side (T i) (T i0 m0) then 1 else 0) +
      2 * π * (if T i0 m0 ∈ interior (hull (T i)) then 1 else 0) +
      (if i = i0 then ang (T i0) m0 else 0) ≤ θ (T i) (T i0 m0) := by
    intro i
    by_cases hi : i = i0
    · subst hi
      have h1 : ¬ side (T i) (T i m0) := fun h => h.2.2 ⟨m0, rfl⟩
      have h2 : T i m0 ∉ interior (hull (T i)) := by
        rw [mem_interior_iff (hD i)]; push Not
        exact ⟨m0 + 1, by rw [bc_vertex (hD i)]; simp⟩
      rw [if_neg h1, if_neg h2, if_pos rfl, θ_vertex (hD i)]; simp
    · rw [if_neg hi]
      by_cases h1 : side (T i) (T i0 m0)
      · rw [if_pos h1, if_neg h1.2.1, θ_side (hD i) h1]; simp
      · by_cases h2 : T i0 m0 ∈ interior (hull (T i))
        · rw [if_neg h1, if_pos h2, θ_int_of_mem_interior (hD i) h2]; simp
        · rw [if_neg h1, if_neg h2]; simp; exact θ_nonneg (hD i) _
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ i0 (fun _ => ang (T i0) m0), if_pos (Finset.mem_univ _)]
    at hsum
  simp only [Finset.sum_boole] at hsum
  have := ang_pos (hD i0) m0
  unfold σ nn ii
  linarith

lemma vertex_bound (hD : ∀ i, D (T i) ≠ 0) (S : Set ℂ)
    (hσint : ∀ p ∈ Vs T, p ∈ S → σ T p ≤ 2 * π)
    (hσbd : ∀ p ∈ Vs T, p ∉ S → σ T p ≤ π) :
    ∀ p ∈ Vs T, nn T p + 2 * ii T p ≤ if p ∈ S then 1 else 0 := by
  intro p hp
  have h := σ_gt_count hD hp
  have hpi := pi_pos
  split_ifs with hS
  · have h2 := hσint p hp hS
    have : (nn T p : ℝ) + 2 * ii T p < 2 := by nlinarith
    have : nn T p + 2 * ii T p < 2 := by exact_mod_cast this
    omega
  · have h2 := hσbd p hp hS
    have : (nn T p : ℝ) + 2 * ii T p < 1 := by nlinarith
    have : nn T p + 2 * ii T p < 1 := by exact_mod_cast this
    omega

lemma sum_nn : ∑ p ∈ Vs T, nn T p = ∑ i, nS T i := by
  unfold nn nS
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

lemma sum_ii : ∑ p ∈ Vs T, ii T p = ∑ i, nI T i := by
  unfold ii nI
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

lemma angle_identity (hD : ∀ i, D (T i) ≠ 0) :
    ∑ p ∈ Vs T, σ T p = π * t + π * (∑ i, nS T i : ℕ) + 2 * π * (∑ i, nI T i : ℕ) := by
  unfold σ
  rw [Finset.sum_comm]
  simp_rw [sum_θ_V (hD _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp; ring

lemma NI_bound (hD : ∀ i, D (T i) ≠ 0) (S : Set ℂ)
    (hσint : ∀ p ∈ Vs T, p ∈ S → σ T p ≤ 2 * π)
    (hσbd : ∀ p ∈ Vs T, p ∉ S → σ T p ≤ π) :
    (∑ i, nS T i) + 2 * (∑ i, nI T i) ≤ ((Vs T).filter (· ∈ S)).card := by
  rw [← sum_nn, ← sum_ii, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.card_filter]
  exact Finset.sum_le_sum fun p hp => vertex_bound hD S hσint hσbd p hp

end count

section poly
open Classical

def E (c : ℕ → ℂ) (j : ℕ) (x : ℂ) : ℝ := cr (c (j + 1) - c j) (x - c j)

lemma E_affine (c : ℕ → ℂ) (j : ℕ) (x y : ℂ) (l m : ℝ) (h : l + m = 1) :
    E c j (l • x + m • y) = l * E c j x + m * E c j y := cr_affine _ _ _ _ _ _ h

lemma E_self (c : ℕ → ℂ) (j : ℕ) : E c j (c j) = 0 := by simp [E, cr]
lemma E_next (c : ℕ → ℂ) (j : ℕ) : E c j (c (j + 1)) = 0 := by simp [E, cr]; ring

lemma E_add (c : ℕ → ℂ) (j : ℕ) (x y : ℂ) : E c j (x + y) = E c j x + cr (c (j + 1) - c j) y := by
  simp only [E, cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; ring

variable {k : ℕ} {c : ℕ → ℂ}

lemma c_per (hper : ∀ m, c (m + k) = c m) (m n : ℕ) : c (m + k * n) = c m := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, ← add_assoc, hper, ih]

lemma c_mod (hper : ∀ m, c (m + k) = c m) (m : ℕ) : c (m % k) = c m := by
  conv_rhs => rw [← Nat.mod_add_div m k]
  rw [c_per hper]

lemma idx (hper : ∀ m, c (m + k) = c m) (j m : ℕ) (hj : j < k) :
    ∃ i < k, c (j + i) = c m ∧ (i = 0 → m % k = j) ∧
      (i = 1 → (m % k = j + 1 ∨ (j = k - 1 ∧ m % k = 0))) := by
  have hmk : m % k < k := Nat.mod_lt _ (by omega)
  by_cases h : j ≤ m % k
  · refine ⟨m % k - j, by omega, ?_, by omega, by omega⟩
    rw [show j + (m % k - j) = m % k by omega, c_mod hper]
  · refine ⟨m % k + k - j, by omega, ?_, by omega, by omega⟩
    rw [show j + (m % k + k - j) = m % k + k by omega, hper, c_mod hper]

variable (hk : 3 ≤ k) (hper : ∀ m, c (m + k) = c m)
  (hstrict : ∀ j i, 2 ≤ i → i < k → 0 < E c j (c (j + i)))
include hk hper hstrict

lemma E_corner_nonneg (j m : ℕ) (hj : j < k) : 0 ≤ E c j (c m) := by
  obtain ⟨i, hi, hc, -, -⟩ := idx hper j m hj
  rw [← hc]
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
  · simp [E_self]
  · simp [E_next]
  · exact (hstrict j i h2 hi).le

lemma E_corner_zero (j m : ℕ) (hj : j < k) (h : E c j (c m) = 0) :
    m % k = j ∨ m % k = j + 1 ∨ (j = k - 1 ∧ m % k = 0) := by
  obtain ⟨i, hi, hc, h0, h1⟩ := idx hper j m hj
  rw [← hc] at h
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
  · left; exact h0 rfl
  · right; exact h1 rfl
  · have := hstrict j i h2 hi; linarith

lemma d_ne (j : ℕ) : c (j + 1) - c j ≠ 0 := by
  intro h
  have := hstrict j 2 le_rfl (by omega)
  simp [E, h, cr] at this

lemma E_mod (j : ℕ) (x : ℂ) : E c (j % k) x = E c j x := by
  unfold E
  have : c (j % k + 1) = c (j + 1) := by
    rw [← c_mod hper (j % k + 1), ← c_mod hper (j + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [this, c_mod hper]

variable {P : Set ℂ} (hP : ∀ x, x ∈ P ↔ ∀ j < k, 0 ≤ E c j x)
include hP

lemma E_nonneg_P {x : ℂ} (hx : x ∈ P) (j : ℕ) : 0 ≤ E c j x := by
  rw [← E_mod hk hper hstrict j]; exact (hP x).1 hx _ (Nat.mod_lt _ (by omega))

lemma corner_mem (m : ℕ) : c m ∈ P :=
  (hP _).2 fun j hj => E_corner_nonneg hk hper hstrict j m hj

lemma P_convex : Convex ℝ P := by
  intro x hx y hy a b ha hb hab
  rw [hP]; intro j hj
  rw [E_affine c j x y a b hab]
  have := (hP x).1 hx j hj; have := (hP y).1 hy j hj
  positivity

lemma mem_interior_P (x : ℂ) : x ∈ interior P ↔ ∀ j < k, 0 < E c j x := by
  constructor
  · intro hx j hj
    have hxP := interior_subset hx
    rcases ((hP x).1 hxP j hj).lt_or_eq with h | h
    · exact h
    exfalso
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    set d := c (j + 1) - c j with hd_def
    have hd : d ≠ 0 := d_ne hk hper hstrict j
    set w : ℂ := -(Complex.I * d) with hw
    have hcw : cr d w = - Complex.normSq d := by
      rw [hw]; simp [cr, Complex.normSq_apply]; ring
    set s : ℝ := ε / (2 * (‖w‖ + 1)) with hs_def
    have hs : 0 < s := by positivity
    have hy : x + (s : ℂ) * w ∈ ball x ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs, hs_def]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h1 := (hP _).1 (hball hy) j hj
    rw [E_add, ← h] at h1
    have h2 : cr d ((s : ℂ) * w) = s * cr d w := by simp [cr]; ring
    rw [← hd_def, h2, hcw] at h1
    have : 0 < Complex.normSq d := Complex.normSq_pos.2 hd
    nlinarith
  · intro h
    have hopen : IsOpen {x | ∀ j < k, 0 < E c j x} := by
      have : {x | ∀ j < k, 0 < E c j x} = ⋂ j ∈ Finset.range k, {x | 0 < E c j x} := by
        ext x; simp
      rw [this]
      apply isOpen_biInter_finset
      intro j _
      exact isOpen_lt continuous_const (by unfold E cr; fun_prop)
    have hsub : {x | ∀ j < k, 0 < E c j x} ⊆ P := fun y hy =>
      (hP y).2 fun j hj => (hy j hj).le
    exact interior_maximal hsub hopen h

lemma bd_E_zero {x : ℂ} (hx : x ∈ P) (hxi : x ∉ interior P) : ∃ j < k, E c j x = 0 := by
  rw [mem_interior_P hk hper hstrict hP] at hxi
  push Not at hxi
  obtain ⟨j, hj, h⟩ := hxi
  exact ⟨j, hj, le_antisymm h ((hP x).1 hx j hj)⟩

lemma not_interior_of_E_zero {x : ℂ} {j : ℕ} (h : E c j x = 0) : x ∉ interior P := by
  rw [mem_interior_P hk hper hstrict hP]; push Not
  refine ⟨j % k, Nat.mod_lt _ (by omega), ?_⟩
  rw [E_mod hk hper hstrict, h]

lemma edge_par {x : ℂ} (hx : x ∈ P) {j : ℕ} (h : E c j x = 0) :
    0 ≤ par (c j) (c (j + 1) - c j) x ∧ par (c j) (c (j + 1) - c j) x ≤ 1 := by
  have hd := d_ne hk hper hstrict j
  have hx' := on_line (c j) (c (j + 1) - c j) x hd h
  set τ := par (c j) (c (j + 1) - c j) x
  constructor
  · -- use E_{j+k-1}
    have h1 := E_nonneg_P hk hper hstrict hP hx (j + k - 1)
    have h2 := hstrict (j + k - 1) 2 le_rfl (by omega)
    have e1 : c (j + k - 1 + 1) = c j := by rw [show j + k - 1 + 1 = j + k by omega, hper]
    have e2 : c (j + k - 1 + 2) = c (j + 1) := by
      rw [show j + k - 1 + 2 = j + 1 + k by omega, hper]
    unfold E at h1 h2
    rw [e1] at h1
    rw [e1, e2] at h2
    rw [hx'] at h1
    set u := c j - c (j + k - 1)
    have k1 : cr u (c j + ↑τ * (c (j + 1) - c j) - c (j + k - 1)) =
        cr u u + τ * cr u (c (j + 1) - c j) := by
      simp only [cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, u]; ring
    have k2 : cr u (c (j + 1) - c (j + k - 1)) = cr u u + cr u (c (j + 1) - c j) := by
      simp only [cr, Complex.sub_re, Complex.sub_im, u]; ring
    rw [k1, cr_self] at h1
    rw [k2, cr_self] at h2
    nlinarith
  · have h1 := E_nonneg_P hk hper hstrict hP hx (j + 1)
    have h2 := hstrict j 2 le_rfl (by omega)
    unfold E at h1 h2
    rw [hx'] at h1
    set u := c (j + 1 + 1) - c (j + 1)
    have k1 : cr u (c j + ↑τ * (c (j + 1) - c j) - c (j + 1)) =
        (τ - 1) * cr u (c (j + 1) - c j) := by
      simp only [cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, u]; ring
    have k2 : cr (c (j + 1) - c j) (c (j + 2) - c j) = - cr u (c (j + 1) - c j) := by
      simp only [cr, Complex.sub_re, Complex.sub_im, u]; ring
    rw [k1] at h1
    rw [k2] at h2
    nlinarith

lemma corner_in_V {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0)
    (hcov : P = ⋃ i, hull (T i)) (m : ℕ) : c m ∈ Vs T := by
  have hm := corner_mem hk hper hstrict hP m
  rw [hcov, mem_iUnion] at hm
  obtain ⟨i, hi⟩ := hm
  have hb := (mem_hull_iff (hD i) _).1 hi
  have hs := bc_sum (hD i) (c m)
  have hcomb := bc_combo (hD i) (c m)
  -- E_m and E_{m+k-1} vanish at c m, hence at every vertex with positive weight
  have hvert : ∀ jj, E c jj (c m) = 0 → ∀ v, 0 < bc (T i) v (c m) → E c jj (T i v) = 0 := by
    intro jj hjj v hv
    have hT : ∀ w, T i w ∈ P := fun w => by rw [hcov]; exact mem_iUnion.2 ⟨i, T_mem_hull w⟩
    have e : E c jj (c m) = bc (T i) 0 (c m) * E c jj (T i 0) + bc (T i) 1 (c m) * E c jj (T i 1)
        + bc (T i) 2 (c m) * E c jj (T i 2) := by
      conv_lhs => rw [hcomb]
      simp only [E, cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      have : bc (T i) 0 (c m) = 1 - bc (T i) 1 (c m) - bc (T i) 2 (c m) := by linarith
      rw [this]; ring
    have n0 := E_nonneg_P hk hper hstrict hP (hT 0) jj
    have n1 := E_nonneg_P hk hper hstrict hP (hT 1) jj
    have n2 := E_nonneg_P hk hper hstrict hP (hT 2) jj
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
    rw [hjj] at e
    have z0 : bc (T i) 0 (c m) * E c jj (T i 0) = 0 := by
      nlinarith [mul_nonneg b0 n0, mul_nonneg b1 n1, mul_nonneg b2 n2]
    have z1 : bc (T i) 1 (c m) * E c jj (T i 1) = 0 := by
      nlinarith [mul_nonneg b0 n0, mul_nonneg b1 n1, mul_nonneg b2 n2]
    have z2 : bc (T i) 2 (c m) * E c jj (T i 2) = 0 := by
      nlinarith [mul_nonneg b0 n0, mul_nonneg b1 n1, mul_nonneg b2 n2]
    fin_cases v
    · exact (mul_eq_zero.1 z0).resolve_left hv.ne'
    · exact (mul_eq_zero.1 z1).resolve_left hv.ne'
    · exact (mul_eq_zero.1 z2).resolve_left hv.ne'
  have hv : ∃ v, 0 < bc (T i) v (c m) := by
    by_contra hc; push Not at hc
    have := hc 0; have := hc 1; have := hc 2; linarith
  obtain ⟨v, hv⟩ := hv
  have e1 : E c m (T i v) = 0 := hvert m (E_self c m) v hv
  have e2 : E c (m + k - 1) (T i v) = 0 := by
    apply hvert _ _ v hv
    unfold E; rw [show m + k - 1 + 1 = m + k by omega, hper]; simp [cr]; ring
  have hTP : T i v ∈ P := by rw [hcov]; exact mem_iUnion.2 ⟨i, T_mem_hull v⟩
  -- T i v lies on edge m with parameter 0
  have hd := d_ne hk hper hstrict m
  have hx' := on_line (c m) (c (m + 1) - c m) (T i v) hd e1
  set τ := par (c m) (c (m + 1) - c m) (T i v)
  have h2 := hstrict (m + k - 1) 2 le_rfl (by omega)
  have ee1 : c (m + k - 1 + 1) = c m := by rw [show m + k - 1 + 1 = m + k by omega, hper]
  have ee2 : c (m + k - 1 + 2) = c (m + 1) := by
    rw [show m + k - 1 + 2 = m + 1 + k by omega, hper]
  unfold E at e2 h2
  rw [ee1] at e2; rw [ee1, ee2] at h2
  rw [hx'] at e2
  set u := c m - c (m + k - 1)
  have k1 : cr u (c m + ↑τ * (c (m + 1) - c m) - c (m + k - 1)) =
      cr u u + τ * cr u (c (m + 1) - c m) := by
    simp only [cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, u]; ring
  have k2 : cr u (c (m + 1) - c (m + k - 1)) = cr u u + cr u (c (m + 1) - c m) := by
    simp only [cr, Complex.sub_re, Complex.sub_im, u]; ring
  rw [k1, cr_self] at e2
  rw [k2, cr_self] at h2
  have hτ : τ = 0 := by
    rcases mul_eq_zero.1 (show τ * cr u (c (m + 1) - c m) = 0 by linarith) with h | h
    · exact h
    · linarith
  rw [hτ] at hx'
  have : T i v = c m := by rw [hx']; simp
  rw [← this]; exact mem_Vs i v

end poly

section polysigma
open Classical

variable {k : ℕ} {c : ℕ → ℂ} (hk : 3 ≤ k) (hper : ∀ m, c (m + k) = c m)
  (hstrict : ∀ j i, 2 ≤ i → i < k → 0 < E c j (c (j + i)))
  {P : Set ℂ} (hP : ∀ x, x ∈ P ↔ ∀ j < k, 0 ≤ E c j x)
  {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0)
  (hdisj : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))))
  (hcov : P = ⋃ i, hull (T i))
include hk hper hstrict hP hD hdisj hcov

lemma σP_int {p : ℂ} (hp : p ∈ interior P) : σ T p = 2 * π := by
  rw [hcov] at hp; exact σ_interior hD hdisj hp

lemma σP_bd {p : ℂ} (hp : p ∈ P) (hpi : p ∉ interior P) : σ T p ≤ π := by
  obtain ⟨j, hj, h⟩ := bd_E_zero hk hper hstrict hP hp hpi
  apply σ_le_half hD hdisj (d_ne hk hper hstrict j)
  intro x hx
  rw [← hcov] at hx
  have := (hP x).1 hx j hj
  have e : E c j x = cr (c (j + 1) - c j) (x - p) + E c j p := by
    simp only [E, cr, Complex.sub_re, Complex.sub_im]; ring
  linarith

omit hdisj hcov hD in
lemma hull_sub_P (T' : Fin 3 → ℂ) (h : ∀ m, T' m ∈ P) : hull T' ⊆ P :=
  convexHull_min (by rintro _ ⟨m, rfl⟩; exact h m) (P_convex hk hper hstrict hP)

lemma σP_edge {p : ℂ} (hp : p ∈ P) (hpi : p ∉ interior P) (hpc : ∀ m, p ≠ c m) :
    π ≤ σ T p := by
  obtain ⟨j, hj, h⟩ := bd_E_zero hk hper hstrict hP hp hpi
  have hd := d_ne hk hper hstrict j
  obtain ⟨h0, h1⟩ := edge_par hk hper hstrict hP hp h
  have hx' := on_line (c j) (c (j + 1) - c j) p hd h
  set τ := par (c j) (c (j + 1) - c j) p
  have hτ0 : τ ≠ 0 := fun e => hpc j (by rw [hx', e]; simp)
  have hτ1 : τ ≠ 1 := fun e => hpc (j + 1) (by rw [hx', e]; simp)
  set T'' : Fin 3 → ℂ := ![c (j + 2), c j, c (j + 1)]
  have hD'' : D T'' ≠ 0 := by
    have := hstrict j 2 le_rfl (by omega)
    unfold E at this
    have e : D T'' = cr (c (j + 1) - c j) (c (j + 2) - c j) := by
      simp only [D, T'', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, cr, Complex.sub_re, Complex.sub_im]; ring
    rw [e]; exact this.ne'
  have hsub : hull T'' ⊆ ⋃ i, hull (T i) := by
    rw [← hcov]; apply hull_sub_P hk hper hstrict hP
    intro m; fin_cases m <;> exact corner_mem hk hper hstrict hP _
  have hside : side T'' p := by
    apply side_of_openSeg hD'' (s := 0)
    simp only [T'', f01, f02, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hx']
    have := openSeg_param (c j) (c (j + 1) - c j) 0 1 τ
      (Or.inl ⟨lt_of_le_of_ne h0 (Ne.symm hτ0), lt_of_le_of_ne h1 hτ1⟩)
    simpa using this
  have := σ_ge_sub hD hdisj (p := p) hD'' hsub
  rwa [θ_side hD'' hside] at this

lemma σP_corner (hang : ∀ m, InnerProductGeometry.angle (c (m + 1) - c m) (c (m + k - 1) - c m)
    = π - 2 * π / k) (m : ℕ) : π - 2 * π / k ≤ σ T (c m) := by
  set T' : Fin 3 → ℂ := ![c m, c (m + 1), c (m + k - 1)]
  have hD' : D T' ≠ 0 := by
    have := hstrict m (k - 1) (by omega) (by omega)
    rw [show m + (k - 1) = m + k - 1 by omega] at this
    unfold E at this
    have e : D T' = cr (c (m + 1) - c m) (c (m + k - 1) - c m) := by
      simp [D, T']
    rw [e]; exact this.ne'
  have hsub : hull T' ⊆ ⋃ i, hull (T i) := by
    rw [← hcov]; apply hull_sub_P hk hper hstrict hP
    intro m; fin_cases m <;> exact corner_mem hk hper hstrict hP _
  have := σ_ge_sub hD hdisj (p := T' 0) hD' hsub
  rw [θ_vertex hD'] at this
  have ha : ang T' 0 = π - 2 * π / k := by
    simp only [ang, T', f01, f02, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact hang m
  rw [ha] at this
  simpa [T'] using this

omit hdisj hcov hD in
lemma corner_inj {m m' : ℕ} (hm : m < k) (hm' : m' < k) (h : c m = c m') : m = m' := by
  have e1 : E c m (c m') = 0 := by rw [← h]; exact E_self c m
  have r1 := E_corner_zero hk hper hstrict m m' hm e1
  set j2 := (m + k - 1) % k
  have hj2 : j2 < k := Nat.mod_lt _ (by omega)
  have e2 : E c j2 (c m') = 0 := by
    rw [E_mod hk hper hstrict, ← h]
    unfold E; rw [show m + k - 1 + 1 = m + k by omega, hper]; simp [cr]; ring
  have r2 := E_corner_zero hk hper hstrict j2 m' hj2 e2
  rw [Nat.mod_eq_of_lt hm'] at r1 r2
  have hj2' : j2 = if m = 0 then k - 1 else m - 1 := by
    simp only [j2]
    split_ifs with h0
    · subst h0; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show m + k - 1 = (m - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  split_ifs at hj2' <;> omega

lemma sum_σ_lower (hang : ∀ m, InnerProductGeometry.angle (c (m + 1) - c m) (c (m + k - 1) - c m)
    = π - 2 * π / k) :
    2 * π * ((Vs T).filter (· ∈ interior P)).card + π * ((Vs T).filter (· ∉ interior P)).card
      - 2 * π ≤ ∑ p ∈ Vs T, σ T p := by
  set C := (Finset.range k).image c
  have hCk : C.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact corner_inj hk hper hstrict hP (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  have hCsub : C ⊆ (Vs T).filter (· ∉ interior P) := by
    intro p hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_filter]
    exact ⟨corner_in_V hk hper hstrict hP hD hcov m,
      not_interior_of_E_zero hk hper hstrict hP (E_self c m)⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Vs T) (· ∈ interior P)]
  have h1 : ∑ p ∈ (Vs T).filter (· ∈ interior P), σ T p =
      2 * π * ((Vs T).filter (· ∈ interior P)).card := by
    rw [Finset.sum_congr rfl fun p hp => σP_int hk hper hstrict hP hD hdisj hcov
      (Finset.mem_filter.1 hp).2]
    simp; ring
  have h2 : ∑ p ∈ (Vs T).filter (· ∉ interior P),
      (π - if p ∈ C then 2 * π / k else 0) ≤ ∑ p ∈ (Vs T).filter (· ∉ interior P), σ T p := by
    apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpP : p ∈ P := by
      rw [hcov]; obtain ⟨i, m, rfl⟩ := mem_Vs_iff.1 hp.1
      exact mem_iUnion.2 ⟨i, T_mem_hull m⟩
    split_ifs with hC
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hC
      exact σP_corner hk hper hstrict hP hD hdisj hcov hang m
    · rw [sub_zero]
      apply σP_edge hk hper hstrict hP hD hdisj hcov hpP hp.2
      intro m hm
      apply hC
      rw [Finset.mem_image]
      refine ⟨m % k, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
      rw [c_mod hper, hm]
  have h3 : ∑ p ∈ (Vs T).filter (· ∉ interior P), (π - if p ∈ C then 2 * π / k else 0) =
      π * ((Vs T).filter (· ∉ interior P)).card - 2 * π := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hCsub, hCk]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    simp only [nsmul_eq_mul]; field_simp
  linarith

end polysigma

section sidecount1
open Classical

lemma half_planes (L L' : ℂ → ℝ) (hadd' : ∀ y z, L' (y + z) = L' y + L' z)
    (hsm' : ∀ (a : ℝ) y, L' (a * y) = a * L' y) (hadd : ∀ y z, L (y + z) = L y + L z)
    (hsm : ∀ (a : ℝ) y, L (a * y) = a * L y)
    (hz : ∃ z, 0 < L z) (hno : ¬ ∃ y, 0 < L y ∧ 0 < L' y) : ∀ w, L w = 0 → L' w = 0 := by
  intro w hw
  by_contra hne
  obtain ⟨z, hz⟩ := hz
  have key : ∀ w', L w' = 0 → 0 < L' w' → False := by
    intro w' h1 h2
    apply hno
    refine ⟨z + ((|L' z| + 1) / L' w' : ℝ) * w', ?_, ?_⟩
    · rw [hadd, hsm, h1, mul_zero, add_zero]; exact hz
    · rw [hadd', hsm', div_mul_cancel₀ _ h2.ne']
      linarith [neg_abs_le (L' z)]
  rcases lt_or_gt_of_ne hne with h | h
  · apply key ((-1 : ℝ) * w)
    · rw [hsm, hw, mul_zero]
    · rw [hsm']; linarith
  · exact key w hw h

lemma lin_pos_exists {T : Fin 3 → ℂ} (hD : D T ≠ 0) (s : Fin 3) : ∃ z, 0 < lin T s z := by
  have hd : T (s + 2) - T (s + 1) ≠ 0 := fun h => T_ne hD s (sub_eq_zero.1 h).symm
  refine ⟨(D T : ℂ) * (Complex.I * (T (s + 2) - T (s + 1))), ?_⟩
  have : lin T s ((D T : ℂ) * (Complex.I * (T (s + 2) - T (s + 1)))) =
      Complex.normSq (T (s + 2) - T (s + 1)) := by
    unfold lin
    rw [div_eq_iff hD]
    simp [cr, Complex.normSq_apply]; ring
  rw [this]; exact Complex.normSq_pos.2 hd

lemma ev_pos_near {f : ℂ → ℝ} (hf : Continuous f) {x : ℂ} (y : ℂ) (hx : 0 < f x) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ), 0 < f (x + (ε : ℂ) * y) := by
  apply eventually_nhdsWithin_of_eventually_nhds
  have ht : Tendsto (fun ε : ℝ => x + (ε : ℂ) * y) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun ε : ℝ => x + (ε : ℂ) * y) := by fun_prop
    simpa using this.tendsto 0
  exact (hf.tendsto x).comp ht |>.eventually (lt_mem_nhds hx)

lemma interior_of_open_side {T : Fin 3 → ℂ} (hD : D T ≠ 0) {s : Fin 3} {x : ℂ}
    (hx : x ∈ openSegment ℝ (T (s + 1)) (T (s + 2))) {y : ℂ} (hy : 0 < lin T s y) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ), x + (ε : ℂ) * y ∈ interior (hull T) := by
  obtain ⟨h0, h1, h2⟩ := (mem_openSeg_iff hD s x).1 hx
  filter_upwards [ev_pos_near (continuous_bc (T := T) (s + 1)) y h1,
    ev_pos_near (continuous_bc (T := T) (s + 2)) y h2, eventually_mem_nhdsWithin] with ε e1 e2 e3
  rw [mem_interior_iff hD]
  intro j
  rcases fin3_cases s j with rfl | rfl | rfl
  · rw [bc_add, lin_smul, h0, zero_add]; exact mul_pos e3 hy
  · exact e1
  · exact e2

lemma same_line {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0)
    (hdisj : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))))
    {i i' : Fin t} (hii : i ≠ i') {s s' : Fin 3} {x : ℂ}
    (hx : x ∈ openSegment ℝ (T i (s + 1)) (T i (s + 2)))
    (hx' : x ∈ openSegment ℝ (T i' (s' + 1)) (T i' (s' + 2))) :
    bc (T i) s (T i' (s' + 1)) = 0 ∧ bc (T i) s (T i' (s' + 2)) = 0 := by
  have hno : ¬ ∃ y, 0 < lin (T i') s' y ∧ 0 < lin (T i) s y := by
    rintro ⟨y, hy1, hy2⟩
    obtain ⟨ε, h1, h2⟩ := ((interior_of_open_side (hD i) hx hy2).and
      (interior_of_open_side (hD i') hx' hy1)).exists
    exact Set.disjoint_left.1 (hdisj hii) h1 h2
  have hp := half_planes (lin (T i') s') (lin (T i) s) (lin_add _) (lin_smul _) (lin_add _)
    (lin_smul _) (lin_pos_exists (hD i') s') hno
  obtain ⟨g0, -, -⟩ := (mem_openSeg_iff (hD i) s x).1 hx
  obtain ⟨g0', -, -⟩ := (mem_openSeg_iff (hD i') s' x).1 hx'
  constructor
  · have e := bc_sub (T := T i') s' (T i' (s' + 1)) x
    rw [bc_other1, g0', zero_add] at e
    rw [bc_sub s _ x, g0, zero_add]; exact hp _ e.symm
  · have e := bc_sub (T := T i') s' (T i' (s' + 2)) x
    rw [bc_other2, g0', zero_add] at e
    rw [bc_sub s _ x, g0, zero_add]; exact hp _ e.symm

lemma seg_line {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ segment ℝ a b) :
    z = a + (par a (b - a) z : ℂ) * (b - a) ∧ 0 ≤ par a (b - a) z ∧ par a (b - a) z ≤ 1 := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨l, m, hl, hm, hlm, rfl⟩ := hz
  have hcr : cr (b - a) (l • a + m • b - a) = 0 := by
    rw [cr_affine _ _ _ _ _ _ hlm]; simp [cr_self]; simp [cr]
  refine ⟨on_line a (b - a) _ hd hcr, ?_⟩
  have pa : par a (b - a) a = 0 := by
    have := par_pt a (b - a) hd 0; simpa using this
  have pb : par a (b - a) b = 1 := by
    have := par_pt a (b - a) hd 1; simpa using this
  rw [par_affine _ _ _ _ _ _ hlm, pa, pb]
  constructor <;> nlinarith

lemma common_point (V : Finset ℂ) (a d : ℂ) (hd : d ≠ 0) (p0 f1 f2 : ℝ) (h1 : p0 < f1)
    (h2 : p0 < f2) : ∃ τ, p0 < τ ∧ τ < f1 ∧ τ < f2 ∧ a + (τ : ℂ) * d ∉ V := by
  set m := min f1 f2
  have hm : p0 < m := lt_min h1 h2
  have hne : a + (p0 : ℂ) * d ≠ a + (m : ℂ) * d := by
    intro h
    have := congrArg (par a d) h
    rw [par_pt a d hd, par_pt a d hd] at this
    linarith
  obtain ⟨y, hy, hyV⟩ := (openSeg_infinite hne).exists_notMem_finset V
  have hcr : cr d (y - a) = 0 := by
    obtain ⟨l, mm, -, -, hlm, rfl⟩ := hy
    rw [cr_affine _ _ _ _ _ _ hlm, cr_pt, cr_pt]; ring
  obtain ⟨l, mm, hl, hmm, hlm, hpar⟩ := par_openSeg a d hy
  rw [par_pt a d hd, par_pt a d hd] at hpar
  have k1 := mul_pos hmm (sub_pos.2 hm)
  have k2 := mul_pos hl (sub_pos.2 hm)
  have e1 : par a d y = p0 + mm * (m - p0) := by rw [hpar, show l = 1 - mm by linarith]; ring
  have e2 : par a d y = m - l * (m - p0) := by rw [hpar, show mm = 1 - l by linarith]; ring
  refine ⟨par a d y, by linarith, ?_, ?_, by rw [← on_line a d y hd hcr]; exact hyV⟩
  · have : m ≤ f1 := min_le_left _ _; linarith
  · have : m ≤ f2 := min_le_right _ _; linarith

lemma pi_card_le_σ {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0) {y : ℂ}
    (S : Finset (Fin t)) (h : ∀ i ∈ S, side (T i) y) : π * S.card ≤ σ T y := by
  unfold σ
  calc π * S.card = ∑ i ∈ S, θ (T i) y := by
        rw [Finset.sum_congr rfl fun i hi => θ_side (hD i) (h i hi)]; simp; ring
    _ ≤ ∑ i, θ (T i) y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => θ_nonneg (hD i) y

end sidecount1

section sidecount2
open Classical

def sA {t : ℕ} (T : Fin t → Fin 3 → ℂ) (q : Fin t × Fin 3) : ℂ := T q.1 (q.2 + 1)
def sB {t : ℕ} (T : Fin t → Fin 3 → ℂ) (q : Fin t × Fin 3) : ℂ := T q.1 (q.2 + 2)
def nO {t : ℕ} (T : Fin t → Fin 3 → ℂ) (q : Fin t × Fin 3) : ℕ :=
  ((Vs T).filter (· ∈ openSegment ℝ (sA T q) (sB T q))).card
def bdS {t : ℕ} (k : ℕ) (c : ℕ → ℂ) (T : Fin t → Fin 3 → ℂ) (q : Fin t × Fin 3) : Prop :=
  ∃ j < k, E c j (sA T q) = 0 ∧ E c j (sB T q) = 0

lemma sum_nO {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0) :
    ∑ q, nO T q = ∑ i, nS T i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold nO nS
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hs : side (T i) p
  · obtain ⟨s0, hs0⟩ := (side_iff_exists (hD i) p).1 hs
    rw [if_pos hs, Finset.sum_eq_single s0]
    · exact if_pos hs0
    · intro b _ hb
      exact if_neg (fun h => hb (openSeg_unique (hD i) h hs0))
    · simp
  · rw [if_neg hs]; apply Finset.sum_eq_zero; intro s _
    exact if_neg (fun h => hs (side_of_openSeg (hD i) h))

lemma s_ne {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0) (q : Fin t × Fin 3) :
    sA T q ≠ sB T q := T_ne (hD q.1) q.2

lemma s12_ne (s : Fin 3) : s + 1 ≠ s + 2 := by fin_cases s <;> decide

lemma E_on_seg (c : ℕ → ℂ) (a b : ℕ) (τ : ℝ) :
    E c b (c a + (τ : ℂ) * (c (a + 1) - c a)) = (1 - τ) * E c b (c a) + τ * E c b (c (a + 1)) := by
  simp only [E, cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

lemma vert_P {P : Set ℂ} {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hcov : P = ⋃ i, hull (T i))
    (i : Fin t) (m : Fin 3) : T i m ∈ P := by
  rw [hcov]; exact mem_iUnion.2 ⟨i, T_mem_hull m⟩

variable {k : ℕ} {c : ℕ → ℂ} (hk : 3 ≤ k) (hper : ∀ m, c (m + k) = c m)
  (hstrict : ∀ j i, 2 ≤ i → i < k → 0 < E c j (c (j + i)))
  {P : Set ℂ} (hP : ∀ x, x ∈ P ↔ ∀ j < k, 0 ≤ E c j x)
  {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0)
  (hdisj : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))))
  (hcov : P = ⋃ i, hull (T i))
  (hNS : ∀ i i', i ≠ i' → ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' →
    dist (T i a) (T i b) ≠ dist (T i' a') (T i' b'))
include hk hper hstrict hP hD hdisj hcov

omit hdisj in
lemma intSide_open (q : Fin t × Fin 3) (h : ¬ bdS k c T q) :
    openSegment ℝ (sA T q) (sB T q) ⊆ interior P := by
  intro x hx
  by_contra hxi
  have hxP : x ∈ P := by rw [hcov]; exact mem_iUnion.2 ⟨q.1, openSeg_sub_hull q.2 hx⟩
  obtain ⟨j, hj, hE⟩ := bd_E_zero hk hper hstrict hP hxP hxi
  apply h
  refine ⟨j, hj, ?_⟩
  obtain ⟨l, m, hl, hm, hlm, rfl⟩ := hx
  rw [E_affine _ _ _ _ _ _ hlm] at hE
  have h1 := E_nonneg_P hk hper hstrict hP (vert_P hcov q.1 (q.2 + 1)) j
  have h2 := E_nonneg_P hk hper hstrict hP (vert_P hcov q.1 (q.2 + 2)) j
  simp only [sA, sB] at hE ⊢
  constructor <;> nlinarith [mul_nonneg hl.le h1, mul_nonneg hm.le h2]

include hNS in
lemma opp_exists (q : Fin t × Fin 3) (hq : ¬ bdS k c T q) (h0 : nO T q = 0) :
    ∃ q' : Fin t × Fin 3, q'.1 ≠ q.1 ∧ 0 < nO T q' ∧ sA T q ∈ segment ℝ (sA T q') (sB T q') ∧
      sB T q ∈ segment ℝ (sA T q') (sB T q') := by
  obtain ⟨i, s⟩ := q
  have hAB := s_ne hD (i, s)
  obtain ⟨x, hxO, hxV⟩ := (openSeg_infinite hAB).exists_notMem_finset (Vs T)
  have hxint := intSide_open hk hper hstrict hP hD hcov (i, s) hq hxO
  have hσ := σP_int hk hper hstrict hP hD hdisj hcov hxint
  change x ∈ openSegment ℝ (T i (s + 1)) (T i (s + 2)) at hxO
  change T i (s + 1) ≠ T i (s + 2) at hAB
  have hθi : θ (T i) x = π := θ_side (hD i) (side_of_openSeg (hD i) hxO)
  have hsplit := Finset.add_sum_erase Finset.univ (fun i' => θ (T i') x) (Finset.mem_univ i)
  have hrest : ∑ i' ∈ Finset.univ.erase i, θ (T i') x = π := by
    unfold σ at hσ; linarith
  obtain ⟨i', hi'e, hpos⟩ : ∃ i' ∈ Finset.univ.erase i, 0 < θ (T i') x := by
    by_contra hc; push Not at hc
    have := Finset.sum_nonpos hc
    linarith [pi_pos]
  have hii : i' ≠ i := Finset.ne_of_mem_erase hi'e
  have hxh : x ∈ hull (T i') := by
    by_contra hc; rw [θ_out hc] at hpos; exact lt_irrefl _ hpos
  rcases trich (hD i') hxh with hall | ⟨s', g0, g1, g2⟩ | ⟨m, -, -, hxm⟩
  · exfalso
    have h2 := θ_interior (hD i') hall
    have := Finset.single_le_sum (f := fun j => θ (T j) x) (fun j _ => θ_nonneg (hD j) x) hi'e
    linarith [pi_pos]
  rotate_left
  · exact absurd (hxm ▸ mem_Vs i' m) hxV
  have hx' : x ∈ openSegment ℝ (T i' (s' + 1)) (T i' (s' + 2)) :=
    (mem_openSeg_iff (hD i') s' x).2 ⟨g0, g1, g2⟩
  obtain ⟨hA'l, hB'l⟩ := same_line hD hdisj hii.symm hxO hx'
  set A := T i (s + 1)
  set B := T i (s + 2)
  set A' := T i' (s' + 1)
  set B' := T i' (s' + 2)
  set d := B - A with hd_def
  have hd : d ≠ 0 := sub_ne_zero.2 hAB.symm
  have hz0 : A + ((0:ℝ) : ℂ) * d = A := by push_cast; ring
  have hz1 : A + ((1:ℝ) : ℂ) * d = B := by rw [hd_def]; push_cast; ring
  have online : ∀ y, bc (T i) s y = 0 → y = A + (par A d y : ℂ) * d := fun y hy => by
    rw [bc_side_eq, div_eq_zero_iff] at hy
    exact on_line A d y hd (hy.resolve_right (hD i))
  have eA'0 := online A' hA'l
  have eB'0 := online B' hB'l
  obtain ⟨α, hαd⟩ : ∃ α, par A d A' = α := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, par A d B' = β := ⟨_, rfl⟩
  have eA' : A' = A + (α : ℂ) * d := by rw [← hαd]; exact eA'0
  have eB' : B' = A + (β : ℂ) * d := by rw [← hβd]; exact eB'0
  have pA : par A d A = 0 := by have := par_pt A d hd 0; rwa [hz0] at this
  have pB : par A d B = 1 := by have := par_pt A d hd 1; rwa [hz1] at this
  have notin : ∀ y ∈ Vs T, y ∉ openSegment ℝ A B := by
    intro y hy hyO
    have : 0 < nO T (i, s) := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hyO⟩⟩
    omega
  have segAB : ∀ γ : ℝ, 0 < γ → γ < 1 → A + (γ : ℂ) * d ∈ openSegment ℝ A B := by
    intro γ h1 h2
    have := openSeg_param A d 0 1 γ (Or.inl ⟨h1, h2⟩)
    rwa [hz0, hz1] at this
  have hα : α ≤ 0 ∨ 1 ≤ α := by
    by_contra hc; push Not at hc
    exact notin A' (mem_Vs i' _) (eA' ▸ segAB α hc.1 hc.2)
  have hβ : β ≤ 0 ∨ 1 ≤ β := by
    by_contra hc; push Not at hc
    exact notin B' (mem_Vs i' _) (eB' ▸ segAB β hc.1 hc.2)
  have hcase : (α ≤ 0 ∧ 1 ≤ β) ∨ (β ≤ 0 ∧ 1 ≤ α) := by
    obtain ⟨l, m, hl, hm, hlm, e⟩ := par_openSeg A d hx'
    obtain ⟨l2, m2, hl2, hm2, hlm2, e2⟩ := par_openSeg A d hxO
    rw [hαd, hβd] at e
    rw [pA, pB] at e2
    rcases hα with ha | ha <;> rcases hβ with hb | hb
    · exfalso
      nlinarith [mul_nonneg hl.le (neg_nonneg.2 ha), mul_nonneg hm.le (neg_nonneg.2 hb)]
    · left; exact ⟨ha, hb⟩
    · right; exact ⟨hb, ha⟩
    · exfalso
      nlinarith [mul_nonneg hl.le (sub_nonneg.2 ha), mul_nonneg hm.le (sub_nonneg.2 hb)]
  have hseg := fun c (h : (α ≤ c ∧ c ≤ β) ∨ (β ≤ c ∧ c ≤ α)) => seg_param A d α β c h
  have hoseg := fun c (h : (α < c ∧ c < β) ∨ (β < c ∧ c < α)) => openSeg_param A d α β c h
  rw [← eA', ← eB'] at hseg hoseg
  refine ⟨(i', s'), hii, ?_, ?_, ?_⟩
  · have key : A ∈ openSegment ℝ A' B' ∨ B ∈ openSegment ℝ A' B' := by
      rcases hcase with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rcases ha.lt_or_eq with ha' | ha'
        · left; have := hoseg 0 (Or.inl ⟨ha', by linarith⟩); rwa [hz0] at this
        · rcases hb.lt_or_eq with hb' | hb'
          · right; have := hoseg 1 (Or.inl ⟨by linarith, hb'⟩); rwa [hz1] at this
          · exfalso
            have e1 : A' = A := by rw [eA', ha']; push_cast; ring
            have e2 : B' = B := by rw [eB', ← hb', hz1]
            exact hNS i i' hii.symm (s + 1) (s + 2) (s' + 1) (s' + 2) (s12_ne s) (s12_ne s')
              (by show dist A B = dist A' B'; rw [e1, e2])
      · rcases hb.lt_or_eq with hb' | hb'
        · left; have := hoseg 0 (Or.inr ⟨hb', by linarith⟩); rwa [hz0] at this
        · rcases ha.lt_or_eq with ha' | ha'
          · right; have := hoseg 1 (Or.inr ⟨by linarith, ha'⟩); rwa [hz1] at this
          · exfalso
            have e1 : B' = A := by rw [eB', hb']; push_cast; ring
            have e2 : A' = B := by rw [eA', ← ha', hz1]
            exact hNS i i' hii.symm (s + 1) (s + 2) (s' + 1) (s' + 2) (s12_ne s) (s12_ne s')
              (by show dist A B = dist A' B'; rw [e1, e2, dist_comm])
    unfold nO
    rcases key with h | h
    · exact Finset.card_pos.2 ⟨A, Finset.mem_filter.2 ⟨mem_Vs i _, h⟩⟩
    · exact Finset.card_pos.2 ⟨B, Finset.mem_filter.2 ⟨mem_Vs i _, h⟩⟩
  · show A ∈ segment ℝ A' B'
    rcases hcase with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have := hseg 0 (Or.inl ⟨ha, by linarith⟩); rwa [hz0] at this
    · have := hseg 0 (Or.inr ⟨hb, by linarith⟩); rwa [hz0] at this
  · show B ∈ segment ℝ A' B'
    rcases hcase with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have := hseg 1 (Or.inl ⟨by linarith, hb⟩); rwa [hz1] at this
    · have := hseg 1 (Or.inr ⟨by linarith, ha⟩); rwa [hz1] at this

end sidecount2

section sidecount3
open Classical

def nearP (a d X Y : ℂ) : ℂ := if par a d X ≤ par a d Y then X else Y

lemma near_spec {a d X Y : ℂ} (hXY : X ≠ Y) (eX : X = a + (par a d X : ℂ) * d)
    (eY : Y = a + (par a d Y : ℂ) * d) :
    ∃ Z, openSegment ℝ (nearP a d X Y) Z = openSegment ℝ X Y ∧
      par a d (nearP a d X Y) < par a d Z ∧ (Z = X ∨ Z = Y) ∧
      (nearP a d X Y = X ∨ nearP a d X Y = Y) ∧
      nearP a d X Y = a + (par a d (nearP a d X Y) : ℂ) * d ∧ Z = a + (par a d Z : ℂ) * d := by
  unfold nearP
  split_ifs with h
  · refine ⟨Y, rfl, lt_of_le_of_ne h fun e => hXY ?_, Or.inr rfl, Or.inl rfl, eX, eY⟩
    rw [eX, eY, e]
  · refine ⟨X, openSegment_symm ℝ Y X, lt_of_not_ge h, Or.inl rfl, Or.inr rfl, eY, eX⟩

lemma overlap (V : Finset ℂ) {a d X1 Y1 X2 Y2 : ℂ} (hd : d ≠ 0)
    (eX1 : X1 = a + (par a d X1 : ℂ) * d) (eY1 : Y1 = a + (par a d Y1 : ℂ) * d)
    (eX2 : X2 = a + (par a d X2 : ℂ) * d) (eY2 : Y2 = a + (par a d Y2 : ℂ) * d)
    (h1 : par a d X1 < par a d Y1) (h2 : par a d X2 < par a d Y2) (hX : X1 = X2) :
    ∃ τ : ℝ, par a d X1 < τ ∧ τ < par a d Y1 ∧ a + (τ : ℂ) * d ∉ V ∧
      a + (τ : ℂ) * d ∈ openSegment ℝ X1 Y1 ∧ a + (τ : ℂ) * d ∈ openSegment ℝ X2 Y2 := by
  rw [← hX] at h2
  obtain ⟨τ, t1, t2, t3, t4⟩ := common_point V a d hd (par a d X1) (par a d Y1) (par a d Y2) h1 h2
  refine ⟨τ, t1, t2, t4, ?_, ?_⟩
  · have := openSeg_param a d (par a d X1) (par a d Y1) τ (Or.inl ⟨t1, t2⟩)
    rwa [← eX1, ← eY1] at this
  · have := openSeg_param a d (par a d X1) (par a d Y2) τ (Or.inl ⟨t1, t3⟩)
    rw [hX] at this
    rwa [← eX2, ← eY2] at this

lemma side_sO {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0) {y : ℂ}
    (q : Fin t × Fin 3) (h : y ∈ openSegment ℝ (sA T q) (sB T q)) : side (T q.1) y :=
  side_of_openSeg (hD q.1) h

lemma sO_unique {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0) {y : ℂ}
    {q1 q2 : Fin t × Fin 3} (h : q1.1 = q2.1) (h1 : y ∈ openSegment ℝ (sA T q1) (sB T q1))
    (h2 : y ∈ openSegment ℝ (sA T q2) (sB T q2)) : q1 = q2 := by
  obtain ⟨i1, s1⟩ := q1
  obtain ⟨i2, s2⟩ := q2
  simp only at h
  subst h
  have := openSeg_unique (hD i1) h1 h2
  exact Prod.ext rfl this

def jf {t : ℕ} (k : ℕ) (c : ℕ → ℂ) (T : Fin t → Fin 3 → ℂ) (q : Fin t × Fin 3) : ℕ :=
  if h : bdS k c T q then Classical.choose h else 0

lemma jf_spec {t : ℕ} {k : ℕ} {c : ℕ → ℂ} {T : Fin t → Fin 3 → ℂ} {q : Fin t × Fin 3}
    (h : bdS k c T q) :
    jf k c T q < k ∧ E c (jf k c T q) (sA T q) = 0 ∧ E c (jf k c T q) (sB T q) = 0 := by
  unfold jf; rw [dif_pos h]; exact Classical.choose_spec h

variable {k : ℕ} {c : ℕ → ℂ} (hk : 3 ≤ k) (hper : ∀ m, c (m + k) = c m)
  (hstrict : ∀ j i, 2 ≤ i → i < k → 0 < E c j (c (j + i)))
  {P : Set ℂ} (hP : ∀ x, x ∈ P ↔ ∀ j < k, 0 ≤ E c j x)
  {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0)
  (hdisj : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))))
  (hcov : P = ⋃ i, hull (T i))
  (hNS : ∀ i i', i ≠ i' → ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' →
    dist (T i a) (T i b) ≠ dist (T i' a') (T i' b'))
include hk hper hstrict hP hD hdisj hcov

lemma fiber_bound (q' : Fin t × Fin 3) (F : Finset (Fin t × Fin 3))
    (hF : ∀ q ∈ F, ¬ bdS k c T q ∧ q.1 ≠ q'.1 ∧ sA T q ∈ segment ℝ (sA T q') (sB T q') ∧
      sB T q ∈ segment ℝ (sA T q') (sB T q')) :
    F.card ≤ nO T q' + 1 := by
  set A' := sA T q'
  set B' := sB T q'
  have hAB' : A' ≠ B' := s_ne hD q'
  set d := B' - A' with hd_def
  have hd : d ≠ 0 := sub_ne_zero.2 hAB'.symm
  have hz0 : A' + ((0:ℝ) : ℂ) * d = A' := by push_cast; ring
  have hz1 : A' + ((1:ℝ) : ℂ) * d = B' := by rw [hd_def]; push_cast; ring
  have line : ∀ z ∈ segment ℝ A' B',
      z = A' + (par A' d z : ℂ) * d ∧ 0 ≤ par A' d z ∧ par A' d z ≤ 1 :=
    fun z hz => seg_line hAB' hz
  have pB : par A' d B' = 1 := by have := par_pt A' d hd 1; rwa [hz1] at this
  calc F.card ≤ (insert A' ((Vs T).filter (· ∈ openSegment ℝ A' B'))).card := by
        apply Finset.card_le_card_of_injOn (fun q => nearP A' d (sA T q) (sB T q))
        · intro q hq
          obtain ⟨-, -, hA, hB⟩ := hF q hq
          obtain ⟨Z, -, hlt, hZ, hN, -, -⟩ :=
            near_spec (s_ne hD q) (line _ hA).1 (line _ hB).1
          simp only [Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff,
            Set.mem_setOf_eq]
          set w := nearP A' d (sA T q) (sB T q)
          have hwseg : w ∈ segment ℝ A' B' := by rcases hN with h | h <;> rw [h] <;> assumption
          have hZseg : Z ∈ segment ℝ A' B' := by rcases hZ with h | h <;> rw [h] <;> assumption
          have hwV : w ∈ Vs T := by rcases hN with h | h <;> rw [h] <;> exact mem_Vs _ _
          by_cases hwA : w = A'
          · left; exact hwA
          right; refine ⟨hwV, ?_⟩
          have hwB : w ≠ B' := by
            intro hwB
            have := (line Z hZseg).2.2
            rw [hwB, pB] at hlt
            linarith
          exact mem_openSegment_of_ne_left_right (Ne.symm hwA) (Ne.symm hwB) hwseg
        · intro q1 hq1 q2 hq2 hw
          simp only at hw
          obtain ⟨hb1, hne1, hA1, hB1⟩ := hF q1 hq1
          obtain ⟨-, hne2, hA2, hB2⟩ := hF q2 hq2
          obtain ⟨Z1, hZo1, hlt1, hZ1, hN1, eN1, eZ1⟩ :=
            near_spec (s_ne hD q1) (line _ hA1).1 (line _ hB1).1
          obtain ⟨Z2, hZo2, hlt2, -, -, eN2, eZ2⟩ :=
            near_spec (s_ne hD q2) (line _ hA2).1 (line _ hB2).1
          have p0 : 0 ≤ par A' d (nearP A' d (sA T q1) (sB T q1)) := by
            rcases hN1 with h | h <;> rw [h]
            exacts [(line _ hA1).2.1, (line _ hB1).2.1]
          have p1 : par A' d Z1 ≤ 1 := by
            rcases hZ1 with h | h <;> rw [h]
            exacts [(line _ hA1).2.2, (line _ hB1).2.2]
          obtain ⟨τ, t1, t2, -, hy1, hy2⟩ := overlap (Vs T) hd eN1 eZ1 eN2 eZ2 hlt1 hlt2 hw
          rw [hZo1] at hy1
          rw [hZo2] at hy2
          have hy' : A' + (τ : ℂ) * d ∈ openSegment ℝ A' B' := by
            have := openSeg_param A' d 0 1 τ (Or.inl ⟨by linarith, by linarith⟩)
            rwa [hz0, hz1] at this
          have hyint := intSide_open hk hper hstrict hP hD hcov q1 hb1 hy1
          have hσ := σP_int hk hper hstrict hP hD hdisj hcov hyint
          by_contra hq12
          have hi12 : q1.1 ≠ q2.1 := fun h => hq12 (sO_unique hD h hy1 hy2)
          have hcard := pi_card_le_σ hD ({q1.1, q2.1, q'.1} : Finset (Fin t)) (by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · exact side_sO hD q1 hy1
            · exact side_sO hD q2 hy2
            · exact side_sO hD q' hy')
          rw [Finset.card_eq_three.2 ⟨_, _, _, hi12, hne1, hne2, rfl⟩] at hcard
          push_cast at hcard
          linarith [pi_pos]
    _ ≤ nO T q' + 1 := Finset.card_insert_le _ _

include hNS in
lemma int_count :
    (Finset.univ.filter (fun q => ¬ bdS k c T q)).card ≤ 3 * ∑ q, nO T q := by
  set Q := Finset.univ.filter (fun q : Fin t × Fin 3 => ¬ bdS k c T q)
  set Pos := Finset.univ.filter (fun q : Fin t × Fin 3 => 0 < nO T q)
  let g : Fin t × Fin 3 → Fin t × Fin 3 := fun q =>
    if h : ¬ bdS k c T q ∧ nO T q = 0 then
      Classical.choose (opp_exists hk hper hstrict hP hD hdisj hcov hNS q h.1 h.2)
    else q
  have hg : ∀ q, (h : ¬ bdS k c T q ∧ nO T q = 0) → (g q).1 ≠ q.1 ∧ 0 < nO T (g q) ∧
      sA T q ∈ segment ℝ (sA T (g q)) (sB T (g q)) ∧
      sB T q ∈ segment ℝ (sA T (g q)) (sB T (g q)) := by
    intro q h
    simp only [g, dif_pos h]
    exact Classical.choose_spec (opp_exists hk hper hstrict hP hD hdisj hcov hNS q h.1 h.2)
  set Q0 := Q.filter (fun q => nO T q = 0)
  set Q1 := Q.filter (fun q => ¬ nO T q = 0)
  have hQ : Q.card = Q0.card + Q1.card := (Finset.card_filter_add_card_filter_not _).symm
  have hQ1 : Q1.card ≤ ∑ q ∈ Pos, nO T q := by
    calc Q1.card ≤ Pos.card := by
          apply Finset.card_le_card
          intro q hq
          simp only [Q1, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      _ = ∑ q ∈ Pos, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ Pos, nO T q := by
          apply Finset.sum_le_sum
          intro q hq
          simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          omega
  have hQ0 : Q0.card ≤ ∑ q ∈ Pos, 2 * nO T q := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Pos)]
    · apply Finset.sum_le_sum
      intro q' hq'
      simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      have := fiber_bound hk hper hstrict hP hD hdisj hcov q' (Q0.filter (fun q => g q = q')) (by
        intro q hq
        simp only [Q0, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨⟨hb, h0⟩, hgq⟩ := hq
        obtain ⟨a1, -, a3, a4⟩ := hg q ⟨hb, h0⟩
        rw [hgq] at a1 a3 a4
        exact ⟨hb, Ne.symm a1, a3, a4⟩)
      omega
    · intro q hq
      simp only [Q0, Q, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hq
      simp only [Pos, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact (hg q hq).2.1
  have hsub : ∑ q ∈ Pos, nO T q ≤ ∑ q, nO T q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [← Finset.mul_sum] at hQ0
  omega

omit hP hD hdisj hcov in
lemma corner_edge {j1 j2 : ℕ} (hj2 : j2 < k) {τ : ℝ} (hτ : τ < 1) (h0 : 0 ≤ τ)
    (h : E c j2 (c j1 + (τ : ℂ) * (c (j1 + 1) - c j1)) = 0) : E c j2 (c j1) = 0 := by
  rw [E_on_seg] at h
  have a1 := E_corner_nonneg hk hper hstrict j2 j1 hj2
  have a2 := E_corner_nonneg hk hper hstrict j2 (j1 + 1) hj2
  nlinarith [mul_nonneg h0 a2]

omit hP hD hdisj hcov in
lemma edge_eq {j1 j2 : ℕ} (hj1 : j1 < k) (hj2 : j2 < k) (h12 : E c j2 (c j1) = 0)
    (h21 : E c j1 (c j2) = 0) : j1 = j2 := by
  have a := E_corner_zero hk hper hstrict j2 j1 hj2 h12
  have b := E_corner_zero hk hper hstrict j1 j2 hj1 h21
  rw [Nat.mod_eq_of_lt hj1] at a
  rw [Nat.mod_eq_of_lt hj2] at b
  omega

lemma bd_count :
    (Finset.univ.filter (fun q => bdS k c T q)).card ≤ ((Vs T).filter (· ∉ interior P)).card := by
  have hE : ∀ q, bdS k c T q → ∀ x, (x = sA T q ∨ x = sB T q) →
      x ∈ P ∧ E c (jf k c T q) x = 0 := by
    intro q hq x hx
    obtain ⟨-, e1, e2⟩ := jf_spec hq
    rcases hx with rfl | rfl
    · exact ⟨vert_P hcov q.1 _, e1⟩
    · exact ⟨vert_P hcov q.1 _, e2⟩
  have lin : ∀ q, bdS k c T q → ∀ x, (x = sA T q ∨ x = sB T q) →
      x = c (jf k c T q) + (par (c (jf k c T q)) (c (jf k c T q + 1) - c (jf k c T q)) x : ℂ) *
        (c (jf k c T q + 1) - c (jf k c T q)) ∧
      0 ≤ par (c (jf k c T q)) (c (jf k c T q + 1) - c (jf k c T q)) x ∧
      par (c (jf k c T q)) (c (jf k c T q + 1) - c (jf k c T q)) x ≤ 1 := by
    intro q hq x hx
    obtain ⟨hxP, hxE⟩ := hE q hq x hx
    exact ⟨on_line _ _ x (d_ne hk hper hstrict _) hxE, edge_par hk hper hstrict hP hxP hxE⟩
  apply Finset.card_le_card_of_injOn (fun q => nearP (c (jf k c T q))
    (c (jf k c T q + 1) - c (jf k c T q)) (sA T q) (sB T q))
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq
    obtain ⟨Z, -, -, -, hN, -, -⟩ := near_spec (s_ne hD q) (lin q hq _ (Or.inl rfl)).1
      (lin q hq _ (Or.inr rfl)).1
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    refine ⟨?_, not_interior_of_E_zero hk hper hstrict hP (hE q hq _ hN).2⟩
    rcases hN with h | h <;> rw [h] <;> exact mem_Vs _ _
  · intro q1 hq1 q2 hq2 hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq1 hq2
    simp only at hw
    have hj1 := (jf_spec hq1).1
    have hj2 := (jf_spec hq2).1
    obtain ⟨Z1, hZo1, hlt1, hZ1, hN1, eN1, eZ1⟩ := near_spec (s_ne hD q1)
      (lin q1 hq1 _ (Or.inl rfl)).1 (lin q1 hq1 _ (Or.inr rfl)).1
    obtain ⟨Z2, hZo2, hlt2, hZ2, hN2, eN2, eZ2⟩ := near_spec (s_ne hD q2)
      (lin q2 hq2 _ (Or.inl rfl)).1 (lin q2 hq2 _ (Or.inr rfl)).1
    have pZ1 := (lin q1 hq1 Z1 hZ1).2.2
    have pZ2 := (lin q2 hq2 Z2 hZ2).2.2
    have pN1 := (lin q1 hq1 _ hN1).2.1
    have pN2 := (lin q2 hq2 _ hN2).2.1
    have EN1 := (hE q2 hq2 _ hN2).2
    have EN2 := (hE q1 hq1 _ hN1).2
    rw [← hw] at EN1
    rw [hw] at EN2
    rw [eN1] at EN1
    rw [eN2] at EN2
    have c12 := corner_edge hk hper hstrict hj2 (by linarith) pN1 EN1
    have c21 := corner_edge hk hper hstrict hj1 (by linarith) pN2 EN2
    have hjj := edge_eq hk hper hstrict hj1 hj2 c12 c21
    set j := jf k c T q1
    rw [← hjj] at hw eN2 eZ2 hlt2 hZo2
    have hd := d_ne hk hper hstrict j
    obtain ⟨τ, t1, t2, -, hy1, hy2⟩ := overlap (Vs T) hd eN1 eZ1 eN2 eZ2 hlt1 hlt2 hw
    rw [hZo1] at hy1
    rw [hZo2] at hy2
    have hyP : c j + (τ : ℂ) * (c (j + 1) - c j) ∈ P := by
      rw [hcov]; exact mem_iUnion.2 ⟨q1.1, openSeg_sub_hull _ hy1⟩
    have hyE : E c j (c j + (τ : ℂ) * (c (j + 1) - c j)) = 0 := by
      unfold E; exact cr_pt _ _ _
    have hσ := σP_bd hk hper hstrict hP hD hdisj hcov hyP
      (not_interior_of_E_zero hk hper hstrict hP hyE)
    by_contra hq12
    have hi12 : q1.1 ≠ q2.1 := fun h => hq12 (sO_unique hD h hy1 hy2)
    have hcard := pi_card_le_σ hD ({q1.1, q2.1} : Finset (Fin t)) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact side_sO hD q1 hy1
      · exact side_sO hD q2 hy2)
    rw [Finset.card_pair hi12] at hcard
    push_cast at hcard
    linarith [pi_pos]

end sidecount3

section kpt
open Classical

variable {k : ℕ} {c : ℕ → ℂ} (hk : 3 ≤ k) (hper : ∀ m, c (m + k) = c m)
  (hstrict : ∀ j i, 2 ≤ i → i < k → 0 < E c j (c (j + i)))
  {P : Set ℂ} (hP : ∀ x, x ∈ P ↔ ∀ j < k, 0 ≤ E c j x)
  {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0)
  (hdisj : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))))
  (hcov : P = ⋃ i, hull (T i))
  (hNS : ∀ i i', i ≠ i' → ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' →
    dist (T i a) (T i b) ≠ dist (T i' a') (T i' b'))
  (hang : ∀ m, InnerProductGeometry.angle (c (m + 1) - c m) (c (m + k - 1) - c m)
    = π - 2 * π / k)
include hk hper hstrict hP hD hdisj hcov hNS hang

theorem kpt_main : k = 3 ∧ (Vs T).filter (· ∉ interior P) = (Finset.range k).image c := by
  set vi := ((Vs T).filter (· ∈ interior P)).card
  set vb := ((Vs T).filter (· ∉ interior P)).card
  set N := ∑ i, nS T i
  set I := ∑ i, nI T i
  have h1 := angle_identity hD
  have h2 := sum_σ_lower hk hper hstrict hP hD hdisj hcov hang
  have h3 : N + 2 * I ≤ vi := by
    apply NI_bound hD (interior P)
    · intro p _ hp; rw [σP_int hk hper hstrict hP hD hdisj hcov hp]
    · intro p hp hpi
      have hpP : p ∈ P := by
        rw [hcov]; obtain ⟨i, m, rfl⟩ := mem_Vs_iff.1 hp
        exact mem_iUnion.2 ⟨i, T_mem_hull m⟩
      exact σP_bd hk hper hstrict hP hD hdisj hcov hpP hpi
  have h4 : 3 * t ≤ 3 * N + vb := by
    have hall : (Finset.univ : Finset (Fin t × Fin 3)).card = 3 * t := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun q : Fin t × Fin 3 => bdS k c T q)
    have hi := int_count hk hper hstrict hP hD hdisj hcov hNS
    have hb := bd_count hk hper hstrict hP hD hdisj hcov
    rw [sum_nO hD] at hi
    omega
  have h5 : 2 * vi + vb ≤ t + N + 2 * I + 2 := by
    have hpi := pi_pos
    have key : ((2 * vi + vb : ℕ) : ℝ) ≤ ((t + N + 2 * I + 2 : ℕ) : ℝ) := by
      push_cast
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast key
  have hvb : vb ≤ 3 := by omega
  set C := (Finset.range k).image c
  have hCk : C.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact corner_inj hk hper hstrict hP (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  have hCsub : C ⊆ (Vs T).filter (· ∉ interior P) := by
    intro p hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_filter]
    exact ⟨corner_in_V hk hper hstrict hP hD hcov m,
      not_interior_of_E_zero hk hper hstrict hP (E_self c m)⟩
  have hkv : k ≤ vb := hCk ▸ Finset.card_le_card hCsub
  refine ⟨by omega, ?_⟩
  exact (Finset.eq_of_subset_of_card_le hCsub (by omega)).symm

end kpt

section heron

def L (X : Fin 3 → ℂ) (m : Fin 3) : ℝ := dist (X (m + 1)) (X (m + 2))

def third (i j : Fin 3) : Fin 3 := -(i + j)

lemma third_ne : ∀ i j : Fin 3, i ≠ j → third i j ≠ i ∧ third i j ≠ j := by decide

lemma third_add : ∀ i j : Fin 3, i ≠ j →
    (third i j + 1 = i ∧ third i j + 2 = j) ∨ (third i j + 1 = j ∧ third i j + 2 = i) := by decide

lemma fin3_unique : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  decide

lemma fin3_all : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide

lemma dist_eq_L (X : Fin 3 → ℂ) (i j : Fin 3) (h : i ≠ j) :
    dist (X i) (X j) = L X (third i j) := by
  unfold L
  rcases third_add i j h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

lemma congr_of_L {X Y : Fin 3 → ℂ} (σ : Equiv.Perm (Fin 3)) (h : ∀ m, L X m = L Y (σ m)) :
    Congruent X (Y ∘ σ) := by
  rw [congruent_iff_dist_eq]
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · have hσ : σ i ≠ σ j := σ.injective.ne hij
    simp only [Function.comp]
    rw [dist_eq_L X i j hij, dist_eq_L Y (σ i) (σ j) hσ, h]
    congr 1
    obtain ⟨a1, a2⟩ := third_ne i j hij
    obtain ⟨b1, b2⟩ := third_ne (σ i) (σ j) hσ
    exact fin3_unique (σ i) (σ j) _ _ hσ (σ.injective.ne a1) (σ.injective.ne a2) b1 b2

def G (p q r : ℝ) : ℝ := 2 * (p * q + q * r + r * p) - (p ^ 2 + q ^ 2 + r ^ 2)

lemma dist_sq (a b : ℂ) : dist a b ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]; simp; ring

lemma D_sq (X : Fin 3 → ℂ) : 4 * D X ^ 2 = G (L X 0 ^ 2) (L X 1 ^ 2) (L X 2 ^ 2) := by
  simp only [L, dist_sq, D, cr, G, f01, f02, f11, f12, f21, f22, Complex.sub_re, Complex.sub_im]
  ring

lemma core (a b c b' c' : ℝ) (hs : b + c = b' + c')
    (hG : G (a ^ 2) (b ^ 2) (c ^ 2) = G (a ^ 2) (b' ^ 2) (c' ^ 2))
    (hpos : 0 < G (a ^ 2) (b ^ 2) (c ^ 2)) :
    (b = b' ∧ c = c') ∨ (b = c' ∧ c = b') := by
  have f1 : G (a ^ 2) (b ^ 2) (c ^ 2) = (a ^ 2 - (b - c) ^ 2) * ((b + c) ^ 2 - a ^ 2) := by
    unfold G; ring
  have f2 : G (a ^ 2) (b' ^ 2) (c' ^ 2) = (a ^ 2 - (b' - c') ^ 2) * ((b' + c') ^ 2 - a ^ 2) := by
    unfold G; ring
  rw [f1] at hpos hG
  rw [f2, ← hs] at hG
  have hne : (b + c) ^ 2 - a ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have h3 : (b - c) ^ 2 = (b' - c') ^ 2 := by
    have := mul_right_cancel₀ hne hG; linarith
  have h4 : (b - c - (b' - c')) * (b - c + (b' - c')) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h4 with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma rotG (l : Fin 3 → ℝ) (e : Fin 3) :
    G (l (0 + e) ^ 2) (l (1 + e) ^ 2) (l (2 + e) ^ 2) = G (l 0 ^ 2) (l 1 ^ 2) (l 2 ^ 2) := by
  rcases fin3_all e with rfl | rfl | rfl <;> simp only [zero_add, f01, f02, f11, f12, f21, f22,
    add_zero] <;> unfold G <;> ring

lemma rotS (l : Fin 3 → ℝ) (e : Fin 3) :
    l (0 + e) + l (1 + e) + l (2 + e) = l 0 + l 1 + l 2 := by
  rcases fin3_all e with rfl | rfl | rfl <;> simp only [zero_add, f01, f02, f11, f12, f21, f22,
    add_zero] <;> ring

lemma tri_congr {X Y : Fin 3 → ℂ} (hX : D X ≠ 0) (hD2 : D X ^ 2 = D Y ^ 2)
    (hper : L X 0 + L X 1 + L X 2 = L Y 0 + L Y 1 + L Y 2) {e e' : Fin 3}
    (he : L X e = L Y e') : ∃ σ : Equiv.Perm (Fin 3), Congruent X (Y ∘ σ) := by
  have h0 : L X (0 + e) = L Y (0 + e') := by rw [zero_add, zero_add, he]
  have hpos : 0 < G (L X (0 + e) ^ 2) (L X (1 + e) ^ 2) (L X (2 + e) ^ 2) := by
    rw [rotG, ← D_sq]; positivity
  have hG : G (L X (0 + e) ^ 2) (L X (1 + e) ^ 2) (L X (2 + e) ^ 2) =
      G (L X (0 + e) ^ 2) (L Y (1 + e') ^ 2) (L Y (2 + e') ^ 2) := by
    rw [rotG (L X) e, ← D_sq, hD2, D_sq, h0, rotG (L Y) e']
  have hs : L X (1 + e) + L X (2 + e) = L Y (1 + e') + L Y (2 + e') := by
    linarith [rotS (L X) e, rotS (L Y) e']
  rcases core _ _ _ _ _ hs hG hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨Equiv.addRight (e' - e), congr_of_L _ fun m => ?_⟩
    have key : ∀ j : Fin 3, L X (j + e) = L Y (j + e') := by
      intro j; rcases fin3_all j with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    have := key (m - e)
    rw [sub_add_cancel] at this
    rw [this, Equiv.coe_addRight]; congr 1; abel
  · refine ⟨Equiv.subLeft (e + e'), congr_of_L _ fun m => ?_⟩
    have key : ∀ j : Fin 3, L X (j + e) = L Y (-j + e') := by
      intro j; rcases fin3_all j with rfl | rfl | rfl
      · rw [neg_zero]; exact h0
      · rw [show -(1 : Fin 3) = 2 from rfl]; exact h1
      · rw [show -(2 : Fin 3) = 1 from rfl]; exact h2
    have := key (m - e)
    rw [sub_add_cancel] at this
    rw [this, Equiv.subLeft_apply]; congr 1; abel

/-- the linear part of the affine map sending the standard triangle to `X` -/
def Lm (X : Fin 3 → ℂ) : ℂ →ₗ[ℝ] ℂ :=
  Complex.reLm.smulRight (X 1 - X 0) + Complex.imLm.smulRight (X 2 - X 0)

lemma Lm_apply (X : Fin 3 → ℂ) (z : ℂ) : Lm X z = z.re • (X 1 - X 0) + z.im • (X 2 - X 0) := by
  simp [Lm]

lemma det_Lm (X : Fin 3 → ℂ) : LinearMap.det (Lm X) = D X := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Lm_apply]
  simp [D, cr]
  ring

def T0 : Fin 3 → ℂ := ![0, 1, Complex.I]

lemma hull_eq_image (X : Fin 3 → ℂ) :
    hull X = (fun z => X 0 + z) '' (Lm X '' hull T0) := by
  unfold hull
  rw [LinearMap.image_convexHull]
  have hA := (AffineMap.const ℝ ℂ (X 0) +
    (LinearMap.id : ℂ →ₗ[ℝ] ℂ).toAffineMap).image_convexHull (Lm X '' Set.range T0)
  have e : ⇑(AffineMap.const ℝ ℂ (X 0) + (LinearMap.id : ℂ →ₗ[ℝ] ℂ).toAffineMap) =
      fun z => X 0 + z := by funext z; simp
  rw [e] at hA
  rw [hA, ← Set.range_comp, ← Set.range_comp]
  congr 2
  funext m
  rcases fin3_all m with rfl | rfl | rfl <;> simp [T0, Lm_apply]

lemma vol_hull (X : Fin 3 → ℂ) :
    volume (hull X) = ENNReal.ofReal |D X| * volume (hull T0) := by
  rw [hull_eq_image, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, det_Lm]

lemma D_T0 : D T0 = 1 := by simp [D, T0, cr]

lemma vol_T0_pos : volume (hull T0) ≠ 0 := by
  have hD : D T0 ≠ 0 := by rw [D_T0]; norm_num
  apply (Measure.measure_pos_of_nonempty_interior _ _).ne'
  refine ⟨(1 + Complex.I) / 4, (mem_interior_iff hD _).2 fun j => ?_⟩
  rcases fin3_all j with rfl | rfl | rfl <;>
    simp [bc, D, T0, cr] <;> norm_num

lemma vol_T0_fin : volume (hull T0) ≠ ⊤ :=
  (Set.Finite.isCompact_convexHull ℝ (Set.finite_range T0)).measure_lt_top.ne

lemma D_sq_of_vol {X Y : Fin 3 → ℂ} (h : volume (hull X) = volume (hull Y)) :
    D X ^ 2 = D Y ^ 2 := by
  rw [vol_hull X, vol_hull Y, ENNReal.mul_left_inj vol_T0_pos vol_T0_fin,
    ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)] at h
  rw [← sq_abs, h, sq_abs]

lemma perim_L (X : Fin 3 → ℂ) :
    dist (X 0) (X 1) + dist (X 1) (X 2) + dist (X 2) (X 0) = L X 0 + L X 1 + L X 2 := by
  simp only [L, f01, f02, f11, f12, f21, f22]; ring

end heron

section endgame
open Classical

lemma interior_ne {X : Fin 3 → ℂ} (hD : D X ≠ 0) : (interior (hull X)).Nonempty := by
  refine ⟨(X 0 + X 1 + X 2) / 3, (mem_interior_iff hD _).2 fun j => ?_⟩
  have key : bc X j ((X 0 + X 1 + X 2) / 3) = 1 / 3 := by
    unfold bc
    have h : cr (X (j + 1) - (X 0 + X 1 + X 2) / 3) (X (j + 2) - (X 0 + X 1 + X 2) / 3) =
        D X / 3 := by
      rcases fin3_all j with rfl | rfl | rfl <;>
        simp only [f01, f02, f11, f12, f21, f22, zero_add] <;>
        simp only [cr, D, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring
    rw [h]; field_simp
  rw [key]; norm_num

variable {k : ℕ} {c : ℕ → ℂ} (hk : 3 ≤ k) (hper : ∀ m, c (m + k) = c m)
  (hstrict : ∀ j i, 2 ≤ i → i < k → 0 < E c j (c (j + i)))
  {P : Set ℂ} (hP : ∀ x, x ∈ P ↔ ∀ j < k, 0 ≤ E c j x)
  {t : ℕ} {T : Fin t → Fin 3 → ℂ} (hD : ∀ i, D (T i) ≠ 0)
  (hdisj : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))))
  (hcov : P = ⋃ i, hull (T i))
  (hVb : (Vs T).filter (· ∉ interior P) = (Finset.range k).image c)
include hk hper hstrict hP hD hcov hVb

omit hP hD hcov hVb in
lemma corner_on_edge {j : ℕ} (hj : j < k) (m : ℕ) (h : E c j (c m) = 0) :
    c m = c j ∨ c m = c (j + 1) := by
  rcases E_corner_zero hk hper hstrict j m hj h with h1 | h1 | ⟨h1, h2⟩
  · left; rw [← c_mod hper, h1]
  · right; rw [← c_mod hper, h1]
  · right; rw [← c_mod hper, h2, show j + 1 = 0 + k by omega, hper]

lemma vb_corner {j : ℕ} (hj : j < k) {x : ℂ} (hx : x ∈ Vs T) (h : E c j x = 0) :
    x = c j ∨ x = c (j + 1) := by
  have hxi := not_interior_of_E_zero hk hper hstrict hP h
  have : x ∈ (Vs T).filter (· ∉ interior P) := Finset.mem_filter.2 ⟨hx, hxi⟩
  rw [hVb] at this
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 this
  exact corner_on_edge hk hper hstrict hj m h

lemma edge_tile {j : ℕ} (hj : j < k) : ∃ (i : Fin t) (s : Fin 3),
    (T i (s + 1) = c j ∧ T i (s + 2) = c (j + 1)) ∨
      (T i (s + 1) = c (j + 1) ∧ T i (s + 2) = c j) := by
  set d := c (j + 1) - c j with hd_def
  have hd : d ≠ 0 := d_ne hk hper hstrict j
  set M := c j + ((1 / 2 : ℝ) : ℂ) * d
  have hME : E c j M = 0 := by unfold E; exact cr_pt _ _ _
  have hMP : M ∈ P := by
    rw [hP]; intro j' hj'
    rw [E_on_seg]
    have := E_corner_nonneg hk hper hstrict j' j hj'
    have := E_corner_nonneg hk hper hstrict j' (j + 1) hj'
    positivity
  have hMi := not_interior_of_E_zero hk hper hstrict hP hME
  have pM : par (c j) d M = 1 / 2 := par_pt _ _ hd _
  have p0 : par (c j) d (c j) = 0 := by
    have := par_pt (c j) d hd 0; simpa using this
  have p1 : par (c j) d (c (j + 1)) = 1 := by
    have := par_pt (c j) d hd 1; simpa [d] using this
  have hMV : M ∉ Vs T := by
    intro hMV
    rcases vb_corner hk hper hstrict hP hD hcov hVb hj hMV hME with h | h
    · rw [h, p0] at pM; norm_num at pM
    · rw [h, p1] at pM; norm_num at pM
  have hMU := hMP
  rw [hcov, mem_iUnion] at hMU
  obtain ⟨i, hi⟩ := hMU
  rcases trich (hD i) hi with hall | ⟨s, g0, g1, g2⟩ | ⟨m, -, -, hm⟩
  · exfalso; apply hMi
    have hsub : hull (T i) ⊆ P := by rw [hcov]; exact subset_iUnion (fun i => hull (T i)) i
    exact interior_mono hsub ((mem_interior_iff (hD i) M).2 hall)
  · have hMO := (mem_openSeg_iff (hD i) s M).2 ⟨g0, g1, g2⟩
    refine ⟨i, s, ?_⟩
    obtain ⟨l, m, hl, hm, hlm, he⟩ := hMO
    have hA := E_nonneg_P hk hper hstrict hP (vert_P hcov i (s + 1)) j
    have hB := E_nonneg_P hk hper hstrict hP (vert_P hcov i (s + 2)) j
    have hE := hME
    rw [← he, E_affine _ _ _ _ _ _ hlm] at hE
    have eA : E c j (T i (s + 1)) = 0 := by nlinarith [mul_nonneg hl.le hA, mul_nonneg hm.le hB]
    have eB : E c j (T i (s + 2)) = 0 := by nlinarith [mul_nonneg hl.le hA, mul_nonneg hm.le hB]
    have hne := T_ne (hD i) s
    rcases vb_corner hk hper hstrict hP hD hcov hVb hj (mem_Vs i _) eA with h1 | h1 <;>
      rcases vb_corner hk hper hstrict hP hD hcov hVb hj (mem_Vs i _) eB with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · left; exact ⟨h1, h2⟩
    · right; exact ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne
  · exact absurd (hm ▸ mem_Vs i m) hMV

omit hVb in
lemma P_sub_hull (hk3 : k = 3) (X : Fin 3 → ℂ) (h0 : c 0 ∈ Set.range X)
    (h1 : c 1 ∈ Set.range X) (h2 : c 2 ∈ Set.range X) : P ⊆ hull X := by
  set Ts : Fin 3 → ℂ := ![c 0, c 1, c 2]
  have e3 : c 3 = c 0 := by have := hper 0; rw [hk3] at this; simpa using this
  have hDs : 0 < D Ts := by
    have := hstrict 0 2 le_rfl (by omega)
    simp only [E, zero_add] at this
    simpa [D, Ts] using this
  intro x hx
  have hE := (hP x).1 hx
  have E0 := hE 0 (by omega)
  have E1 := hE 1 (by omega)
  have E2 := hE 2 (by omega)
  simp only [E, cr, Complex.sub_re, Complex.sub_im, zero_add] at E0 E1 E2
  rw [show (2 : ℕ) + 1 = 3 from rfl, e3] at E2
  have hsub : hull Ts ⊆ hull X := by
    apply convexHull_mono
    rintro _ ⟨m, rfl⟩
    rcases fin3_all m with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  apply hsub
  rw [mem_hull_iff hDs.ne']
  intro j
  unfold bc
  apply div_nonneg _ hDs.le
  rcases fin3_all j with rfl | rfl | rfl <;>
    simp only [Ts, f01, f02, f11, f12, f21, f22, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cr,
      Complex.sub_re, Complex.sub_im] <;> nlinarith [E0, E1, E2]

include hdisj in
lemma endgame (hk3 : k = 3) (hside : dist (c 0) (c 1) = dist (c 1) (c 2))
    (hNS : ∀ i i', i ≠ i' → ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' →
      dist (T i a) (T i b) ≠ dist (T i' a') (T i' b')) : t = 1 := by
  obtain ⟨i0, s0, h0⟩ := edge_tile hk hper hstrict hP hD hcov hVb (j := 0) (by omega)
  obtain ⟨i1, s1, h1⟩ := edge_tile hk hper hstrict hP hD hcov hVb (j := 1) (by omega)
  have d0 : dist (T i0 (s0 + 1)) (T i0 (s0 + 2)) = dist (c 0) (c 1) := by
    rcases h0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; rw [dist_comm]
  have d1 : dist (T i1 (s1 + 1)) (T i1 (s1 + 2)) = dist (c 1) (c 2) := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; rw [dist_comm]
  have hii : i0 = i1 := by
    by_contra hne
    exact hNS i0 i1 hne _ _ _ _ (s12_ne s0) (s12_ne s1) (by rw [d0, d1, hside])
  subst hii
  have m0 : c 0 ∈ Set.range (T i0) := by
    rcases h0 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨_, a⟩
    · exact ⟨_, b⟩
  have m1 : c 1 ∈ Set.range (T i0) := by
    rcases h0 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨_, b⟩
    · exact ⟨_, a⟩
  have m2 : c 2 ∈ Set.range (T i0) := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨_, b⟩
    · exact ⟨_, a⟩
  have hPsub := P_sub_hull hk hper hstrict hP hD hcov hk3 (T i0) m0 m1 m2
  have hall : ∀ i, i = i0 := by
    intro i
    by_contra hne
    obtain ⟨p, hp⟩ := interior_ne (hD i)
    have hsub : hull (T i) ⊆ P := by rw [hcov]; exact subset_iUnion (fun i => hull (T i)) i
    have hp' : p ∈ interior (hull (T i0)) := interior_mono hPsub (interior_mono hsub hp)
    exact Set.disjoint_left.1 (hdisj hne) hp hp'
  have hcard : Fintype.card (Fin t) ≤ 1 :=
    Fintype.card_le_one_iff.2 fun a b => (hall a).trans (hall b).symm
  rw [Fintype.card_fin] at hcard
  have := i0.pos
  omega

end endgame

section hrep

variable {k : ℕ} {c : ℕ → ℂ} (hk : 3 ≤ k) (hper : ∀ m, c (m + k) = c m)
  (hstrict : ∀ j i, 2 ≤ i → i < k → 0 < E c j (c (j + i)))
include hk hper hstrict

lemma hrep (x : ℂ) :
    x ∈ convexHull ℝ (Set.range fun j : Fin k => c j) ↔ ∀ j < k, 0 ≤ E c j x := by
  constructor
  · intro hx
    have hconv : Convex ℝ {x : ℂ | ∀ j < k, 0 ≤ E c j x} := by
      intro x hx y hy a b ha hb hab j hj
      rw [E_affine _ _ _ _ _ _ hab]
      have := hx j hj; have := hy j hj
      positivity
    have hsub : Set.range (fun j : Fin k => c j) ⊆ {x : ℂ | ∀ j < k, 0 ≤ E c j x} := by
      rintro _ ⟨m, rfl⟩ j hj
      exact E_corner_nonneg hk hper hstrict j m hj
    exact convexHull_min hsub hconv hx
  · intro hx
    set g : ℕ → ℝ := fun m => cr (c m - c 0) (x - c 0) with hg
    have g1 : 0 ≤ g 1 := by have := hx 0 (by omega); simpa [E, g] using this
    have gk : g (k - 1) ≤ 0 := by
      have h := hx (k - 1) (by omega)
      have e : c (k - 1 + 1) = c 0 := by rw [show k - 1 + 1 = 0 + k by omega, hper]
      unfold E at h; rw [e] at h
      have : cr (c 0 - c (k - 1)) (x - c (k - 1)) = - cr (c (k - 1) - c 0) (x - c 0) := by
        simp only [cr, Complex.sub_re, Complex.sub_im]; ring
      simp only [g]
      linarith
    have hex : ∃ m, 1 ≤ m ∧ g (m + 1) ≤ 0 :=
      ⟨k - 2, by omega, by rw [show k - 2 + 1 = k - 1 by omega]; exact gk⟩
    obtain ⟨hm1, hgm1⟩ := Nat.find_spec hex
    have hmk : Nat.find hex ≤ k - 2 :=
      Nat.find_min' hex ⟨by omega, by rw [show k - 2 + 1 = k - 1 by omega]; exact gk⟩
    set m := Nat.find hex with hm_def
    have hgm : 0 ≤ g m := by
      rcases (show m = 1 ∨ 2 ≤ m by omega) with h | h
      · rw [h]; exact g1
      · have h' := Nat.find_min hex (show m - 1 < m by omega)
        push Not at h'
        have h'' := h' (by omega)
        rw [show m - 1 + 1 = m by omega] at h''
        exact h''.le
    set Ts : Fin 3 → ℂ := ![c 0, c m, c (m + 1)]
    have hDs : 0 < D Ts := by
      have h := hstrict m (k - m) (by omega) (by omega)
      rw [show m + (k - m) = 0 + k by omega, hper] at h
      have e : D Ts = E c m (c 0) := by
        simp only [D, Ts, E, cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Complex.sub_re, Complex.sub_im]; ring
      rw [e]; exact h
    have hsub : hull Ts ⊆ convexHull ℝ (Set.range fun j : Fin k => c j) := by
      apply convexHull_mono
      rintro _ ⟨j, rfl⟩
      rcases fin3_all j with rfl | rfl | rfl
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨m, by omega⟩, rfl⟩
      · exact ⟨⟨m + 1, by omega⟩, rfl⟩
    apply hsub
    rw [mem_hull_iff hDs.ne']
    intro j
    unfold bc
    apply div_nonneg _ hDs.le
    have Em := hx m (by omega)
    simp only [g] at hgm hgm1
    unfold E at Em
    rcases fin3_all j with rfl | rfl | rfl <;>
      simp only [Ts, f01, f02, f11, f12, f21, f22, zero_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      simp only [cr, Complex.sub_re, Complex.sub_im] at Em hgm hgm1 ⊢ <;>
      nlinarith [Em, hgm, hgm1]

end hrep

section regular

def ω (k m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ))

lemma ω_add (k m n : ℕ) : ω k (m + n) = ω k m * ω k n := by
  unfold ω; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ω_k {k : ℕ} (hk : k ≠ 0) : ω k k = 1 := by
  unfold ω
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (k : ℂ) = 2 * Real.pi * Complex.I by
    field_simp]
  exact Complex.exp_two_pi_mul_I

lemma ω_trig (k m : ℕ) : ω k m = ((Real.cos (2 * π * m / k) : ℝ) : ℂ) +
    ((Real.sin (2 * π * m / k) : ℝ) : ℂ) * Complex.I := by
  unfold ω
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (k : ℂ) =
    ((2 * π * m / k : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma cr_mul (u a b : ℂ) : cr (u * a) (u * b) = Complex.normSq u * cr a b := by
  simp only [cr, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring

lemma cr_trig (A B C : ℝ) :
    cr ((((Real.cos B : ℝ) : ℂ) + ((Real.sin B : ℝ) : ℂ) * Complex.I) -
        (((Real.cos A : ℝ) : ℂ) + ((Real.sin A : ℝ) : ℂ) * Complex.I))
      ((((Real.cos C : ℝ) : ℂ) + ((Real.sin C : ℝ) : ℂ) * Complex.I) -
        (((Real.cos A : ℝ) : ℂ) + ((Real.sin A : ℝ) : ℂ) * Complex.I)) =
      Real.sin (C - B) + Real.sin (B - A) - Real.sin (C - A) := by
  simp only [cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Real.sin_sub]
  ring

lemma trig3 (a b : ℝ) :
    Real.sin (2 * a) + Real.sin (2 * b) - Real.sin (2 * a + 2 * b) =
      4 * Real.sin a * Real.sin b * Real.sin (a + b) := by
  rw [Real.sin_two_mul, Real.sin_two_mul, show 2 * a + 2 * b = 2 * (a + b) by ring,
    Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination (-2 * Real.sin a * Real.cos a) * Real.sin_sq_add_cos_sq b +
    (-2 * Real.sin b * Real.cos b) * Real.sin_sq_add_cos_sq a

lemma sin_frac_pos {p q : ℝ} (hp : 0 < p) (hpq : p < q) : 0 < Real.sin (p * π / q) := by
  have hq : 0 < q := by linarith
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hq]; nlinarith [pi_pos]

variable {k : ℕ} (hk : 3 ≤ k) (z0 u : ℂ) (hu : u ≠ 0)
include hk

lemma reg_per (m : ℕ) : z0 + u * ω k (m + k) = z0 + u * ω k m := by
  rw [ω_add, ω_k (by omega), mul_one]

include hu in
lemma reg_strict (j i : ℕ) (hi : 2 ≤ i) (hik : i < k) :
    0 < E (fun m => z0 + u * ω k m) j (z0 + u * ω k (j + i)) := by
  unfold E
  rw [show z0 + u * ω k (j + 1) - (z0 + u * ω k j) = u * (ω k (j + 1) - ω k j) by ring,
    show z0 + u * ω k (j + i) - (z0 + u * ω k j) = u * (ω k (j + i) - ω k j) by ring,
    cr_mul, ω_trig, ω_trig, ω_trig, cr_trig]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  set a := ((i : ℝ) - 1) * π / k
  set b := 1 * π / k
  have e1 : 2 * π * ((j + i : ℕ) : ℝ) / k - 2 * π * ((j + 1 : ℕ) : ℝ) / k = 2 * a := by
    simp only [a]; push_cast; field_simp; ring
  have e2 : 2 * π * ((j + 1 : ℕ) : ℝ) / k - 2 * π * (j : ℝ) / k = 2 * b := by
    simp only [b]; push_cast; field_simp; ring
  have e3 : 2 * π * ((j + i : ℕ) : ℝ) / k - 2 * π * (j : ℝ) / k = 2 * a + 2 * b := by
    simp only [a, b]; push_cast; field_simp; ring
  rw [e1, e2, e3, trig3]
  have hab : a + b = (i : ℝ) * π / k := by simp only [a, b]; field_simp; ring
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hik' : (i : ℝ) < k := by exact_mod_cast hik
  have s1 : 0 < Real.sin a := sin_frac_pos (by linarith) (by linarith)
  have s2 : 0 < Real.sin b := sin_frac_pos (by norm_num) (by linarith)
  have s3 : 0 < Real.sin (a + b) := by rw [hab]; exact sin_frac_pos (by linarith) hik'
  have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
  positivity

omit hk in
lemma sin_ω1 (h : ω k 1 - 1 = 0) : Real.sin (2 * π / k) = 0 := by
  have h' := congrArg Complex.im h
  rw [ω_trig] at h'
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.one_im, Nat.cast_one, mul_one,
    mul_zero, zero_add, sub_zero, add_zero] at h'
  exact h'

lemma ω1_ne : ω k 1 - 1 ≠ 0 := by
  intro h
  have h' := sin_ω1 h
  have hk' : (2 : ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  have := sin_frac_pos (p := 2) (q := k) (by norm_num) hk'
  linarith

include hu in
lemma reg_angle (m : ℕ) :
    InnerProductGeometry.angle (z0 + u * ω k (m + 1) - (z0 + u * ω k m))
      (z0 + u * ω k (m + k - 1) - (z0 + u * ω k m)) = π - 2 * π / k := by
  have e1 : z0 + u * ω k (m + 1) - (z0 + u * ω k m) = (u * ω k m) * (ω k 1 - 1) := by
    rw [ω_add]; ring
  have e2 : z0 + u * ω k (m + k - 1) - (z0 + u * ω k m) = (u * ω k m) * (ω k (k - 1) - 1) := by
    rw [show m + k - 1 = m + (k - 1) by omega, ω_add]; ring
  have hne : u * ω k m ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  rw [e1, e2, Complex.angle_mul_left hne]
  have hprod : ω k 1 * ω k (k - 1) = 1 := by
    rw [← ω_add, show 1 + (k - 1) = k by omega, ω_k (by omega)]
  have h1 := ω1_ne hk
  have h2 : ω k (k - 1) - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.1 h, mul_one] at hprod
    exact h1 (sub_eq_zero.2 hprod)
  rw [Complex.angle_eq_abs_arg h1 h2]
  have hq : (ω k 1 - 1) / (ω k (k - 1) - 1) = -ω k 1 := by
    rw [div_eq_iff h2]; linear_combination hprod
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hθ : -ω k 1 = Complex.cos ((2 * π / k - π : ℝ) : ℂ) +
      Complex.sin ((2 * π / k - π : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi, Real.sin_sub_pi, ω_trig]
    push_cast; ring
  have hle : 2 * π / k ≤ π := by
    rw [div_le_iff₀ hk0]
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [pi_pos]
  have hpos : 0 < 2 * π / k := by have := pi_pos; positivity
  have hθ1 : -π < 2 * π / k - π := by linarith
  have hθ2 : 2 * π / k - π ≤ π := by linarith [pi_pos]
  rw [hq, hθ, Complex.arg_cos_add_sin_mul_I ⟨hθ1, hθ2⟩]
  rw [abs_of_nonpos (by linarith)]
  ring

lemma reg_side : dist (z0 + u * ω k 0) (z0 + u * ω k 1) =
    dist (z0 + u * ω k 1) (z0 + u * ω k 2) := by
  have h0 : ω k 0 = 1 := by simp [ω]
  have h2 : ω k 2 = ω k 1 * ω k 1 := by rw [← ω_add]
  have hn : ‖ω k 1‖ = 1 := by
    rw [ω_trig, Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I]
  rw [Complex.dist_eq, Complex.dist_eq, h0, h2,
    show z0 + u * 1 - (z0 + u * ω k 1) = u * (1 - ω k 1) by ring,
    show z0 + u * ω k 1 - (z0 + u * (ω k 1 * ω k 1)) = u * ω k 1 * (1 - ω k 1) by ring,
    norm_mul, norm_mul, norm_mul, hn, mul_one]

end regular

section final

theorem final : ∀ (k t : ℕ), 3 ≤ k → ∀ (c u : ℂ), u ≠ 0 → ∀ (T : Fin t → Fin 3 → ℂ),
    (∀ i, AffineIndependent ℝ (T i)) →
    (⋃ i, convexHull ℝ (Set.range (T i))) =
      convexHull ℝ (Set.range fun j : Fin k =>
        c + u * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))) →
    (Pairwise fun i j =>
      Disjoint (interior (convexHull ℝ (Set.range (T i))))
        (interior (convexHull ℝ (Set.range (T j))))) →
    (∀ i j, volume (convexHull ℝ (Set.range (T i))) =
      volume (convexHull ℝ (Set.range (T j)))) →
    (∀ i j, dist (T i 0) (T i 1) + dist (T i 1) (T i 2) + dist (T i 2) (T i 0) =
      dist (T j 0) (T j 1) + dist (T j 1) (T j 2) + dist (T j 2) (T j 0)) →
    (Pairwise fun i j => ¬ ∃ σ : Equiv.Perm (Fin 3), Congruent (T i) (T j ∘ σ)) →
    k = 3 ∧ t = 1 := by
  intro k t hk z0 u hu T hai hcov hdisj hvol hperim hncong
  set cc : ℕ → ℂ := fun m => z0 + u * ω k m with hcc
  have hper : ∀ m, cc (m + k) = cc m := fun m => reg_per hk z0 u m
  have hstrict : ∀ j i, 2 ≤ i → i < k → 0 < E cc j (cc (j + i)) :=
    fun j i hi hik => reg_strict hk z0 u hu j i hi hik
  set P := convexHull ℝ (Set.range fun j : Fin k => cc j) with hP_def
  have hP : ∀ x, x ∈ P ↔ ∀ j < k, 0 ≤ E cc j x := hrep hk hper hstrict
  have hD : ∀ i, D (T i) ≠ 0 := fun i => D_ne_zero_of_ai (hai i)
  have hcov' : P = ⋃ i, hull (T i) := hcov.symm
  have hdisj' : Pairwise fun i j => Disjoint (interior (hull (T i))) (interior (hull (T j))) :=
    hdisj
  have hNS : ∀ i i', i ≠ i' → ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' →
      dist (T i a) (T i b) ≠ dist (T i' a') (T i' b') := by
    intro i i' hii a b a' b' hab hab' heq
    apply hncong hii
    have hD2 := D_sq_of_vol (hvol i i')
    have hp := hperim i i'
    rw [perim_L, perim_L] at hp
    rw [dist_eq_L _ _ _ hab, dist_eq_L _ _ _ hab'] at heq
    exact tri_congr (hD i) hD2 hp heq
  have hang : ∀ m, InnerProductGeometry.angle (cc (m + 1) - cc m) (cc (m + k - 1) - cc m)
      = π - 2 * π / k := fun m => reg_angle hk z0 u hu m
  have hside : dist (cc 0) (cc 1) = dist (cc 1) (cc 2) := reg_side hk z0 u
  obtain ⟨hk3, hVb⟩ := kpt_main hk hper hstrict hP hD hdisj' hcov' hNS hang
  exact ⟨hk3, endgame hk hper hstrict hP hD hdisj' hcov' hVb hk3 hside hNS⟩

end final

end Tri461054

theorem OMA.solution : type_of% @OMA.S_mo_461054.main := Tri461054.final
