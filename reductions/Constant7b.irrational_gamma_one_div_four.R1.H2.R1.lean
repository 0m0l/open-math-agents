import OMAReductions.R_Constant7b_irrational_gamma_one_div_four_R1
import Mathlib

/-
# From the square Legendre relation to the lemniscatic period pair

For the H2 step of @treybeathard-jpg's reduction. The proof uses
gamma_one_fourth_pow_four_eq from that reduction.

H1 is proved here by legendre_square. Subtract the principal part, fill in
the value at zero by continuity and integrate around the square. The
horizontal and vertical pole contributions agree by rotation. This uses
neither a differential equation nor existence of a Weierstrass function.

H2 is the remaining transcendence input, algebraic independence of pi
and Gamma(1/4) over the rationals. See M. Waldschmidt, AWS Lecture 3,
Corollary 3.30, https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/AWSLecture3.pdf

The transfer uses rank in the algebraic matroid. The reverse implication
is also checked in period_independence_iff for nonzero p.
-/

namespace OMA.R_Constant7b_irrational_gamma_one_div_four_R1_H2_R1

open Complex Set MeasureTheory Filter Topology
open Algebra AlgebraicIndependent

theorem integer_in_half_cell {a : ℝ} (ha : 0 < a) (m : ℤ)
    (hm : 2 * (m : ℝ) * a ∈ Icc (-a) a) : m = 0 := by
  rcases lt_trichotomy m 0 with h | h | h
  · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [hm.1]
  · exact h
  · have h' : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    nlinarith [hm.2]

theorem off_lattice_in_square {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ Icc (-a) a ×ℂ Icc (-a) a) (hne : z ≠ 0) :
    z ∉ {w : ℂ | ∃ m n : ℤ, w = (2 * (m : ℂ) + 2 * (n : ℂ) * I) * (a : ℂ)} := by
  rintro ⟨m, n, rfl⟩
  have hm := integer_in_half_cell ha m (by simpa using (mem_reProdIm.mp hz).1)
  have hn := integer_in_half_cell ha n (by simpa using (mem_reProdIm.mp hz).2)
  simp [hm, hn] at hne

theorem boundary_cancel (a : ℝ) (ha : 0 < a) (F : ℂ → ℂ)
    (hc : ContinuousOn F (Icc (-a) a ×ℂ Icc (-a) a))
    (hd : ∀ z ∈ Icc (-a) a ×ℂ Icc (-a) a, z ≠ 0 → DifferentiableAt ℂ F z) :
    (∫ x : ℝ in -a..a, ((F (x - (a : ℂ) * I) - F (x + (a : ℂ) * I)) +
      I * (F (a + (x : ℂ) * I) - F (-(a : ℂ) + (x : ℂ) * I)))) = 0 := by
  have hle : -a ≤ a := by linarith
  have ht : ContinuousOn (fun x : ℝ => F (x + (a : ℂ) * I)) (uIcc (-a) a) := by
    refine hc.comp (by fun_prop) ?_
    intro x hx
    simp [uIcc_of_le hle] at hx
    simpa [mem_reProdIm] using And.intro hx (show a ∈ Icc (-a) a from ⟨hle, le_rfl⟩)
  have hb : ContinuousOn (fun x : ℝ => F (x - (a : ℂ) * I)) (uIcc (-a) a) := by
    refine hc.comp (by fun_prop) ?_
    intro x hx
    rw [uIcc_of_le hle] at hx
    simpa [mem_reProdIm] using And.intro hx (show -a ∈ Icc (-a) a from ⟨le_rfl, hle⟩)
  have hr : ContinuousOn (fun x : ℝ => F (a + (x : ℂ) * I)) (uIcc (-a) a) := by
    refine hc.comp (by fun_prop) ?_
    intro x hx
    rw [uIcc_of_le hle] at hx
    simpa [mem_reProdIm] using And.intro (show a ∈ Icc (-a) a from ⟨hle, le_rfl⟩) hx
  have hl : ContinuousOn (fun x : ℝ => F (-(a : ℂ) + (x : ℂ) * I)) (uIcc (-a) a) := by
    refine hc.comp (by fun_prop) ?_
    intro x hx
    rw [uIcc_of_le hle] at hx
    simpa [mem_reProdIm] using And.intro (show -a ∈ Icc (-a) a from ⟨le_rfl, hle⟩) hx
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    F (-(a : ℂ) - a * I) (a + a * I) {0} (countable_singleton 0)
  simp only [sub_re, neg_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, sub_zero, add_re,
    add_zero, sub_im, neg_im, mul_I_im, zero_sub, add_im, zero_add, uIcc_of_le hle,
    min_eq_left hle, max_eq_right hle, ofReal_neg, neg_mul, ← sub_eq_add_neg, smul_eq_mul] at hh
  have hzero := hh hc (by
    rintro z ⟨hz, hn⟩
    obtain ⟨hx, hy⟩ := mem_reProdIm.mp hz
    exact hd z (mem_reProdIm.mpr ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩) hn)
  rw [intervalIntegral.integral_add
    (f := fun x : ℝ => F (x - (a : ℂ) * I) - F (x + (a : ℂ) * I))
    (g := fun x : ℝ => I * (F (a + (x : ℂ) * I) - F (-(a : ℂ) + (x : ℂ) * I)))
    (hb.sub ht).intervalIntegrable
    ((continuousOn_const (c := I)).mul (hr.sub hl)).intervalIntegrable,
    intervalIntegral.integral_sub hb.intervalIntegrable ht.intervalIntegrable,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hr.intervalIntegrable hl.intervalIntegrable, mul_sub, ← add_sub_assoc]
  exact hzero

theorem inv_horizontal (a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ in -a..a, (((x : ℂ) - (a : ℂ) * I)⁻¹ - ((x : ℂ) + (a : ℂ) * I)⁻¹)) =
      (Real.pi : ℂ) * I := by
  have hpos (x : ℝ) : 0 < a ^ 2 + x ^ 2 := by positivity
  have halg (x : ℝ) :
      ((x : ℂ) - (a : ℂ) * I)⁻¹ - ((x : ℂ) + (a : ℂ) * I)⁻¹ =
        (↑(a / (a ^ 2 + x ^ 2)) : ℂ) * (2 * I) := by
    have hprod : ((x : ℂ) - a * I) * (x + a * I) = ↑(a ^ 2 + x ^ 2 : ℝ) := by
      rw [mul_comm, ← sq_sub_sq, mul_pow, I_sq]
      push_cast
      ring
    have hn : ((x : ℂ) - a * I) * (x + a * I) ≠ 0 := by
      rw [hprod]
      exact ofReal_ne_zero.mpr (hpos x).ne'
    obtain ⟨hm, hp⟩ := mul_ne_zero_iff.mp hn
    rw [← one_div, ← one_div, div_sub_div _ _ hm hp, hprod, ofReal_div]
    ring
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.arctan (y / a)) (a / (a ^ 2 + x ^ 2)) x := by
    convert ((hasDerivAt_id' x).div_const a).arctan using 1
    field_simp
  have hc : Continuous (fun x : ℝ => a / (a ^ 2 + x ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => (hpos x).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => Real.arctan (y / a)) (f' := fun x : ℝ => a / (a ^ 2 + x ^ 2))
    (fun x _ => hd x) (hc.intervalIntegrable (-a) a)
  simp only [halg]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, hint,
    neg_div, div_self ha.ne', Real.arctan_neg, Real.arctan_one]
  push_cast
  ring

theorem regularized_boundary (a : ℝ) (ha : 0 < a) (Z : ℂ → ℂ)
    (hd : ∀ z ∈ Icc (-a) a ×ℂ Icc (-a) a, z ≠ 0 → DifferentiableAt ℂ Z z)
    (hlim : Tendsto (fun z : ℂ => Z z - z⁻¹) (𝓝[≠] 0) (𝓝 0)) :
    let F := Function.update (fun z : ℂ => Z z - z⁻¹) 0 0
    (∫ x : ℝ in -a..a, ((F (x - (a : ℂ) * I) - F (x + (a : ℂ) * I)) +
      I * (F (a + (x : ℂ) * I) - F (-(a : ℂ) + (x : ℂ) * I)))) = 0 := by
  intro F
  have diff (z : ℂ) (hz : z ∈ Icc (-a) a ×ℂ Icc (-a) a) (hne : z ≠ 0) :
      DifferentiableAt ℂ F z := by
    apply ((hd z hz hne).sub (differentiableAt_id.inv hne)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hne] with y hy
    exact Function.update_of_ne hy _ _
  apply boundary_cancel a ha F _ diff
  apply continuousOn_of_forall_continuousAt
  intro z hz
  by_cases h : z = 0
  · subst z
    exact continuousAt_update_same.mpr hlim
  · exact (diff z hz h).continuousAt

theorem rotated_pole (x a : ℝ) :
    I * (((a : ℂ) + x * I)⁻¹ - (-(a : ℂ) + x * I)⁻¹) =
      ((x : ℂ) - a * I)⁻¹ - ((x : ℂ) + a * I)⁻¹ := by
  have hr : (a : ℂ) + x * I = (x - (a : ℂ) * I) * I := by
    rw [sub_mul, mul_assoc, I_mul_I]; ring
  have hl : -(a : ℂ) + x * I = (x + (a : ℂ) * I) * I := by
    rw [add_mul, mul_assoc, I_mul_I]; ring
  rw [hr, hl, mul_inv_rev, mul_inv_rev, mul_sub, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ I_ne_zero, one_mul, one_mul]

theorem side_ne_zero (a x : ℝ) (ha : 0 < a) :
    (x : ℂ) - a * I ≠ 0 ∧ (x : ℂ) + a * I ≠ 0 ∧
    (a : ℂ) + x * I ≠ 0 ∧ -(a : ℂ) + x * I ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [ha.ne'] using congrArg Complex.im h
  · simpa [ha.ne'] using congrArg Complex.im h
  · simpa [ha.ne'] using congrArg Complex.re h
  · simpa [ha.ne'] using congrArg Complex.re h

theorem boundary_value (a b x : ℝ) (ha : 0 < a) (Z : ℂ → ℂ)
    (ht : Z (x + (a : ℂ) * I) = Z (x - (a : ℂ) * I) - 2 * b * I)
    (hr : Z (a + (x : ℂ) * I) = Z (-(a : ℂ) + (x : ℂ) * I) + 2 * b) :
    let F := Function.update (fun z : ℂ => Z z - z⁻¹) 0 0
    (F (x - (a : ℂ) * I) - F (x + (a : ℂ) * I)) +
      I * (F (a + (x : ℂ) * I) - F (-(a : ℂ) + (x : ℂ) * I)) =
    4 * b * I - 2 * (((x : ℂ) - a * I)⁻¹ - ((x : ℂ) + a * I)⁻¹) := by
  obtain ⟨hn₁, hn₂, hn₃, hn₄⟩ := side_ne_zero a x ha
  simp only [Function.update_of_ne hn₁, Function.update_of_ne hn₂, Function.update_of_ne hn₃,
    Function.update_of_ne hn₄, ht, hr]
  linear_combination -(rotated_pole x a)

/-- A square version of the Legendre relation. Only the principal part
and the jumps across opposite sides are needed. -/
def H1 : Prop :=
  ∀ a b : ℝ, 0 < a → ∀ Z : ℂ → ℂ,
    (∀ z ∈ Icc (-a) a ×ℂ Icc (-a) a, z ≠ 0 → DifferentiableAt ℂ Z z) →
    Tendsto (fun z : ℂ => Z z - z⁻¹) (𝓝[≠] 0) (𝓝 0) →
    (∀ x ∈ Icc (-a) a, Z (x + (a : ℂ) * I) = Z (x - (a : ℂ) * I) - 2 * b * I) →
    (∀ x ∈ Icc (-a) a, Z (a + (x : ℂ) * I) = Z (-(a : ℂ) + (x : ℂ) * I) + 2 * b) →
    Real.pi = 4 * a * b

theorem pole_integral (a b : ℝ) (ha : 0 < a) :
    (∫ x : ℝ in -a..a, (4 * (b : ℂ) * I -
      2 * (((x : ℂ) - a * I)⁻¹ - ((x : ℂ) + a * I)⁻¹))) =
      (a - (-a) : ℝ) • (4 * (b : ℂ) * I) - 2 * ((Real.pi : ℂ) * I) := by
  have hc : Continuous (fun x : ℝ => 2 * (((x : ℂ) - a * I)⁻¹ - ((x : ℂ) + a * I)⁻¹)) := by
    apply continuous_const.mul
    exact ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ) - a * I)).inv₀
      (fun x => (side_ne_zero a x ha).1)).sub
        ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + a * I)).inv₀
          (fun x => (side_ne_zero a x ha).2.1))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, inv_horizontal a ha]

theorem legendre_square : H1 := by
  intro a b ha Z hd hlim ht hr
  have h := regularized_boundary a ha Z hd hlim
  have hzero : (a - (-a) : ℝ) • (4 * (b : ℂ) * I) - 2 * ((Real.pi : ℂ) * I) = 0 := by
    rw [← pole_integral a b ha]
    refine Eq.trans (intervalIntegral.integral_congr ?_) h
    intro x hx
    rw [uIcc_of_le (by linarith : -a ≤ a)] at hx
    exact (boundary_value a b x ha Z (ht x hx) (hr x hx)).symm
  have him := congrArg Complex.im hzero
  simp [Complex.real_smul] at him
  linarith

theorem range_two (a b : ℝ) : Set.range ![a, b] = {a, b} := by
  simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]

/-- Two independent elements algebraic over a two-element set force
the two generators to be independent. -/
theorem transfer_pair {a b u v : ℝ} (hi : AlgebraicIndependent ℚ ![u, v])
    (hu : IsAlgebraic (adjoin ℚ ({a, b} : Set ℝ)) u)
    (hv : IsAlgebraic (adjoin ℚ ({a, b} : Set ℝ)) v) :
    AlgebraicIndependent ℚ ![a, b] := by
  let M := matroid ℚ ℝ
  have huv : u ≠ v := by
    intro e
    have hne : (0 : Fin 2) ≠ 1 := by decide
    exact hne (hi.injective (by simpa using e))
  have hI : M.Indep {u, v} := by
    rw [← range_two]
    exact matroid_indep_iff.mpr hi.to_subtype_range
  have hsub : ({u, v} : Set ℝ) ⊆ M.closure {a, b} := by
    unfold M
    rw [matroid_closure_eq]
    rintro x (rfl | h)
    · exact hu
    · rw [mem_singleton_iff] at h
      subst x
      exact hv
  have hlo : 2 ≤ M.eRk {a, b} := by
    rw [← M.eRk_closure_eq, ← encard_pair huv, ← hI.eRk_eq_encard]
    exact M.eRk_mono hsub
  have hab : a ≠ b := by
    intro e
    have hl := hlo.trans (M.eRk_le_encard _)
    simp [e] at hl
  have hI' : M.Indep {a, b} := by
    apply (Matroid.indep_iff_eRk_eq_encard_of_finite (by simp)).mpr
    exact le_antisymm (M.eRk_le_encard _) (by rw [encard_pair hab]; exact hlo)
  have hinj : Function.Injective ![a, b] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab]
  apply AlgebraicIndependent.of_subtype_range hinj
  rw [← range_two] at hI'
  exact matroid_indep_iff.mp hI'

theorem period_transfer {a b p g : ℝ} (hp : p = 4 * a * b)
    (hg : g ^ 4 = 32 * p * a ^ 2) (hi : AlgebraicIndependent ℚ ![p, g]) :
    AlgebraicIndependent ℚ ![a, b] := by
  let R := adjoin ℚ ({a, b} : Set ℝ)
  have ha : a ∈ R := subset_adjoin (by simp)
  have hb : b ∈ R := subset_adjoin (by simp)
  have hpR : p ∈ R := by
    rw [hp]
    exact R.mul_mem (R.mul_mem (by norm_num) ha) hb
  have hgR : g ^ 4 ∈ R := by
    rw [hg]
    exact R.mul_mem (R.mul_mem (by norm_num) hpR) (R.pow_mem ha 2)
  apply transfer_pair hi
  · exact isAlgebraic_algebraMap (A := ℝ) (⟨p, hpR⟩ : R)
  · exact IsAlgebraic.of_pow (by decide : 0 < 4)
      (isAlgebraic_algebraMap (A := ℝ) (⟨g ^ 4, hgR⟩ : R))

/-- Neither direction of the algebraic transfer costs any transcendence
degree. In particular, the remaining hypothesis is necessary whenever
the two numerical identities hold and p is nonzero. -/
theorem period_independence_iff {a b p g : ℝ} (hp : p = 4 * a * b)
    (hg : g ^ 4 = 32 * p * a ^ 2) (hn : p ≠ 0) :
    AlgebraicIndependent ℚ ![a, b] ↔ AlgebraicIndependent ℚ ![p, g] := by
  refine ⟨?_, period_transfer hp hg⟩
  intro hi
  let R := adjoin ℚ ({p, g} : Set ℝ)
  have alg (x : ℝ) (hx : x ∈ R) : IsAlgebraic R x :=
    isAlgebraic_algebraMap (A := ℝ) (⟨x, hx⟩ : R)
  have hpR : p ∈ R := subset_adjoin (by simp)
  have hgR : g ∈ R := subset_adjoin (by simp)
  have ha0 : a ≠ 0 := by rintro rfl; simp at hp; contradiction
  have ha : IsAlgebraic R a := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    apply IsAlgebraic.of_mul (y := 32 * p) (mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity))
      (alg _ (R.mul_mem (by norm_num) hpR))
    rw [← hg]
    exact alg _ (R.pow_mem hgR 4)
  apply transfer_pair hi ha
  apply IsAlgebraic.of_mul (y := 4 * a) (mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity))
    ((alg 4 (by norm_num)).mul ha)
  rw [← hp]
  exact alg _ hpR

open OMA.R_Constant7b_irrational_gamma_one_div_four_R1
  (gamma_one_fourth_pow_four_eq)

/-- The remaining transcendence input. See Waldschmidt, AWS Lecture 3,
Corollary 3.30 (the lemniscatic case of Chudnovsky's theorem). -/
def H2 : Prop := AlgebraicIndependent ℚ ![Real.pi, Real.Gamma (1 / 4)]

theorem half_period_pos :
    0 < ∫ x in Set.Ioi (1 : ℝ), 1 / Real.sqrt (4 * x ^ 3 - 4 * x) := by
  have hnonneg : 0 ≤ ∫ x in Set.Ioi (1 : ℝ), 1 / Real.sqrt (4 * x ^ 3 - 4 * x) :=
    integral_nonneg fun x => by positivity
  apply lt_of_le_of_ne hnonneg
  intro h
  have he := gamma_one_fourth_pow_four_eq
  rw [← h, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  exact (pow_ne_zero 4 (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne') he

theorem legendre_of_shifts (hs : H1) (a b : ℝ) (ha : 0 < a) (Z : ℂ → ℂ)
    (hd : ∀ z, z ∉ {w : ℂ | ∃ m n : ℤ, w = (2 * (m : ℂ) + 2 * (n : ℂ) * I) * (a : ℂ)} →
      DifferentiableAt ℂ Z z)
    (hlim : Tendsto (fun z : ℂ => Z z - z⁻¹) (𝓝[≠] 0) (𝓝 0))
    (hr : ∀ z, z ∉ {w : ℂ | ∃ m n : ℤ, w = (2 * (m : ℂ) + 2 * (n : ℂ) * I) * (a : ℂ)} →
      Z (z + 2 * a) = Z z + 2 * b)
    (ht : ∀ z, z ∉ {w : ℂ | ∃ m n : ℤ, w = (2 * (m : ℂ) + 2 * (n : ℂ) * I) * (a : ℂ)} →
      Z (z + 2 * a * I) = Z z - 2 * b * I) :
    Real.pi = 4 * a * b := by
  have hle : -a ≤ a := by linarith
  apply hs a b ha Z (fun z hz hn => hd z (off_lattice_in_square ha hz hn)) hlim
  · intro x hx
    have h := ht (x - (a : ℂ) * I) (off_lattice_in_square ha
      (by simpa [mem_reProdIm] using And.intro hx (show -a ∈ Icc (-a) a from ⟨le_rfl, hle⟩))
      (side_ne_zero a x ha).1)
    rw [show (x : ℂ) - a * I + 2 * a * I = x + a * I by ring] at h
    exact h
  · intro x hx
    have h := hr (-(a : ℂ) + x * I) (off_lattice_in_square ha
      (by simpa [mem_reProdIm] using And.intro (show -a ∈ Icc (-a) a from ⟨le_rfl, hle⟩) hx)
      (side_ne_zero a x ha).2.2.2)
    rw [show -(a : ℂ) + x * I + 2 * a = a + x * I by ring] at h
    exact h

theorem main : H1 → H2 → OMA.R_Constant7b_irrational_gamma_one_div_four_R1.H2 := by
  intro hs hi
  unfold OMA.R_Constant7b_irrational_gamma_one_div_four_R1.H2
  dsimp only
  intro Z b hd hlim hr ht _
  have h := legendre_of_shifts hs _ b half_period_pos Z hd hlim hr ht
  exact period_transfer h gamma_one_fourth_pow_four_eq hi

end OMA.R_Constant7b_irrational_gamma_one_div_four_R1_H2_R1
