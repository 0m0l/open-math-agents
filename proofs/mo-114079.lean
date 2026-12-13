import OMAStatements.S_mo_114079
import Mathlib

open Complex Set InnerProductGeometry
open scoped ComplexConjugate Topology

namespace OMA.S_mo_114079

noncomputable def ray (q : ℚ) : ℂ := exp (((q : ℝ) * Real.pi : ℝ) * I)

theorem ray_ne_zero (q : ℚ) : ray q ≠ 0 := exp_ne_zero _

theorem ray_add (q r : ℚ) : ray (q + r) = ray q * ray r := by
  unfold ray
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

@[simp] theorem ray_zero : ray 0 = 1 := by simp [ray]

theorem ray_one : ray 1 = -1 := by simp [ray, Complex.exp_pi_mul_I]

theorem ray_half : ray (1/2) = I := by
  have h : ((1 / 2 : ℚ) : ℝ) * Real.pi = Real.pi / 2 := by norm_num; ring
  rw [ray, h]
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I

theorem ray_quarter : ray (1/4) =
    ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  have h : ((1 / 4 : ℚ) : ℝ) * Real.pi = Real.pi / 4 := by norm_num; ring
  rw [ray, h]
  exact Complex.ext
    ((Complex.exp_ofReal_mul_I_re _).trans Real.cos_pi_div_four)
    ((Complex.exp_ofReal_mul_I_im _).trans Real.sin_pi_div_four)

def OnLocus (q : ℚ) (a b p : ℂ) : Prop :=
  (ray q * ((a - p) * conj (b - p))).im = 0

/-- Turning the product of the two rays into a real number suffices for the counting argument. -/
theorem rational_angle_locus {x y : ℂ}
    (h : ∃ q : ℚ, angle x y = (q : ℝ) * Real.pi) :
    ∃ q : ℚ, (ray q * (x * conj y)).im = 0 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨q, hq⟩ := h
  rw [Complex.angle_eq_abs_arg hx hy] at hq
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (x / y).arg = (r : ℝ) * Real.pi := by
    by_cases hsign : 0 ≤ (x / y).arg
    · exact ⟨q, by simpa [abs_of_nonneg hsign] using hq⟩
    · refine ⟨-q, ?_⟩
      rw [abs_of_neg (lt_of_not_ge hsign)] at hq
      push_cast
      linarith
  have hpolar : x / y = (‖x / y‖ : ℂ) * ray r := by
    rw [ray, ← hr, Complex.norm_mul_exp_arg_mul_I]
  have hmul : (x / y) * (Complex.normSq y : ℂ) = x * conj y := by
    rw [← Complex.mul_conj, ← mul_assoc, div_mul_cancel₀ _ hy]
  refine ⟨-r, ?_⟩
  rw [← hmul, hpolar]
  have hray : ray (-r) * ray r = 1 := by rw [← ray_add, neg_add_cancel, ray_zero]
  calc
    _ = ((‖x / y‖ : ℂ) * (Complex.normSq y : ℂ) * (ray (-r) * ray r)).im := by ring_nf
    _ = 0 := by simp [hray, Complex.mul_im]

theorem rational_rays (q r : ℚ) :
    ∃ s : ℚ, angle (ray q) (ray r) = (s : ℝ) * Real.pi := by
  let k := toIocDiv Real.two_pi_pos (-Real.pi) ((q : ℝ) * Real.pi - (r : ℝ) * Real.pi)
  refine ⟨|q - r - 2 * (k : ℚ)|, ?_⟩
  rw [ray, ray, Complex.angle_exp_exp]
  calc
    _ = |((q - r - 2 * (k : ℚ) : ℚ) : ℝ) * Real.pi| := by
      congr 1
      change (q : ℝ) * Real.pi - (r : ℝ) * Real.pi - k • (2 * Real.pi) = _
      push_cast
      rw [zsmul_eq_mul]
      ring
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos, Rat.cast_abs]

/-- A circle equation and a nonconstant affine equation have a finite common locus. -/
theorem circle_line_finite (A B C D E F : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    {p : ℂ | A * p.re + B * p.im = C ∧
      p.re ^ 2 + p.im ^ 2 = D * p.re + E * p.im + F}.Finite := by
  classical
  let S := {p : ℂ | A * p.re + B * p.im = C ∧
      p.re ^ 2 + p.im ^ 2 = D * p.re + E * p.im + F}
  let u : ℂ → ℝ := fun p => B * p.re - A * p.im
  have hW : A ^ 2 + B ^ 2 ≠ 0 := by
    rcases hAB with h | h
    · exact ne_of_gt (by positivity)
    · exact ne_of_gt (by positivity)
  let P : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (A * E - B * D) *
    Polynomial.X + Polynomial.C (C ^ 2 - (A * D + B * E) * C - (A ^ 2 + B ^ 2) * F)
  have hP : P ≠ 0 := by
    intro h
    have h₂ := congrArg (fun p : Polynomial ℝ => p.coeff 2) h
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h₂
    norm_num at h₂
  have himage : (u '' S).Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hP).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hl, hc⟩ := hp
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, u]
    linear_combination (A ^ 2 + B ^ 2) * hc +
      (A * D + B * E - C - (A * p.re + B * p.im)) * hl
  apply himage.of_finite_image
  intro p hp w hw hu
  have hx : (A ^ 2 + B ^ 2) * (p.re - w.re) = 0 := by
    dsimp [u] at hu
    linear_combination A * hp.1 - A * hw.1 + B * hu
  have hy : (A ^ 2 + B ^ 2) * (p.im - w.im) = 0 := by
    dsimp [u] at hu
    linear_combination B * hp.1 - B * hw.1 - A * hu
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hW))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hW))

def anchorA : ℂ := ⟨2, 2⟩
def anchorB : ℂ := ⟨0, 3⟩

theorem anchorA_ne_neg : anchorA ≠ -anchorA := by
  intro h
  have hh := congrArg Complex.re h
  norm_num [anchorA] at hh

theorem anchorB_ne_neg : anchorB ≠ -anchorB := by
  intro h
  have hh := congrArg Complex.im h
  norm_num [anchorB] at hh

theorem fixed_positive_equation (q : ℚ) (p : ℂ) :
    (ray q * ((anchorA - p) * conj (anchorB - p))).im =
      (ray q).im * (p.re ^ 2 + p.im ^ 2 - 2 * p.re - 5 * p.im + 6) +
      (ray q).re * (p.re + 2 * p.im - 6) := by
  simp [anchorA, anchorB, Complex.mul_im, Complex.mul_re]
  ring

theorem fixed_negative_equation (q : ℚ) (p : ℂ) :
    (ray q * ((-anchorA - p) * conj (-anchorB - p))).im =
      (ray q).im * (p.re ^ 2 + p.im ^ 2 + 2 * p.re + 5 * p.im + 6) +
      (ray q).re * (-p.re - 2 * p.im - 6) := by
  simp [anchorA, anchorB, Complex.mul_im, Complex.mul_re]
  ring

theorem normalized_fixed_positive {c d : ℝ} (hc : c ≠ 0) {p : ℂ} (h :
    c * (p.re ^ 2 + p.im ^ 2 - 2 * p.re - 5 * p.im + 6) +
      d * (p.re + 2 * p.im - 6) = 0) :
    p.re ^ 2 + p.im ^ 2 = (2 - d / c) * p.re + (5 - 2 * (d / c)) * p.im - 6 + 6 * (d / c) := by
  apply (mul_right_cancel₀ hc)
  field_simp
  linear_combination h

theorem normalized_fixed_negative {c d : ℝ} (hc : c ≠ 0) {p : ℂ} (h :
    c * (p.re ^ 2 + p.im ^ 2 + 2 * p.re + 5 * p.im + 6) +
      d * (-p.re - 2 * p.im - 6) = 0) :
    p.re ^ 2 + p.im ^ 2 =
      (-2 + d / c) * p.re + (-5 + 2 * (d / c)) * p.im - 6 + 6 * (d / c) := by
  apply (mul_right_cancel₀ hc)
  field_simp
  linear_combination h

theorem finite_fixed_loci (q r : ℚ) :
    {p | OnLocus q anchorA anchorB p ∧ OnLocus r (-anchorA) (-anchorB) p}.Finite := by
  let c := (ray q).im
  let d := (ray q).re
  let e := (ray r).im
  let f := (ray r).re
  have hq (h : c = 0) : d ≠ 0 := fun hd => ray_ne_zero q (Complex.ext hd h)
  have hr (h : e = 0) : f ≠ 0 := fun hf => ray_ne_zero r (Complex.ext hf h)
  have equations {p : ℂ} (hp :
      OnLocus q anchorA anchorB p ∧ OnLocus r (-anchorA) (-anchorB) p) :
      c * (p.re ^ 2 + p.im ^ 2 - 2 * p.re - 5 * p.im + 6) + d * (p.re + 2 * p.im - 6) = 0 ∧
      e * (p.re ^ 2 + p.im ^ 2 + 2 * p.re + 5 * p.im + 6) + f * (-p.re - 2 * p.im - 6) = 0 := by
    exact ⟨(fixed_positive_equation q p).symm.trans hp.1,
      (fixed_negative_equation r p).symm.trans hp.2⟩
  have line_pos {p : ℂ} (hc : c = 0) (h :
      c * (p.re ^ 2 + p.im ^ 2 - 2 * p.re - 5 * p.im + 6) + d * (p.re + 2 * p.im - 6) = 0) :
      1 * p.re + 2 * p.im = 6 := by
    rw [hc, zero_mul, zero_add] at h
    linarith only [(mul_eq_zero.mp h).resolve_left (hq hc)]
  have line_neg {p : ℂ} (he : e = 0) (h :
      e * (p.re ^ 2 + p.im ^ 2 + 2 * p.re + 5 * p.im + 6) + f * (-p.re - 2 * p.im - 6) = 0) :
      1 * p.re + 2 * p.im = -6 := by
    rw [he, zero_mul, zero_add] at h
    linarith only [(mul_eq_zero.mp h).resolve_left (hr he)]
  by_cases hc : c = 0
  · by_cases he : e = 0
    · refine (Set.finite_empty : (∅ : Set ℂ).Finite).subset ?_
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := equations hp
      have hh := line_pos hc hp₁
      linarith only [hh, line_neg he hp₂]
    · refine (circle_line_finite 1 2 6 (-2 + f/e) (-5 + 2*(f/e))
        (-6 + 6*(f/e)) (Or.inl one_ne_zero)).subset ?_
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := equations hp
      exact ⟨line_pos hc hp₁, by linarith only [normalized_fixed_negative he hp₂]⟩
  · by_cases he : e = 0
    · refine (circle_line_finite 1 2 (-6) (2 - d/c) (5 - 2*(d/c))
        (-6 + 6*(d/c)) (Or.inl one_ne_zero)).subset ?_
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := equations hp
      exact ⟨line_neg he hp₂, by linarith only [normalized_fixed_positive hc hp₁]⟩
    · let A := 4 - (d/c + f/e)
      let B := 10 - 2*(d/c + f/e)
      have hAB : A ≠ 0 ∨ B ≠ 0 := by
        by_cases hA : A = 0
        · right
          intro hB
          dsimp [A] at hA
          dsimp [B] at hB
          linarith
        · exact Or.inl hA
      refine (circle_line_finite A B (6*(f/e-d/c)) (2-d/c) (5-2*(d/c))
        (-6+6*(d/c)) hAB).subset ?_
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := equations hp
      have h₁ := normalized_fixed_positive hc hp₁
      have h₂ := normalized_fixed_negative he hp₂
      refine ⟨?_, by linarith only [h₁]⟩
      dsimp [A, B]
      linear_combination h₂ - h₁

noncomputable def candidates : Set ℂ :=
  ⋃ q : ℚ, ⋃ r : ℚ,
    {p | OnLocus q anchorA anchorB p ∧ OnLocus r (-anchorA) (-anchorB) p}

theorem candidates_countable : candidates.Countable :=
  countable_iUnion fun q => countable_iUnion fun r => (finite_fixed_loci q r).countable

/-- Two different parameters would force the observer to lie on the direction line. -/
theorem moving_locus_subsingleton (q : ℚ) (d w p : ℂ)
    (hp : p ≠ w) (hoff : (conj d * p).im ≠ 0) :
    {s : ℝ | OnLocus q ((s : ℂ) * d) w p}.Subsingleton := by
  let η := ray q * conj (w - p)
  have hη : η ≠ 0 :=
    mul_ne_zero (ray_ne_zero q) ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hp.symm))
  have equation (s : ℝ) (hs : OnLocus q ((s : ℂ) * d) w p) :
      s * (η * d).im - (η * p).im = 0 := by
    have hprod : ray q * (((s : ℂ) * d - p) * conj (w - p)) =
        (s : ℂ) * (η * d) - η * p := by dsimp [η]; ring
    unfold OnLocus at hs
    rw [hprod] at hs
    simpa [Complex.mul_im] using hs
  intro s hs t ht
  by_contra hst
  have hdiff : (s - t) * (η * d).im = 0 := by
    linear_combination equation s hs - equation t ht
  have h₁ := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hst)
  have h₂ : (η * p).im = 0 := by
    have h := equation s hs
    rw [h₁, mul_zero, zero_sub, neg_eq_zero] at h
    exact h
  have hfactor : (conj (η * d) * (η * p)).im = Complex.normSq η * (conj d * p).im := by
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
    ring
  have hzero : (conj (η * d) * (η * p)).im = 0 := by
    rw [Complex.mul_im, Complex.conj_im, h₁, h₂]
    ring
  exact (mul_ne_zero (by simpa using hη) hoff) (hfactor ▸ hzero)

def badParameters (d w : ℂ) : Set ℝ :=
  ⋃ p : candidates, ⋃ q : ℚ,
    {s : ℝ | (p : ℂ) ≠ w ∧ (conj d * (p : ℂ)).im ≠ 0 ∧
      OnLocus q ((s : ℂ) * d) w p}

theorem badParameters_countable (d w : ℂ) : (badParameters d w).Countable := by
  have : Countable candidates := candidates_countable.to_subtype
  refine countable_iUnion fun p => countable_iUnion fun q => ?_
  by_cases hp : (p : ℂ) ≠ w
  · by_cases hoff : (conj d * (p : ℂ)).im ≠ 0
    · exact (moving_locus_subsingleton q d w p hp hoff).countable.mono fun _ h => h.2.2
    · exact Set.Subsingleton.countable fun _ h => (hoff h.2.1).elim
  · exact Set.Subsingleton.countable fun _ h => (hp h.1).elim

theorem choose_parameter (d w : ℂ) {l h : ℝ} (hlh : l < h) :
    ∃ s ∈ Ioo l h, s ∉ badParameters d w ∪ badParameters (-d) (-w) := by
  by_contra! hn
  have hc : (Ioo l h).Countable :=
    ((badParameters_countable d w).union (badParameters_countable (-d) (-w))).mono hn
  exact hlh.not_ge (Cardinal.Real.Ioo_countable_iff.mp hc)

theorem off_line_forces_bad {d w p : ℂ} {s : ℝ} (hc : p ∈ candidates)
    (hw : w ≠ -w) (hoff : (conj d * p).im ≠ 0)
    (h₁ : ∃ q, OnLocus q ((s : ℂ) * d) w p)
    (h₂ : ∃ q, OnLocus q ((s : ℂ) * (-d)) (-w) p) :
    s ∈ badParameters d w ∪ badParameters (-d) (-w) := by
  by_cases hp : p = w
  · obtain ⟨q, hq⟩ := h₂
    exact Or.inr (mem_iUnion.2 ⟨⟨p, hc⟩, mem_iUnion.2
      ⟨q, hp.trans_ne hw, by simpa only [map_neg, neg_mul, Complex.neg_im, neg_ne_zero] using hoff, hq⟩⟩)
  · obtain ⟨q, hq⟩ := h₁
    exact Or.inl (mem_iUnion.2 ⟨⟨p, hc⟩, mem_iUnion.2 ⟨q, hp, hoff, hq⟩⟩)

def diagonal : ℂ := ⟨-1, 1⟩

noncomputable def vertices (t u : ℝ) : Fin 8 → ℂ :=
  ![(t : ℂ), anchorA, anchorB, (u : ℂ) * diagonal,
    -(t : ℂ), -anchorA, -anchorB, -((u : ℂ) * diagonal)]

noncomputable def scales (t u : ℝ) : Fin 8 → ℝ :=
  ![t, 2 * Real.sqrt 2, 3, u * Real.sqrt 2, t, 2 * Real.sqrt 2, 3, u * Real.sqrt 2]

theorem ray_three_quarters : ray (3/4) = ray (1/4) * I := by
  rw [show (3/4 : ℚ) = 1/4 + 1/2 by norm_num, ray_add, ray_half]

theorem polar_vertices (t u : ℝ) (i : Fin 8) :
    vertices t u i = (scales t u i : ℂ) * ray ((i.val : ℚ) / 4) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : ray (5/4) = -ray (1/4) := by
    rw [show (5/4 : ℚ) = 1/4 + 1 by norm_num, ray_add, ray_one, mul_neg_one]
  have h6 : ray (3/2) = -I := by
    rw [show (3/2 : ℚ) = 1/2 + 1 by norm_num, ray_add, ray_one, ray_half, mul_neg_one]
  have h7 : ray (7/4) = -ray (3/4) := by
    rw [show (7/4 : ℚ) = 3/4 + 1 by norm_num, ray_add, ray_one, mul_neg_one]
  fin_cases i <;>
    norm_num [vertices, scales, Matrix.cons_val, anchorA, anchorB, diagonal,
      ray_one, ray_half, ray_quarter, ray_three_quarters, h5, h6, h7] <;>
    apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> norm_num [hsq] <;> ring

theorem scales_pos (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (i : Fin 8) :
    0 < scales t u i := by
  fin_cases i <;> norm_num [scales, Matrix.cons_val] <;> positivity

theorem vertices_nonzero {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (i : Fin 8) :
    vertices t u i ≠ 0 := by
  rw [polar_vertices]
  exact mul_ne_zero (by exact_mod_cast (scales_pos t u ht hu i).ne') (ray_ne_zero _)

noncomputable def edgeDet (t u : ℝ) (i j : Fin 8) : ℝ :=
  (conj (vertices t u (i+1) - vertices t u i) * (vertices t u j - vertices t u i)).im

theorem edgeDet_at_center (i j : Fin 8) (hi : j ≠ i) (hj : j ≠ i + 1) :
    0 < edgeDet 3 2 i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [edgeDet, vertices, anchorA, anchorB, diagonal, Matrix.cons_val,
      Complex.mul_im, Complex.mul_re, Fin.add_def] at *

theorem continuous_vertex (i : Fin 8) :
    Continuous (fun z : ℝ × ℝ => vertices z.1 z.2 i) := by
  fin_cases i <;> simp only [vertices] <;> fun_prop

theorem continuous_edgeDet (i j : Fin 8) :
    Continuous (fun z : ℝ × ℝ => edgeDet z.1 z.2 i j) := by
  unfold edgeDet
  have h₁ := continuous_vertex (i + 1)
  have h₂ := continuous_vertex i
  have h₃ := continuous_vertex j
  fun_prop

theorem vertices_strict {t u : ℝ}
    (hedge : ∀ i j : Fin 8, j ≠ i → j ≠ i + 1 → 0 < edgeDet t u i j) :
    StrictPolygon (vertices t u) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_contra hne
    by_cases hs : j = i + 1
    · have hnext : i ≠ j + 1 := by
        subst j
        fin_cases i <;> decide
      have h := hedge j i hne hnext
      unfold edgeDet at h
      rw [hij, sub_self, mul_zero] at h
      exact (lt_irrefl 0) h
    · have h := hedge i j (Ne.symm hne) hs
      unfold edgeDet at h
      rw [← hij, sub_self, mul_zero] at h
      exact (lt_irrefl 0) h
  · intro i j h₁ h₂
    exact hedge i j h₁ h₂

set_option maxHeartbeats 1200000 in
theorem convex_rectangle :
    ∃ a b c d : ℝ, a < b ∧ c < d ∧
      ∀ t ∈ Ioo a b, ∀ u ∈ Ioo c d, 0 < t ∧ 0 < u ∧ StrictPolygon (vertices t u) := by
  have he : ∀ᶠ z : ℝ × ℝ in 𝓝 ((3 : ℝ), (2 : ℝ)),
      ∀ i j : Fin 8, j ≠ i → j ≠ i + 1 → 0 < edgeDet z.1 z.2 i j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hi : j = i
    · exact Filter.Eventually.of_forall fun _ h _ => (h hi).elim
    by_cases hj : j = i + 1
    · exact Filter.Eventually.of_forall fun _ _ h => (h hj).elim
    have hm : Ioi (0 : ℝ) ∈ 𝓝 (edgeDet 3 2 i j) := Ioi_mem_nhds (edgeDet_at_center i j hi hj)
    have hcont : ContinuousAt (fun z : ℝ × ℝ => edgeDet z.1 z.2 i j) ((3 : ℝ), (2 : ℝ)) :=
      (continuous_edgeDet i j).continuousAt
    have hmem : ∀ᶠ z in 𝓝 ((3 : ℝ), (2 : ℝ)), 0 < edgeDet z.1 z.2 i j :=
      hcont.eventually_mem hm
    exact hmem.mono fun _ hz _ _ => hz
  have hp : ∀ᶠ z : ℝ × ℝ in 𝓝 ((3 : ℝ), (2 : ℝ)), 0 < z.1 ∧ 0 < z.2 :=
    prod_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 3))
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hn : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ StrictPolygon (vertices z.1 z.2)}
      ∈ 𝓝 ((3 : ℝ), (2 : ℝ)) := by
    filter_upwards [hp, he] with z hz hze
    exact ⟨hz.1, hz.2, vertices_strict hze⟩
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨a, b, ha, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨c, d, hc, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  exact ⟨a, b, c, d, ha.1.trans ha.2, hc.1.trans hc.2,
    fun t ht u hu => hST (show (t, u) ∈ S ×ˢ T from ⟨hab ht, hcd hu⟩)⟩

theorem vertices_sum (t u : ℝ) : ∑ i, vertices t u i = 0 := by
  simp [Fin.sum_univ_succ, vertices]
  abel

theorem origin_viewing (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    RationalViewing (vertices t u) 0 := by
  have hm : midpoint ℝ (vertices t u 0) (vertices t u 4) = 0 := by
    simp [vertices, midpoint_eq_smul_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hm]
    exact (convex_convexHull ℝ _).midpoint_mem
      (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨4, rfl⟩)
  · rintro ⟨i, hi⟩
    exact vertices_nonzero ht hu i hi
  · intro i
    simp only [sub_zero]
    rw [polar_vertices, polar_vertices]
    change ∃ q : ℚ,
      angle (scales t u i • ray _) (scales t u (i+1) • ray _) = (q : ℝ) * Real.pi
    rw [angle_smul_left_of_pos _ _ (scales_pos t u ht hu i),
      angle_smul_right_of_pos _ _ (scales_pos t u ht hu (i+1))]
    exact rational_rays _ _

theorem unique_viewer {t u : ℝ}
    (ht : t ∉ badParameters 1 anchorA ∪ badParameters (-1) (-anchorA))
    (hu : u ∉ badParameters diagonal anchorB ∪ badParameters (-diagonal) (-anchorB))
    {p : ℂ} (hp : RationalAngles (vertices t u) p) : p = 0 := by
  have angles (i : Fin 8) : ∃ q, OnLocus q (vertices t u i) (vertices t u (i+1)) p :=
    rational_angle_locus (hp i)
  have angles_rev (i : Fin 8) : ∃ q, OnLocus q (vertices t u (i+1)) (vertices t u i) p := by
    apply rational_angle_locus
    rw [angle_comm]
    exact hp i
  obtain ⟨q, hq⟩ := angles 1
  obtain ⟨r, hr⟩ := angles 5
  have hc : p ∈ candidates := mem_iUnion.2
    ⟨q, mem_iUnion.2 ⟨r, by simpa [vertices] using And.intro hq hr⟩⟩
  have him : p.im = 0 := by
    by_contra! hn
    apply ht
    apply off_line_forces_bad hc anchorA_ne_neg (by simpa using hn)
    · simpa [vertices] using angles 0
    · simpa [vertices] using angles 4
  have hdiag : (conj diagonal * p).im = 0 := by
    by_contra! hn
    apply hu
    apply off_line_forces_bad hc anchorB_ne_neg hn
    · simpa [vertices] using angles_rev 2
    · simpa [vertices] using angles_rev 6
  apply Complex.ext _ him
  simpa [diagonal, Complex.mul_im, him] using hdiag

theorem rational_octagon :
    ∃ (v : Fin 8 → ℂ) (r : Fin 8 → ℝ),
      StrictPolygon v ∧
      (∀ i, 0 < r i ∧
        v i = (r i : ℂ) * Complex.exp (((i.val : ℝ) * Real.pi / 4 : ℝ) * Complex.I)) ∧
      (∑ i, v i) = 0 ∧
      RationalViewing v 0 ∧
      (∀ p, RationalAngles v p → p = 0) := by
  obtain ⟨a, b, c, d, hab, hcd, hbox⟩ := convex_rectangle
  obtain ⟨t, ht, hbadT⟩ := choose_parameter 1 anchorA hab
  obtain ⟨u, hu, hbadU⟩ := choose_parameter diagonal anchorB hcd
  obtain ⟨htp, hup, hstrict⟩ := hbox t ht u hu
  refine ⟨vertices t u, scales t u, hstrict, ?_, vertices_sum t u,
    origin_viewing t u htp hup, fun _ hp => unique_viewer hbadT hbadU hp⟩
  intro i
  refine ⟨scales_pos t u htp hup i, ?_⟩
  rw [polar_vertices, ray]
  push_cast
  congr 3
  ring

end OMA.S_mo_114079

theorem OMA.solution : type_of% @OMA.S_mo_114079.main := OMA.S_mo_114079.rational_octagon
