import OMAStatements.S_mo_366980
open UpperHalfPlane Metric Finset
open scoped ContDiff
open OMA.S_mo_366980
noncomputable section
namespace OMA.Aux

/-- A finite atlas of `M` by hyperbolic discs of radius `2R` with centres `p 0, …, p (N-1)` and
isometric charts `e j`, with two small parameters `ε` and `s`. -/
structure Atlas (M : Type*) [MetricSpace M] where
  /-- number of discs -/
  N : ℕ
  /-- centres -/
  p : ℕ → M
  /-- charts -/
  e : ℕ → M → ℍ
  /-- radius -/
  R : ℝ
  /-- first small parameter -/
  ε : ℝ
  /-- second small parameter -/
  s : ℝ
  R_pos : 0 < R
  R_small : Real.cosh R ^ 2 ≤ 2
  e_center : ∀ j < N, e j (p j) = I
  e_isom : ∀ j < N, ∀ x ∈ ball (p j) (2 * R), ∀ y ∈ ball (p j) (2 * R),
    dist (e j x) (e j y) = dist x y
  cover : ∀ x, ∃ j < N, dist x (p j) < R / 2
  ε_pos : 0 < ε
  ε_small : ∀ j < N, ε * ∑ i ∈ range (j + 1),
    (if dist (p i) (p j) < 2 * R then
      hT (e j (p i)) ^ 2 + hA (e j (p i)) ^ 2 + hB (e j (p i)) ^ 2 else 0) ≤ 1 / 16
  s_pos : 0 < s
  s_small : s ^ 2 ≤ 1 / 2
  s_deriv : ∀ t, (7 + 4 * N) * s ^ 2 * deriv (angle R) t ^ 2 < ε

namespace Atlas

variable {M : Type*} [MetricSpace M] (D : Atlas M)

/-- `α_i(x) = angle (cosh d(x, p_i))`. -/
def α (i : ℕ) (x : M) : ℝ := angle D.R (Real.cosh (dist x (D.p i)))

/-- The weights `ρ_j = sin α_0 ⋯ sin α_{j-1} cos α_j`; their squares add up to `1`. -/
def ρ (j : ℕ) (x : M) : ℝ := (∏ i ∈ range j, Real.sin (D.α i x)) * Real.cos (D.α j x)

/-- Hyperboloid coordinates of the centre `p i` in the chart `e j` (zero if it is far away or
if `j < i`). -/
def vT (j i : ℕ) : ℝ := if i ≤ j ∧ dist (D.p i) (D.p j) < 2 * D.R then hT (D.e j (D.p i)) else 0
/-- Second coordinate. -/
def vA (j i : ℕ) : ℝ := if i ≤ j ∧ dist (D.p i) (D.p j) < 2 * D.R then hA (D.e j (D.p i)) else 0
/-- Third coordinate. -/
def vB (j i : ℕ) : ℝ := if i ≤ j ∧ dist (D.p i) (D.p j) < 2 * D.R then hB (D.e j (D.p i)) else 0

/-- `K_j = ε ∑_i |v_{ji}|²`. -/
def K (j : ℕ) : ℝ := D.ε * ∑ i ∈ range D.N, (D.vT j i ^ 2 + D.vA j i ^ 2 + D.vB j i ^ 2)

/-- First quadrature. -/
def W (j : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..t,
    Real.sqrt ((1 - D.K j) * ((3 - u ^ 2) * (1 + u ^ 2) / (4 * u ^ 4)) - 2 * D.K j)

/-- Second quadrature. -/
def w (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.sqrt (D.ε - (7 + 4 * D.N) * D.s ^ 2 * deriv (angle D.R) u ^ 2)

/-- The seven basic local functions, in terms of hyperboloid coordinates `(T, A, B)`. -/
def basic (j : ℕ) (T A B : ℝ) : Fin 7 → ℝ :=
  ![Real.sqrt (1 - D.K j - D.s ^ 2) * (A / T),
    Real.sqrt (1 - D.K j - D.s ^ 2) * (B / T),
    D.s * (A / T),
    D.s * (B / T),
    Real.sqrt (1 - D.K j) * ((A ^ 2 - B ^ 2) / (2 * T)),
    Real.sqrt (1 - D.K j) * (A * B / T),
    D.W j T]

/-- The four local functions which compensate the cutoff around `p i`. -/
def corr (j i : ℕ) (T A B : ℝ) : Fin 4 → ℝ :=
  ![D.w (T * D.vT j i - A * D.vA j i - B * D.vB j i),
    Real.sqrt D.ε * (D.vT j i * A + D.vA j i * T),
    Real.sqrt D.ε * (D.vT j i * B + D.vB j i * T),
    Real.sqrt D.ε * (D.vA j i * B - D.vB j i * A)]

/-- All local functions for the disc `j`. -/
def loc (j : ℕ) (x : M) : Fin 7 ⊕ (Fin D.N × Fin 4) → ℝ
  | Sum.inl k => D.basic j (hT (D.e j x)) (hA (D.e j x)) (hB (D.e j x)) k
  | Sum.inr (i, k) => D.corr j i (hT (D.e j x)) (hA (D.e j x)) (hB (D.e j x)) k

/-- The index set of the coordinates of the target space. -/
abbrev Index : Type := Fin D.N × (Fin 7 ⊕ (Fin D.N × Fin 4)) × Fin 2

/-- The explicit isometric embedding: its coordinates are
`s ρ_j cos (f_{jk} / s)` and `s ρ_j sin (f_{jk} / s)`. -/
def embedding (x : M) : EuclideanSpace ℝ D.Index :=
  WithLp.toLp 2 fun q =>
    D.s * D.ρ q.1 x *
      (if q.2.2 = 0 then Real.cos (D.loc q.1 x q.2.1 / D.s)
        else Real.sin (D.loc q.1 x q.2.1 / D.s))

end Atlas

lemma prim {f : ℝ → ℝ} {a b c : ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo a b)) (hc : c ∈ Set.Ioo a b) :
    (∀ t ∈ Set.Ioo a b, HasDerivAt (fun t => ∫ u in c..t, f u) (f t) t) ∧
    ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ ∞ (fun t => ∫ u in c..t, f u) t := by
  have h1 : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t => ∫ u in c..t, f u) (f t) t := by
    intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      apply hf.continuousOn.mono
      intro u hu
      rw [Set.mem_uIcc] at hu
      rcases hu with hu | hu
      · exact ⟨hc.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
      · exact ⟨ht.1.trans_le hu.1, hu.2.trans_lt hc.2⟩
    · exact hf.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hf.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)
  refine ⟨h1, fun t ht => ?_⟩
  have h2 : ContDiffOn ℝ ∞ (fun t => ∫ u in c..t, f u) (Set.Ioo a b) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, ?_⟩
    exact hf.congr fun t ht => (h1 t ht).deriv
  exact h2.contDiffAt (isOpen_Ioo.mem_nhds ht)

lemma angle_smooth (R : ℝ) : ContDiff ℝ ∞ (angle R) := by
  unfold angle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

lemma hyp (z : ℍ) : hT z ^ 2 = 1 + hA z ^ 2 + hB z ^ 2 := by
  have := z.im_pos.ne'
  unfold hT hA hB
  field_simp
  ring

lemma cosh_eq (z w : ℍ) :
    Real.cosh (dist z w) = hT z * hT w - hA z * hA w - hB z * hB w := by
  have h1 := z.im_pos.ne'
  have h2 := w.im_pos.ne'
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold hT hA hB
  simp only [Complex.sub_re, Complex.sub_im, coe_re, coe_im]
  field_simp
  ring

lemma hT_I : hT I = 1 := by simp [hT]
lemma hA_I : hA I = 0 := by simp [hA]
lemma hB_I : hB I = 0 := by simp [hB]

lemma cosh_I (z : ℍ) : Real.cosh (dist z I) = hT z := by
  rw [cosh_eq, hT_I, hA_I, hB_I]; ring

lemma one_le_hT (z : ℍ) : 1 ≤ hT z := by
  rw [← cosh_I]; exact Real.one_le_cosh _

lemma h_inj {z w : ℍ} (h1 : hT z = hT w) (h2 : hA z = hA w) (h3 : hB z = hB w) : z = w := by
  have : Real.cosh (dist z w) = 1 := by
    rw [cosh_eq, h1, h2, h3]; nlinarith [hyp w]
  by_contra hne
  have h4 := Real.one_lt_cosh.2 (dist_ne_zero.2 hne)
  linarith

/-- coordinate vector -/
def hv (z : ℍ) : Fin 3 → ℝ := ![hT z, hA z, hB z]
def J3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]

lemma cosh_mat (z w : ℍ) : Real.cosh (dist z w) = hv z ⬝ᵥ J3.mulVec (hv w) := by
  rw [cosh_eq]
  simp [hv, J3, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  ring

lemma exists_frame (z : ℍ) {r : ℝ} (hr : 0 < r) :
    ∃ q : Fin 3 → ℍ, (∀ i, q i ∈ ball z r) ∧ (Matrix.of fun i j => hv (q i) j).det ≠ 0 := by
  let P : ℝ → Fin 3 → ℍ := fun h => ![z, h +ᵥ z, ⟨⟨z.re, z.im * Real.exp h⟩, by
    simpa using mul_pos z.im_pos (Real.exp_pos h)⟩]
  have hy := z.im_pos
  have hc : ∀ i, Continuous fun h => P h i := by
    intro i
    fin_cases i
    · exact continuous_const
    · simp only [P]
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.2
      show Continuous fun h : ℝ => ((h +ᵥ z : ℍ) : ℂ)
      simp only [UpperHalfPlane.coe_vadd]
      fun_prop
    · simp only [P]
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.2
      show Continuous fun h : ℝ => (⟨z.re, z.im * Real.exp h⟩ : ℂ)
      have : (fun h : ℝ => (⟨z.re, z.im * Real.exp h⟩ : ℂ)) =
          fun h : ℝ => (z.re : ℂ) + ((z.im * Real.exp h : ℝ) : ℂ) * Complex.I := by
        funext h; apply Complex.ext
        · simp
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im]
          ring
      rw [this]
      fun_prop
  have h0 : ∀ i, P 0 i = z := by
    intro i
    fin_cases i
    · rfl
    · simp [P]
    · apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [P]
  have hev : ∀ i, ∀ᶠ h in nhds (0 : ℝ), P h i ∈ ball z r := by
    intro i
    apply (hc i).continuousAt.eventually_mem
    rw [h0 i]; exact ball_mem_nhds z hr
  have hall := Filter.eventually_all.2 hev
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨P (δ / 2), fun i => hh (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith) i, ?_⟩
  have hd : 0 < δ / 2 := by linarith
  generalize δ / 2 = h at hd
  have he : 1 < Real.exp h := by simpa using hd
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, P, hv, hT, hA, hB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vadd_re, vadd_im,
    mk_re, mk_im]
  have hE := Real.exp_pos h
  generalize Real.exp h = E at he hE
  have e1 : ∀ D : ℝ, D = - h * (E ^ 2 - 1) / (2 * E * z.im) → D ≠ 0 := by
    rintro D rfl
    have : 0 < h * (E ^ 2 - 1) / (2 * E * z.im) := by
      apply div_pos (mul_pos hd (by nlinarith)) (by positivity)
    have h2 : - h * (E ^ 2 - 1) / (2 * E * z.im) = -(h * (E ^ 2 - 1) / (2 * E * z.im)) := by ring
    rw [h2]; linarith
  apply e1
  field_simp
  ring

lemma exists_lin {ψ : ℍ → ℍ} {z : ℍ} {r : ℝ} (hr : 0 < r)
    (hψ : ∀ a ∈ ball z r, ∀ b ∈ ball z r, dist (ψ a) (ψ b) = dist a b) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ, (∀ w ∈ ball z r, hv (ψ w) = L.mulVec (hv w)) ∧
      L.transpose * J3 * L = J3 := by
  obtain ⟨q, hq, hdet⟩ := exists_frame z hr
  set Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => hv (q i) j with hQ
  set Q' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => hv (ψ (q i)) j with hQ'
  have hJ : J3.det ≠ 0 := by simp [J3, Matrix.det_diagonal, Fin.prod_univ_three]
  have h1 : ∀ w ∈ ball z r, (Q' * J3).mulVec (hv (ψ w)) = (Q * J3).mulVec (hv w) := by
    intro w hw
    funext i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    show hv (ψ (q i)) ⬝ᵥ J3.mulVec (hv (ψ w)) = hv (q i) ⬝ᵥ J3.mulVec (hv w)
    rw [← cosh_mat, ← cosh_mat, hψ _ (hq i) _ hw]
  have h2 : Q' * J3 * Q'.transpose = Q * J3 * Q.transpose := by
    ext i k
    have := congrFun (h1 _ (hq k)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ, hQ'] using this
  have hdQ : Q.det ≠ 0 := hdet
  have hdQ' : Q'.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_transpose, h0] at this
    have h3 : Q.det * J3.det * Q.det ≠ 0 := mul_ne_zero (mul_ne_zero hdQ hJ) hdQ
    apply h3; rw [← this]; ring
  have hu : IsUnit (Q' * J3).det := by
    rw [Matrix.det_mul]; exact (mul_ne_zero hdQ' hJ).isUnit
  have hL : ∀ w ∈ ball z r, hv (ψ w) = ((Q' * J3)⁻¹ * (Q * J3)).mulVec (hv w) := by
    intro w hw
    rw [← Matrix.mulVec_mulVec, ← h1 w hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  refine ⟨_, hL, ?_⟩
  generalize (Q' * J3)⁻¹ * (Q * J3) = L at hL
  have h4 : Q'.transpose = L * Q.transpose := by
    ext i k
    have := congrFun (hL _ (hq k)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ, hQ'] using this
  have h5 : Q' = Q * L.transpose := by
    have := congrArg Matrix.transpose h4
    simpa [Matrix.transpose_mul] using this
  have h6 : Q * (L.transpose * J3 * L) * Q.transpose = Q * J3 * Q.transpose := by
    rw [← h2, h4, h5]; simp only [Matrix.mul_assoc]
  have uQ : IsUnit Q.det := hdQ.isUnit
  have uQt : IsUnit Q.transpose.det := by rw [Matrix.det_transpose]; exact uQ
  have h7 := congrArg (fun X => Q⁻¹ * (X * Q.transpose⁻¹)) h6
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uQt, Matrix.mul_one,
    Matrix.nonsing_inv_mul_cancel_left _ _ uQ] using h7

/-- the coordinates as functions of a complex variable -/
lemma smooth_h (z : ℍ) : ContDiffAt ℝ ∞ (fun w : ℂ => hT (ofComplex w)) z ∧
    ContDiffAt ℝ ∞ (fun w : ℂ => hA (ofComplex w)) z ∧
    ContDiffAt ℝ ∞ (fun w : ℂ => hB (ofComplex w)) z := by
  have hy : (z : ℂ).im ≠ 0 := z.im_pos.ne'
  have hre : ContDiffAt ℝ ∞ (fun w : ℂ => w.re) (z : ℂ) := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ (fun w : ℂ => w.im) (z : ℂ) := Complex.imCLM.contDiff.contDiffAt
  have hev : ∀ᶠ w : ℂ in nhds (z : ℂ), 0 < w.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds z.im_pos)
  refine ⟨?_, ?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun w : ℂ =>
      (w.re ^ 2 + w.im ^ 2 + 1) / (2 * w.im)) ?_ ?_
    · exact (((hre.pow 2).add (him.pow 2)).add contDiffAt_const).div (contDiffAt_const.mul him)
        (mul_ne_zero two_ne_zero hy)
    · filter_upwards [hev] with w hw
      rw [ofComplex_apply_of_im_pos hw]; rfl
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun w : ℂ =>
      (w.re ^ 2 + w.im ^ 2 - 1) / (2 * w.im)) ?_ ?_
    · exact (((hre.pow 2).add (him.pow 2)).sub contDiffAt_const).div (contDiffAt_const.mul him)
        (mul_ne_zero two_ne_zero hy)
    · filter_upwards [hev] with w hw
      rw [ofComplex_apply_of_im_pos hw]; rfl
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun w : ℂ => w.re / w.im) (hre.div him hy) ?_
    filter_upwards [hev] with w hw
    rw [ofComplex_apply_of_im_pos hw]; rfl

lemma curve_h (z : ℍ) (v : ℂ) : ∃ T' A' B' : ℝ,
    HasDerivAt (fun t : ℝ => hT (ofComplex (z + t * v))) T' 0 ∧
    HasDerivAt (fun t : ℝ => hA (ofComplex (z + t * v))) A' 0 ∧
    HasDerivAt (fun t : ℝ => hB (ofComplex (z + t * v))) B' 0 ∧
    A' ^ 2 + B' ^ 2 - T' ^ 2 = ‖v‖ ^ 2 / z.im ^ 2 := by
  have hy : z.im ≠ 0 := z.im_pos.ne'
  have hx : HasDerivAt (fun t : ℝ => z.re + t * v.re) v.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add z.re
  have hY : HasDerivAt (fun t : ℝ => z.im + t * v.im) v.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add z.im
  have hev : ∀ᶠ t : ℝ in nhds 0, 0 < z.im + t * v.im := by
    apply hY.continuousAt.eventually (lt_mem_nhds _)
    simpa using z.im_pos
  have hof : ∀ t : ℝ, 0 < z.im + t * v.im →
      (ofComplex ((z : ℂ) + t * v)).re = z.re + t * v.re ∧
      (ofComplex ((z : ℂ) + t * v)).im = z.im + t * v.im := by
    intro t ht
    have : 0 < ((z : ℂ) + t * v).im := by simpa using ht
    rw [ofComplex_apply_of_im_pos this]
    constructor
    · show ((z : ℂ) + t * v).re = _
      simp
    · show ((z : ℂ) + t * v).im = _
      simp
  have hn : HasDerivAt (fun t : ℝ => (z.re + t * v.re) ^ 2 + (z.im + t * v.im) ^ 2)
      (2 * z.re * v.re + 2 * z.im * v.im) 0 := by
    have := (hx.pow 2).add (hY.pow 2)
    convert! this using 1
    simp
  have h2 := hY.const_mul 2
  have hne : 2 * (z.im + (0 : ℝ) * v.im) ≠ 0 := by simpa using hy
  refine ⟨_, _, _, ((hn.add_const 1).div h2 hne).congr_of_eventuallyEq ?_,
    ((hn.sub_const 1).div h2 hne).congr_of_eventuallyEq ?_,
    (hx.div hY (by simpa using hy)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hev] with t ht
    simp only [hT, (hof t ht).1, (hof t ht).2, Pi.div_apply]
  · filter_upwards [hev] with t ht
    simp only [hA, (hof t ht).1, (hof t ht).2, Pi.div_apply]
  · filter_upwards [hev] with t ht
    simp only [hB, (hof t ht).1, (hof t ht).2, Pi.div_apply]
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [zero_mul, add_zero]
    field_simp
    ring

lemma ofC_tendsto (z : ℍ) : Filter.Tendsto (fun w : ℂ => ofComplex w) (nhds (z : ℂ)) (nhds z) := by
  have h := (ofComplex.continuousAt (x := (z : ℂ)) (by
    have : (z : ℂ) ∈ Set.range UpperHalfPlane.coe := ⟨z, rfl⟩
    simpa [ofComplex] using this))
  have h2 := h.tendsto
  rwa [ofComplex_apply] at h2

lemma line_tendsto (z : ℍ) (v : ℂ) :
    Filter.Tendsto (fun t : ℝ => (z : ℂ) + t * v) (nhds 0) (nhds (z : ℂ)) := by
  have : Continuous fun t : ℝ => (z : ℂ) + t * v := by fun_prop
  have h := this.tendsto 0
  simpa using h

lemma psi_data {ψ : ℍ → ℍ} {z : ℍ} {r : ℝ} (hr : 0 < r)
    (hψ : ∀ a ∈ ball z r, ∀ b ∈ ball z r, dist (ψ a) (ψ b) = dist a b) :
    (ContDiffAt ℝ ∞ (fun w : ℂ => hT (ψ (ofComplex w))) z ∧
      ContDiffAt ℝ ∞ (fun w : ℂ => hA (ψ (ofComplex w))) z ∧
      ContDiffAt ℝ ∞ (fun w : ℂ => hB (ψ (ofComplex w))) z) ∧
    ∀ v : ℂ, ∃ T' A' B' : ℝ,
      HasDerivAt (fun t : ℝ => hT (ψ (ofComplex (z + t * v)))) T' 0 ∧
      HasDerivAt (fun t : ℝ => hA (ψ (ofComplex (z + t * v)))) A' 0 ∧
      HasDerivAt (fun t : ℝ => hB (ψ (ofComplex (z + t * v)))) B' 0 ∧
      A' ^ 2 + B' ^ 2 - T' ^ 2 = ‖v‖ ^ 2 / z.im ^ 2 ∧
      hT (ψ z) * T' = hA (ψ z) * A' + hB (ψ z) * B' := by
  obtain ⟨L, hL, hJ⟩ := exists_lin hr hψ
  have hb : ∀ᶠ w : ℂ in nhds (z : ℂ), ofComplex w ∈ ball z r :=
    (ofC_tendsto z).eventually (ball_mem_nhds z hr)
  have hL0 : ∀ w ∈ ball z r, hT (ψ w) = L 0 0 * hT w + L 0 1 * hA w + L 0 2 * hB w := by
    intro w hw
    have := congrFun (hL w hw) 0
    simpa [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hL1 : ∀ w ∈ ball z r, hA (ψ w) = L 1 0 * hT w + L 1 1 * hA w + L 1 2 * hB w := by
    intro w hw
    have := congrFun (hL w hw) 1
    simpa [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hL2 : ∀ w ∈ ball z r, hB (ψ w) = L 2 0 * hT w + L 2 1 * hA w + L 2 2 * hB w := by
    intro w hw
    have := congrFun (hL w hw) 2
    simpa [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  obtain ⟨sT, sA, sB⟩ := smooth_h z
  refine ⟨⟨?_, ?_, ?_⟩, fun v => ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq (((contDiffAt_const (c := L 0 0)).mul sT).add
      ((contDiffAt_const (c := L 0 1)).mul sA) |>.add ((contDiffAt_const (c := L 0 2)).mul sB)) ?_
    filter_upwards [hb] with w hw using hL0 _ hw
  · refine ContDiffAt.congr_of_eventuallyEq (((contDiffAt_const (c := L 1 0)).mul sT).add
      ((contDiffAt_const (c := L 1 1)).mul sA) |>.add ((contDiffAt_const (c := L 1 2)).mul sB)) ?_
    filter_upwards [hb] with w hw using hL1 _ hw
  · refine ContDiffAt.congr_of_eventuallyEq (((contDiffAt_const (c := L 2 0)).mul sT).add
      ((contDiffAt_const (c := L 2 1)).mul sA) |>.add ((contDiffAt_const (c := L 2 2)).mul sB)) ?_
    filter_upwards [hb] with w hw using hL2 _ hw
  · obtain ⟨T', A', B', dT, dA, dB, hG⟩ := curve_h z v
    have hb' := (line_tendsto z v).eventually hb
    have e0 : HasDerivAt (fun t : ℝ => hT (ψ (ofComplex (z + t * v))))
        (L 0 0 * T' + L 0 1 * A' + L 0 2 * B') 0 := by
      refine (((dT.const_mul _).add (dA.const_mul _)).add
        (dB.const_mul _)).congr_of_eventuallyEq ?_
      filter_upwards [hb'] with t ht using hL0 _ ht
    have e1 : HasDerivAt (fun t : ℝ => hA (ψ (ofComplex (z + t * v))))
        (L 1 0 * T' + L 1 1 * A' + L 1 2 * B') 0 := by
      refine (((dT.const_mul _).add (dA.const_mul _)).add
        (dB.const_mul _)).congr_of_eventuallyEq ?_
      filter_upwards [hb'] with t ht using hL1 _ ht
    have e2 : HasDerivAt (fun t : ℝ => hB (ψ (ofComplex (z + t * v))))
        (L 2 0 * T' + L 2 1 * A' + L 2 2 * B') 0 := by
      refine (((dT.const_mul _).add (dA.const_mul _)).add
        (dB.const_mul _)).congr_of_eventuallyEq ?_
      filter_upwards [hb'] with t ht using hL2 _ ht
    refine ⟨_, _, _, e0, e1, e2, ?_, ?_⟩
    · have m : ∀ i k, (L.transpose * J3 * L) i k = J3 i k := fun i k => by rw [hJ]
      have m00 := m 0 0
      have m01 := m 0 1
      have m02 := m 0 2
      have m11 := m 1 1
      have m12 := m 1 2
      have m22 := m 2 2
      simp [J3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] at m00 m01 m02 m11 m12 m22
      rw [← hG]
      linear_combination (-T' ^ 2) * m00 - 2 * T' * A' * m01 - 2 * T' * B' * m02 - A' ^ 2 * m11
        - 2 * A' * B' * m12 - B' ^ 2 * m22
    · have l := e0.pow 2
      have l2 := ((e1.pow 2).const_add 1).add (e2.pow 2)
      have l3 : HasDerivAt (fun t : ℝ => hT (ψ (ofComplex (z + t * v))) ^ 2) _ 0 :=
        l2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hyp _)
      have := l.unique l3
      simp only [Complex.ofReal_zero, zero_mul, add_zero, ofComplex_apply] at this
      norm_num at this
      linarith

variable {M : Type*} [MetricSpace M]

lemma sum_le_range {N j : ℕ} (hj : j < N) (f : ℕ → ℝ) :
    ∑ i ∈ range N, (if i ≤ j then f i else 0) = ∑ i ∈ range (j + 1), f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma K_eq (D : Atlas M) {j : ℕ} (hj : j < D.N) :
    0 ≤ D.K j ∧ D.K j ≤ 1 / 16 := by
  constructor
  · unfold Atlas.K
    exact mul_nonneg D.ε_pos.le (Finset.sum_nonneg fun i _ => by positivity)
  · refine le_trans (le_of_eq ?_) (D.ε_small j hj)
    unfold Atlas.K
    congr 1
    rw [← sum_le_range hj]
    apply Finset.sum_congr rfl
    intro i _
    unfold Atlas.vT Atlas.vA Atlas.vB
    by_cases h1 : i ≤ j <;> by_cases h2 : dist (D.p i) (D.p j) < 2 * D.R <;> simp [h1, h2]

/-- the radicand of the first quadrature -/
def rad (K u : ℝ) : ℝ := (1 - K) * ((3 - u ^ 2) * (1 + u ^ 2) / (4 * u ^ 4)) - 2 * K

lemma rad_pos {K u : ℝ} (h1 : K ≤ 1 / 16) (hu : 0 < u) (hu2 : u ^ 2 < 2) :
    0 < rad K u := by
  unfold rad
  have h2 : 3 / 16 ≤ (3 - u ^ 2) * (1 + u ^ 2) / (4 * u ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg u, mul_pos hu hu]
  nlinarith

lemma W_facts (D : Atlas M) {j : ℕ} (hj : j < D.N) {t : ℝ} (h1 : 1 ≤ t) (h2 : t ^ 2 < 2) :
    HasDerivAt (D.W j) (Real.sqrt (rad (D.K j) t)) t ∧ ContDiffAt ℝ ∞ (D.W j) t := by
  obtain ⟨k0, k1⟩ := K_eq D hj
  have hs : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2), 0 < u ∧ u ^ 2 < 2 := by
    intro u hu
    refine ⟨hu.1, ?_⟩
    have := Real.lt_sqrt hu.1.le |>.1 hu.2
    exact this
  have hc : ContDiffOn ℝ ∞ (fun u => Real.sqrt (rad (D.K j) u)) (Set.Ioo 0 (Real.sqrt 2)) := by
    intro u hu
    obtain ⟨u0, u2⟩ := hs u hu
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sqrt _ (rad_pos k1 u0 u2).ne'
    unfold rad
    apply ContDiffAt.sub _ contDiffAt_const
    apply contDiffAt_const.mul
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · positivity
  have m1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2) :=
    ⟨one_pos, Real.lt_sqrt zero_le_one |>.2 (by norm_num)⟩
  have mt : t ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2) :=
    ⟨by linarith, Real.lt_sqrt (by linarith) |>.2 h2⟩
  obtain ⟨p1, p2⟩ := prim hc m1
  exact ⟨p1 t mt, p2 t mt⟩

lemma w_facts (D : Atlas M) (t : ℝ) :
    HasDerivAt D.w (Real.sqrt (D.ε - (7 + 4 * D.N) * D.s ^ 2 * deriv (angle D.R) t ^ 2)) t ∧
      ContDiffAt ℝ ∞ D.w t := by
  have hd : ContDiff ℝ ∞ (deriv (angle D.R)) :=
    ((contDiff_infty_iff_deriv.1 (angle_smooth D.R)).2)
  have hc : ContDiff ℝ ∞
      (fun u => Real.sqrt (D.ε - (7 + 4 * D.N) * D.s ^ 2 * deriv (angle D.R) u ^ 2)) := by
    apply ContDiff.sqrt
    · exact contDiff_const.sub (contDiff_const.mul (hd.pow 2))
    · intro u
      have := D.s_deriv u
      linarith
  obtain ⟨p1, p2⟩ := prim (a := min 0 t - 1) (b := max 0 t + 1) (c := 0) hc.contDiffOn
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
  have mt : t ∈ Set.Ioo (min 0 t - 1) (max 0 t + 1) :=
    ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  exact ⟨p1 t mt, p2 t mt⟩

lemma basic_alg {T A B T' A' B' : ℝ} (hT0 : 0 < T) (h1 : T ^ 2 = 1 + A ^ 2 + B ^ 2)
    (h2 : T * T' = A * A' + B * B') :
    ((A' * T - A * T') / T ^ 2) ^ 2 + ((B' * T - B * T') / T ^ 2) ^ 2 +
      ((A * A' - B * B') / T - (A ^ 2 - B ^ 2) * T' / (2 * T ^ 2)) ^ 2 +
      ((A' * B + A * B') / T - A * B * T' / T ^ 2) ^ 2 +
      (3 - T ^ 2) * (1 + T ^ 2) / (4 * T ^ 4) * T' ^ 2 = A' ^ 2 + B' ^ 2 - T' ^ 2 := by
  have e1 : ((A' * T - A * T') / T ^ 2) ^ 2 + ((B' * T - B * T') / T ^ 2) ^ 2 =
      (A' ^ 2 + B' ^ 2) / T ^ 2 - 2 * T' * (A * A' + B * B') / T ^ 3
        + (A ^ 2 + B ^ 2) * T' ^ 2 / T ^ 4 := by
    field_simp; ring
  have e2 : ((A * A' - B * B') / T - (A ^ 2 - B ^ 2) * T' / (2 * T ^ 2)) ^ 2 +
      ((A' * B + A * B') / T - A * B * T' / T ^ 2) ^ 2 =
      (A ^ 2 + B ^ 2) * (A' ^ 2 + B' ^ 2) / T ^ 2
        - (A ^ 2 + B ^ 2) * (A * A' + B * B') * T' / T ^ 3
        + (A ^ 2 + B ^ 2) ^ 2 * T' ^ 2 / (4 * T ^ 4) := by
    field_simp; ring
  have h3 : A ^ 2 + B ^ 2 = T ^ 2 - 1 := by linarith
  have e3 := congrArg₂ (· + ·) e1 e2
  rw [← h2, h3] at e3
  have : ∀ a b c d e f : ℝ, (a + b) + (c + d) = f → a + b + c + d + e = f + e := by
    intros; linarith
  rw [this _ _ _ _ _ _ e3]
  field_simp
  ring

lemma basic_deriv (D : Atlas M) {j : ℕ} (hj : j < D.N) {T A B : ℝ → ℝ} {T' A' B' : ℝ}
    (dT : HasDerivAt T T' 0) (dA : HasDerivAt A A' 0) (dB : HasDerivAt B B' 0)
    (h0 : 1 ≤ T 0) (h02 : T 0 ^ 2 < 2)
    (h1 : T 0 ^ 2 = 1 + A 0 ^ 2 + B 0 ^ 2) (h2 : T 0 * T' = A 0 * A' + B 0 * B') :
    ∃ d : Fin 7 → ℝ, (∀ k, HasDerivAt (fun t => D.basic j (T t) (A t) (B t) k) (d k) 0) ∧
      ∑ k, d k ^ 2 = (1 - D.K j) * (A' ^ 2 + B' ^ 2 - T' ^ 2) - 2 * D.K j * T' ^ 2 := by
  obtain ⟨k0, k1⟩ := K_eq D hj
  have hT0 : 0 < T 0 := by linarith
  have q1 : HasDerivAt (fun t => A t / T t) ((A' * T 0 - A 0 * T') / T 0 ^ 2) 0 :=
    dA.div dT hT0.ne'
  have q2 : HasDerivAt (fun t => B t / T t) ((B' * T 0 - B 0 * T') / T 0 ^ 2) 0 :=
    dB.div dT hT0.ne'
  have q3 : HasDerivAt (fun t => (A t ^ 2 - B t ^ 2) / (2 * T t))
      ((A 0 * A' - B 0 * B') / T 0 - (A 0 ^ 2 - B 0 ^ 2) * T' / (2 * T 0 ^ 2)) 0 := by
    have := ((dA.pow 2).sub (dB.pow 2)).div (dT.const_mul 2) (by positivity)
    convert! this using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    field_simp
    push_cast
    ring
  have q4 : HasDerivAt (fun t => A t * B t / T t)
      ((A' * B 0 + A 0 * B') / T 0 - A 0 * B 0 * T' / T 0 ^ 2) 0 := by
    have := (dA.mul dB).div dT hT0.ne'
    convert! this using 1
    simp only [Pi.mul_apply]
    field_simp
  have q5 : HasDerivAt (fun t => D.W j (T t)) (Real.sqrt (rad (D.K j) (T 0)) * T') 0 :=
    (W_facts D hj h0 h02).1.comp (0 : ℝ) dT
  refine ⟨![Real.sqrt (1 - D.K j - D.s ^ 2) * ((A' * T 0 - A 0 * T') / T 0 ^ 2),
    Real.sqrt (1 - D.K j - D.s ^ 2) * ((B' * T 0 - B 0 * T') / T 0 ^ 2),
    D.s * ((A' * T 0 - A 0 * T') / T 0 ^ 2),
    D.s * ((B' * T 0 - B 0 * T') / T 0 ^ 2),
    Real.sqrt (1 - D.K j) *
      ((A 0 * A' - B 0 * B') / T 0 - (A 0 ^ 2 - B 0 ^ 2) * T' / (2 * T 0 ^ 2)),
    Real.sqrt (1 - D.K j) * ((A' * B 0 + A 0 * B') / T 0 - A 0 * B 0 * T' / T 0 ^ 2),
    Real.sqrt (rad (D.K j) (T 0)) * T'], ?_, ?_⟩
  · intro k
    fin_cases k
    · exact q1.const_mul _
    · exact q2.const_mul _
    · exact q1.const_mul _
    · exact q2.const_mul _
    · exact q3.const_mul _
    · exact q4.const_mul _
    · exact q5
  · have hs := D.s_small
    have r1 : Real.sqrt (1 - D.K j - D.s ^ 2) ^ 2 = 1 - D.K j - D.s ^ 2 :=
      Real.sq_sqrt (by linarith)
    have r2 : Real.sqrt (1 - D.K j) ^ 2 = 1 - D.K j := Real.sq_sqrt (by linarith)
    have r3 : Real.sqrt (rad (D.K j) (T 0)) ^ 2 = rad (D.K j) (T 0) :=
      Real.sq_sqrt (rad_pos k1 hT0 h02).le
    have key := basic_alg hT0 h1 h2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      mul_pow, r1, r2, r3]
    unfold rad
    rw [← key]
    ring

lemma basic_smooth (D : Atlas M) {j : ℕ} (hj : j < D.N) {T A B : ℂ → ℝ} {z : ℂ}
    (dT : ContDiffAt ℝ ∞ T z) (dA : ContDiffAt ℝ ∞ A z) (dB : ContDiffAt ℝ ∞ B z)
    (h0 : 1 ≤ T z) (h02 : T z ^ 2 < 2) (k : Fin 7) :
    ContDiffAt ℝ ∞ (fun t => D.basic j (T t) (A t) (B t) k) z := by
  have hT0 : T z ≠ 0 := by linarith
  have q1 := dA.div dT hT0
  have q2 := dB.div dT hT0
  have q3 := ((dA.pow 2).sub (dB.pow 2)).div ((contDiffAt_const (c := (2 : ℝ))).mul dT)
    (mul_ne_zero two_ne_zero hT0)
  have q4 := (dA.mul dB).div dT hT0
  have q5 : ContDiffAt ℝ ∞ (fun t => D.W j (T t)) z :=
    (W_facts D hj h0 h02).2.comp z dT
  fin_cases k
  · exact contDiffAt_const.mul q1
  · exact contDiffAt_const.mul q2
  · exact contDiffAt_const.mul q1
  · exact contDiffAt_const.mul q2
  · exact contDiffAt_const.mul q3
  · exact contDiffAt_const.mul q4
  · exact q5

lemma corr_deriv (D : Atlas M) (j i : ℕ) {T A B : ℝ → ℝ} {T' A' B' : ℝ}
    (dT : HasDerivAt T T' 0) (dA : HasDerivAt A A' 0) (dB : HasDerivAt B B' 0) :
    ∃ d : Fin 4 → ℝ, (∀ k, HasDerivAt (fun t => D.corr j i (T t) (A t) (B t) k) (d k) 0) ∧
      ∑ k, d k ^ 2 = D.ε * (D.vT j i ^ 2 + D.vA j i ^ 2 + D.vB j i ^ 2)
          * (T' ^ 2 + A' ^ 2 + B' ^ 2)
        - (7 + 4 * D.N) * D.s ^ 2 *
          (deriv (angle D.R) (T 0 * D.vT j i - A 0 * D.vA j i - B 0 * D.vB j i) *
            (T' * D.vT j i - A' * D.vA j i - B' * D.vB j i)) ^ 2 := by
  have dX : HasDerivAt (fun t => T t * D.vT j i - A t * D.vA j i - B t * D.vB j i)
      (T' * D.vT j i - A' * D.vA j i - B' * D.vB j i) 0 :=
    ((dT.mul_const _).sub (dA.mul_const _)).sub (dB.mul_const _)
  have q1 := (w_facts D (T 0 * D.vT j i - A 0 * D.vA j i - B 0 * D.vB j i)).1.comp (0 : ℝ) dX
  refine ⟨![Real.sqrt (D.ε - (7 + 4 * D.N) * D.s ^ 2 *
      deriv (angle D.R) (T 0 * D.vT j i - A 0 * D.vA j i - B 0 * D.vB j i) ^ 2) *
      (T' * D.vT j i - A' * D.vA j i - B' * D.vB j i),
    Real.sqrt D.ε * (D.vT j i * A' + D.vA j i * T'),
    Real.sqrt D.ε * (D.vT j i * B' + D.vB j i * T'),
    Real.sqrt D.ε * (D.vA j i * B' - D.vB j i * A')], ?_, ?_⟩
  · intro k
    fin_cases k
    · exact q1
    · exact ((dA.const_mul _).add (dT.const_mul _)).const_mul _
    · exact ((dB.const_mul _).add (dT.const_mul _)).const_mul _
    · exact ((dB.const_mul _).sub (dA.const_mul _)).const_mul _
  · have r1 : Real.sqrt D.ε ^ 2 = D.ε := Real.sq_sqrt D.ε_pos.le
    have r2 := Real.sq_sqrt (sub_pos.2 (D.s_deriv
      (T 0 * D.vT j i - A 0 * D.vA j i - B 0 * D.vB j i))).le
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      mul_pow, r1, r2]
    ring

lemma corr_smooth (D : Atlas M) (j i : ℕ) {T A B : ℂ → ℝ} {z : ℂ}
    (dT : ContDiffAt ℝ ∞ T z) (dA : ContDiffAt ℝ ∞ A z) (dB : ContDiffAt ℝ ∞ B z) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun t => D.corr j i (T t) (A t) (B t) k) z := by
  have dX : ContDiffAt ℝ ∞ (fun t => T t * D.vT j i - A t * D.vA j i - B t * D.vB j i) z :=
    ((dT.mul contDiffAt_const).sub (dA.mul contDiffAt_const)).sub (dB.mul contDiffAt_const)
  have q : ContDiffAt ℝ ∞
      (fun t => D.w (T t * D.vT j i - A t * D.vA j i - B t * D.vB j i)) z :=
    ContDiffAt.comp (g := D.w) z
      (w_facts D (T z * D.vT j i - A z * D.vA j i - B z * D.vB j i)).2 dX
  fin_cases k
  · exact q
  · exact contDiffAt_const.mul ((contDiffAt_const.mul dA).add (contDiffAt_const.mul dT))
  · exact contDiffAt_const.mul ((contDiffAt_const.mul dB).add (contDiffAt_const.mul dT))
  · exact contDiffAt_const.mul ((contDiffAt_const.mul dB).sub (contDiffAt_const.mul dA))

lemma lp_cont {φ : ℍ → M} {z : ℍ} {r : ℝ} (h : IsLocalParam φ z r) : ContinuousAt φ z := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε r, lt_min hε h.1, fun {a} ha => ?_⟩
  rw [h.2.1 a (mem_ball.2 (ha.trans_le (min_le_right _ _))) z (mem_ball_self h.1)]
  exact ha.trans_le (min_le_left _ _)

lemma phi_tendsto {φ : ℍ → M} {z : ℍ} {r : ℝ} (h : IsLocalParam φ z r) :
    Filter.Tendsto (fun w : ℂ => φ (ofComplex w)) (nhds (z : ℂ)) (nhds (φ z)) :=
  (lp_cont h).tendsto.comp (ofC_tendsto z)

lemma chart_iso (D : Atlas M) {j : ℕ} (hj : j < D.N) {φ : ℍ → M} {z : ℍ} {r : ℝ}
    (h : IsLocalParam φ z r) (hd : dist (φ z) (D.p j) < 2 * D.R) :
    ∃ r' > 0, ∀ a ∈ ball z r', ∀ b ∈ ball z r',
      dist (D.e j (φ a)) (D.e j (φ b)) = dist a b := by
  have key : ∀ a ∈ ball z (min r (2 * D.R - dist (φ z) (D.p j))),
      a ∈ ball z r ∧ φ a ∈ ball (D.p j) (2 * D.R) := by
    intro a ha
    rw [mem_ball] at ha
    have h1 : a ∈ ball z r := mem_ball.2 (ha.trans_le (min_le_left _ _))
    refine ⟨h1, mem_ball.2 ?_⟩
    have h2 := ha.trans_le (min_le_right _ _)
    have h3 := dist_triangle (φ a) (φ z) (D.p j)
    rw [h.2.1 a h1 z (mem_ball_self h.1)] at h3
    linarith
  refine ⟨min r (2 * D.R - dist (φ z) (D.p j)), lt_min h.1 (by linarith), ?_⟩
  intro a ha b hb
  rw [D.e_isom j hj _ (key a ha).2 _ (key b hb).2, h.2.1 a (key a ha).1 b (key b hb).1]

lemma cosh_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Real.cosh a ≤ Real.cosh b :=
  Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)])

lemma cosh_smono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Real.cosh a < Real.cosh b :=
  Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab.le)])

lemma alpha_near (D : Atlas M) {i : ℕ} (hi : i < D.N) {y : M} (hy : dist y (D.p i) < 2 * D.R) :
    D.α i y = angle D.R (hT (D.e i y)) := by
  have hR := D.R_pos
  unfold Atlas.α
  rw [← D.e_isom i hi y (mem_ball.2 hy) (D.p i) (mem_ball_self (by linarith)), D.e_center i hi,
    cosh_I]

lemma alpha_far (D : Atlas M) (i : ℕ) {y : M} (hy : 3 * D.R / 4 ≤ dist y (D.p i)) :
    D.α i y = Real.pi / 2 := by
  have hR := D.R_pos
  unfold Atlas.α angle
  have h1 := cosh_mono (by linarith) hy
  have h2 : Real.cosh (D.R / 2) < Real.cosh (3 * D.R / 4) :=
    cosh_smono (by linarith) (by linarith)
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [one_le_div (by linarith)]
  linarith

lemma alpha_zero (D : Atlas M) (i : ℕ) {y : M} (hy : dist y (D.p i) ≤ D.R / 2) :
    D.α i y = 0 := by
  have hR := D.R_pos
  unfold Atlas.α angle
  have h1 := cosh_mono dist_nonneg hy
  have h2 : Real.cosh (D.R / 2) < Real.cosh (3 * D.R / 4) :=
    cosh_smono (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith

lemma alpha_rel (D : Atlas M) {i j : ℕ} (hj : j < D.N) (hij : i ≤ j)
    (hn : dist (D.p i) (D.p j) < 2 * D.R) {y : M} (hy : dist y (D.p j) < 2 * D.R) :
    D.α i y = angle D.R (hT (D.e j y) * D.vT j i - hA (D.e j y) * D.vA j i
      - hB (D.e j y) * D.vB j i) := by
  unfold Atlas.α Atlas.vT Atlas.vA Atlas.vB
  rw [if_pos ⟨hij, hn⟩, if_pos ⟨hij, hn⟩, if_pos ⟨hij, hn⟩, ← cosh_eq,
    D.e_isom j hj y (mem_ball.2 hy) (D.p i) (mem_ball.2 hn)]

lemma alpha_rel' (D : Atlas M) {i j : ℕ} (hn : ¬ dist (D.p i) (D.p j) < 2 * D.R) {y : M}
    (hy : dist y (D.p j) < D.R) : D.α i y = Real.pi / 2 := by
  apply alpha_far
  have := dist_triangle (D.p i) y (D.p j)
  rw [dist_comm (D.p i) y] at this
  have hR := D.R_pos
  push Not at hn
  linarith

lemma alpha_smooth (D : Atlas M) {i : ℕ} (hi : i < D.N) {φ : ℍ → M} {z : ℍ} {r : ℝ}
    (h : IsLocalParam φ z r) : ContDiffAt ℝ ∞ (fun w : ℂ => D.α i (φ (ofComplex w))) z := by
  have hR := D.R_pos
  by_cases hd : dist (φ z) (D.p i) < 2 * D.R
  · obtain ⟨r', hr', hiso⟩ := chart_iso D hi h hd
    have hs := (psi_data (ψ := fun a => D.e i (φ a)) hr' hiso).1.1
    refine ((angle_smooth D.R).contDiffAt.comp (z : ℂ) hs).congr_of_eventuallyEq ?_
    have : ∀ᶠ y in nhds (φ z), dist y (D.p i) < 2 * D.R :=
      isOpen_ball.mem_nhds (mem_ball.2 hd)
    filter_upwards [(phi_tendsto h).eventually this] with w hw
    exact alpha_near D hi hw
  · refine (contDiffAt_const (c := Real.pi / 2)).congr_of_eventuallyEq ?_
    have : ∀ᶠ y in nhds (φ z), 3 * D.R / 4 < dist y (D.p i) := by
      apply (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds _)
      push Not at hd
      simp only [id]
      linarith
    filter_upwards [(phi_tendsto h).eventually this] with w hw
    exact alpha_far D i hw.le

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) :
    HasDerivAt (fun t : ℝ => f (z + t * v)) (fderiv ℝ f z v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
    simpa using this
  have h2 : HasFDerivAt f (fderiv ℝ f z) z := (hf.differentiableAt (by simp)).hasFDerivAt
  exact h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)

lemma hT_sq_lt (D : Atlas M) {j : ℕ} (hj : j < D.N) {y : M} (hy : dist y (D.p j) < D.R) :
    hT (D.e j y) ^ 2 < 2 := by
  have hR := D.R_pos
  have h1 : hT (D.e j y) = Real.cosh (dist y (D.p j)) := by
    rw [← D.e_isom j hj y (mem_ball.2 (by linarith)) (D.p j) (mem_ball_self (by linarith)),
      D.e_center j hj, cosh_I]
  have h2 := cosh_smono dist_nonneg hy
  have h3 := D.R_small
  have h4 := Real.one_le_cosh (dist y (D.p j))
  rw [h1]
  nlinarith

lemma loc_smooth (D : Atlas M) {j : ℕ} (hj : j < D.N) {φ : ℍ → M} {z : ℍ} {r : ℝ}
    (h : IsLocalParam φ z r) (hd : dist (φ z) (D.p j) < D.R) (k) :
    ContDiffAt ℝ ∞ (fun w : ℂ => D.loc j (φ (ofComplex w)) k) z := by
  have hR := D.R_pos
  obtain ⟨r', hr', hiso⟩ := chart_iso D hj h (by linarith)
  obtain ⟨sT, sA, sB⟩ := (psi_data (ψ := fun a => D.e j (φ a)) hr' hiso).1
  rcases k with k | ⟨i, k⟩
  · apply basic_smooth D hj sT sA sB
    · exact one_le_hT _
    · rw [ofComplex_apply]; exact hT_sq_lt D hj hd
  · exact corr_smooth D j i sT sA sB k

lemma loc_main (D : Atlas M) {j : ℕ} (hj : j < D.N) {φ : ℍ → M} {z : ℍ} {r : ℝ}
    (h : IsLocalParam φ z r) (hd : dist (φ z) (D.p j) < D.R) (v : ℂ) (da : ℕ → ℝ)
    (hda : ∀ i < D.N, HasDerivAt (fun t : ℝ => D.α i (φ (ofComplex (z + t * v)))) (da i) 0) :
    ∃ d : Fin 7 ⊕ (Fin D.N × Fin 4) → ℝ,
      (∀ k, HasDerivAt (fun t : ℝ => D.loc j (φ (ofComplex (z + t * v))) k) (d k) 0) ∧
      ∑ k, d k ^ 2 = ‖v‖ ^ 2 / z.im ^ 2
        - (7 + 4 * D.N) * D.s ^ 2 * ∑ i ∈ range (j + 1), da i ^ 2 := by
  have hR := D.R_pos
  obtain ⟨r', hr', hiso⟩ := chart_iso D hj h (by linarith)
  obtain ⟨T', A', B', dT, dA, dB, hG, hc⟩ := (psi_data (ψ := fun a => D.e j (φ a)) hr' hiso).2 v
  have z0 : ofComplex ((z : ℂ) + ((0 : ℝ) : ℂ) * v) = z := by simp [ofComplex_apply]
  have hev : ∀ᶠ t : ℝ in nhds 0, dist (φ (ofComplex (z + t * v))) (D.p j) < D.R := by
    have : ∀ᶠ y in nhds (φ z), dist y (D.p j) < D.R := isOpen_ball.mem_nhds (mem_ball.2 hd)
    exact ((phi_tendsto h).comp (line_tendsto z v)).eventually this
  obtain ⟨d1, hd1, s1⟩ := basic_deriv D hj dT dA dB (one_le_hT _)
    (by rw [z0]; exact hT_sq_lt D hj hd) (hyp _) (by simp only [z0]; exact hc)
  choose d2 hd2 s2 using fun i : ℕ => corr_deriv D j i dT dA dB
  simp only [z0] at s2
  have hX : ∀ i < D.N, (deriv (angle D.R) (hT (D.e j (φ z)) * D.vT j i
      - hA (D.e j (φ z)) * D.vA j i - hB (D.e j (φ z)) * D.vB j i) *
      (T' * D.vT j i - A' * D.vA j i - B' * D.vB j i)) ^ 2 =
      if i ≤ j then da i ^ 2 else 0 := by
    intro i hi
    by_cases hij : i ≤ j
    · rw [if_pos hij]
      by_cases hn : dist (D.p i) (D.p j) < 2 * D.R
      · have dX := ((dT.mul_const (D.vT j i)).sub (dA.mul_const (D.vA j i))).sub
          (dB.mul_const (D.vB j i))
        have hdiff : HasDerivAt (angle D.R) (deriv (angle D.R) (hT (D.e j (φ z)) * D.vT j i
            - hA (D.e j (φ z)) * D.vA j i - hB (D.e j (φ z)) * D.vB j i))
            (hT (D.e j (φ z)) * D.vT j i
            - hA (D.e j (φ z)) * D.vA j i - hB (D.e j (φ z)) * D.vB j i) :=
          ((angle_smooth D.R).differentiable (by simp) _).hasDerivAt
        have hcomp := hdiff.comp_of_eq (0 : ℝ) dX (by simp only [Pi.sub_apply, z0])
        have h3 : HasDerivAt (fun t : ℝ => D.α i (φ (ofComplex (z + t * v)))) _ 0 :=
          hcomp.congr_of_eventuallyEq (by
            filter_upwards [hev] with t ht
            exact alpha_rel D hj hij hn (by linarith))
        rw [(hda i hi).unique h3]
      · have h3 : HasDerivAt (fun t : ℝ => D.α i (φ (ofComplex (z + t * v)))) 0 0 :=
          (hasDerivAt_const (0 : ℝ) (Real.pi / 2)).congr_of_eventuallyEq (by
            filter_upwards [hev] with t ht
            exact alpha_rel' D hn ht)
        rw [(hda i hi).unique h3]
        simp [Atlas.vT, Atlas.vA, Atlas.vB, hn]
    · simp [Atlas.vT, Atlas.vA, Atlas.vB, hij]
  refine ⟨Sum.elim d1 fun q => d2 q.1 q.2, ?_, ?_⟩
  · rintro (k | ⟨i, k⟩)
    · exact hd1 k
    · exact hd2 i k
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [s1, Fin.sum_univ_eq_sum_range (fun i => ∑ k, d2 i k ^ 2) D.N]
    have e1 : ∑ i ∈ range D.N, ∑ k, d2 i k ^ 2 =
        ∑ i ∈ range D.N, (D.ε * (D.vT j i ^ 2 + D.vA j i ^ 2 + D.vB j i ^ 2)
          * (T' ^ 2 + A' ^ 2 + B' ^ 2)
        - (7 + 4 * D.N) * D.s ^ 2 * (if i ≤ j then da i ^ 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [s2 i, hX i (Finset.mem_range.1 hi)]
    rw [e1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_le_range hj, ← hG]
    show _ + (D.K j * _ - _) = _
    ring

/-- derivative of the product of sines -/
def dP (a a' : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => dP a a' n * Real.sin (a n) +
      (∏ i ∈ range n, Real.sin (a i)) * (Real.cos (a n) * a' n)

lemma dP_deriv {f : ℕ → ℝ → ℝ} {a' : ℕ → ℝ} {N : ℕ} (hf : ∀ i < N, HasDerivAt (f i) (a' i) 0) :
    ∀ n ≤ N, HasDerivAt (fun t => ∏ i ∈ range n, Real.sin (f i t))
      (dP (fun i => f i 0) a' n) 0 := by
  intro n
  induction n with
  | zero => intro _; simpa [dP] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | succ n ih =>
    intro hn
    have h1 := (ih (by omega)).mul (hf n (by omega)).sin
    simp only [Finset.prod_range_succ]
    exact h1

lemma telescope (a a' : ℕ → ℝ) (c G : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (c * (dP a a' j * Real.cos (a j) -
        (∏ i ∈ range j, Real.sin (a i)) * (Real.sin (a j) * a' j)) ^ 2 +
      ((∏ i ∈ range j, Real.sin (a i)) * Real.cos (a j)) ^ 2 *
        (G - c * ∑ i ∈ range (j + 1), a' i ^ 2)) +
      c * dP a a' n ^ 2 + (∏ i ∈ range n, Real.sin (a i)) ^ 2 *
        (G - c * ∑ i ∈ range n, a' i ^ 2) = G := by
  induction n with
  | zero => simp [dP]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_succ (fun i => a' i ^ 2)]
    simp only [dP]
    generalize ∏ i ∈ range n, Real.sin (a i) = P at ih ⊢
    generalize dP a a' n = Q at ih ⊢
    have hs := Real.sin_sq_add_cos_sq (a n)
    generalize ∑ i ∈ range n, a' i ^ 2 = S at ih ⊢
    generalize a' n = b at ih ⊢
    generalize Real.sin (a n) = s at hs ⊢
    generalize Real.cos (a n) = k at hs ⊢
    linear_combination ih + (c * Q ^ 2 + c * P ^ 2 * b ^ 2 + P ^ 2 * (G - c * (S + b ^ 2))) * hs

lemma weighted {ρ f : ℝ → ℝ} {ρ' f' s : ℝ} (hs : s ≠ 0) (hρ : HasDerivAt ρ ρ' 0)
    (hf : HasDerivAt f f' 0) :
    ∃ d : Fin 2 → ℝ, (∀ c : Fin 2, HasDerivAt (fun t => s * ρ t *
      (if c = 0 then Real.cos (f t / s) else Real.sin (f t / s))) (d c) 0) ∧
      ∑ c, d c ^ 2 = s ^ 2 * ρ' ^ 2 + ρ 0 ^ 2 * f' ^ 2 := by
  have h1 := (hρ.const_mul s).mul (hf.div_const s).cos
  have h2 := (hρ.const_mul s).mul (hf.div_const s).sin
  refine ⟨![s * ρ' * Real.cos (f 0 / s) + s * ρ 0 * (-Real.sin (f 0 / s) * (f' / s)),
    s * ρ' * Real.sin (f 0 / s) + s * ρ 0 * (Real.cos (f 0 / s) * (f' / s))], ?_, ?_⟩
  · intro c
    fin_cases c
    · exact h1
    · exact h2
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsc := Real.sin_sq_add_cos_sq (f 0 / s)
    generalize Real.sin (f 0 / s) = S at hsc ⊢
    generalize Real.cos (f 0 / s) = C at hsc ⊢
    field_simp
    linear_combination (s ^ 2 * ρ' ^ 2 + ρ 0 ^ 2 * f' ^ 2) * hsc

lemma rho_far (D : Atlas M) (j : ℕ) {y : M} (hy : 3 * D.R / 4 ≤ dist y (D.p j)) :
    D.ρ j y = 0 := by
  unfold Atlas.ρ
  rw [alpha_far D j hy, Real.cos_pi_div_two, mul_zero]

lemma rho_far_ev (D : Atlas M) (j : ℕ) {φ : ℍ → M} {z : ℍ} {r : ℝ}
    (h : IsLocalParam φ z r) (hd : ¬ dist (φ z) (D.p j) < D.R) :
    ∀ᶠ w : ℂ in nhds (z : ℂ), D.ρ j (φ (ofComplex w)) = 0 := by
  have hR := D.R_pos
  have : ∀ᶠ y in nhds (φ z), 3 * D.R / 4 < dist y (D.p j) := by
    apply (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds _)
    push Not at hd
    simp only [id]
    linarith
  filter_upwards [(phi_tendsto h).eventually this] with w hw
  exact rho_far D j hw.le

lemma rho_smooth (D : Atlas M) {j : ℕ} (hj : j < D.N) {φ : ℍ → M} {z : ℍ} {r : ℝ}
    (h : IsLocalParam φ z r) : ContDiffAt ℝ ∞ (fun w : ℂ => D.ρ j (φ (ofComplex w))) z := by
  unfold Atlas.ρ
  apply ContDiffAt.mul
  · apply contDiffAt_prod
    intro i hi
    exact (alpha_smooth D ((Finset.mem_range.1 hi).trans hj) h).sin
  · exact (alpha_smooth D hj h).cos

lemma emb_smooth (D : Atlas M) {φ : ℍ → M} {z : ℍ} {r : ℝ} (h : IsLocalParam φ z r) :
    ContDiffAt ℝ ∞ (fun w : ℂ => D.embedding (φ (ofComplex w))) z := by
  rw [contDiffAt_euclidean]
  rintro ⟨j, k, c⟩
  show ContDiffAt ℝ ∞ (fun w : ℂ => D.s * D.ρ j (φ (ofComplex w)) *
    (if c = 0 then Real.cos (D.loc j (φ (ofComplex w)) k / D.s)
      else Real.sin (D.loc j (φ (ofComplex w)) k / D.s))) z
  by_cases hd : dist (φ z) (D.p j) < D.R
  · apply (contDiffAt_const.mul (rho_smooth D j.2 h)).mul
    have hl := (loc_smooth D j.2 h hd k).div_const D.s
    by_cases hc : c = 0
    · simp only [hc, if_true]; exact hl.cos
    · simp only [hc, if_false]; exact hl.sin
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [rho_far_ev D j h hd] with w hw
    rw [hw]; ring

lemma emb_isom (D : Atlas M) {φ : ℍ → M} {z : ℍ} {r : ℝ} (h : IsLocalParam φ z r) (v : ℂ) :
    ‖fderiv ℝ (fun w : ℂ => D.embedding (φ (ofComplex w))) (z : ℂ) v‖ = ‖v‖ / z.im := by
  have hF := line_deriv (emb_smooth D h) v
  set F' := fderiv ℝ (fun w : ℂ => D.embedding (φ (ofComplex w))) (z : ℂ) v with hF'
  have hco : ∀ q : D.Index, HasDerivAt
      (fun t : ℝ => D.embedding (φ (ofComplex (z + t * v))) q) (F' q) 0 := fun q =>
    (EuclideanSpace.proj q : EuclideanSpace ℝ D.Index →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hF
  set γ : ℝ → M := fun t => φ (ofComplex (z + t * v)) with hγ
  have γ0 : γ 0 = φ z := by simp [hγ, ofComplex_apply]
  have hs := D.s_pos
  set da : ℕ → ℝ := fun i => fderiv ℝ (fun w : ℂ => D.α i (φ (ofComplex w))) (z : ℂ) v with hda0
  have hda : ∀ i < D.N, HasDerivAt (fun t : ℝ => D.α i (γ t)) (da i) 0 := fun i hi =>
    line_deriv (alpha_smooth D hi h) v
  set a : ℕ → ℝ := fun i => D.α i (γ 0) with ha
  set G := ‖v‖ ^ 2 / z.im ^ 2 with hG
  set m : ℝ := (7 + 4 * D.N) * D.s ^ 2 with hm
  have hPd := dP_deriv (f := fun i t => D.α i (γ t)) hda
  have hρ : ∀ j < D.N, HasDerivAt (fun t : ℝ => D.ρ j (γ t)) (dP a da j * Real.cos (a j) -
        (∏ i ∈ range j, Real.sin (a i)) * (Real.sin (a j) * da j)) 0 := by
    intro j hj
    have := (hPd j hj.le).mul (hda j hj).cos
    convert! this using 1
    ring
  -- contribution of one disc
  have hdisc : ∀ j : Fin D.N, ∑ q : (Fin 7 ⊕ (Fin D.N × Fin 4)) × Fin 2, F' (j, q) ^ 2 =
      m * (dP a da j * Real.cos (a j) -
        (∏ i ∈ range j, Real.sin (a i)) * (Real.sin (a j) * da j)) ^ 2 +
      ((∏ i ∈ range j, Real.sin (a i)) * Real.cos (a j)) ^ 2 *
        (G - m * ∑ i ∈ range (j + 1), da i ^ 2) := by
    intro j
    have hρj := hρ j j.2
    have hρ0 : (∏ i ∈ range (j : ℕ), Real.sin (a i)) * Real.cos (a j) = D.ρ j (γ 0) := rfl
    rw [hρ0]
    by_cases hd : dist (φ z) (D.p j) < D.R
    · obtain ⟨d, hd1, hd2⟩ := loc_main D j.2 h hd v da hda
      choose e he1 he2 using fun k => weighted hs.ne' hρj (hd1 k)
      have hval : ∀ k c, F' (j, k, c) = e k c := by
        intro k c
        exact (hco (j, k, c)).unique (he1 k c)
      rw [Fintype.sum_prod_type]
      simp only [hval, he2]
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hd2, Finset.card_univ]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [hm]
      ring
    · have hz := (line_tendsto z v).eventually (rho_far_ev D j h hd)
      have h1 : HasDerivAt (fun t : ℝ => D.ρ j (γ t)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz
      rw [hρj.unique h1]
      have h2 : D.ρ j (γ 0) = 0 := hz.self_of_nhds
      rw [h2]
      have h3 : ∀ q, F' (j, q) = 0 := by
        rintro ⟨k, c⟩
        refine (hco (j, k, c)).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [hz] with t ht
        show D.s * D.ρ j (φ (ofComplex (z + t * v))) * _ = 0
        rw [ht]; ring
      simp [h3]
  -- the total product of sines vanishes identically
  have hzero : ∀ y : M, ∏ i ∈ range D.N, Real.sin (D.α i y) = 0 := by
    intro y
    obtain ⟨j, hj, hy⟩ := D.cover y
    apply Finset.prod_eq_zero (Finset.mem_range.2 hj)
    rw [alpha_zero D j hy.le, Real.sin_zero]
  have hPN : dP a da D.N = 0 := by
    have h1 := hPd D.N le_rfl
    simp only [hzero] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have htel := telescope a da m G D.N
  rw [hPN, show ∏ i ∈ range D.N, Real.sin (a i) = 0 from hzero _] at htel
  have hnorm : ‖F'‖ ^ 2 = G := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl fun j _ => hdisc j]
    rw [Fin.sum_univ_eq_sum_range (fun j => m * (dP a da j * Real.cos (a j) -
        (∏ i ∈ range j, Real.sin (a i)) * (Real.sin (a j) * da j)) ^ 2 +
      ((∏ i ∈ range j, Real.sin (a i)) * Real.cos (a j)) ^ 2 *
        (G - m * ∑ i ∈ range (j + 1), da i ^ 2)) D.N]
    linarith
  have hy := z.im_pos
  rw [← abs_of_nonneg (norm_nonneg F'), ← abs_of_nonneg (div_nonneg (norm_nonneg v) hy.le),
    ← sq_eq_sq_iff_abs_eq_abs, hnorm, hG, div_pow]

lemma emb_inj (D : Atlas M) : Function.Injective D.embedding := by
  intro x y hxy
  have hR := D.R_pos
  have hs := D.s_pos
  have hco : ∀ (j : Fin D.N) k c, D.embedding x (j, k, c) = D.embedding y (j, k, c) := by
    intro j k c; rw [hxy]
  -- pick a disc whose weight at `x` does not vanish
  have hsum : ∀ u : M, ∃ j < D.N, D.ρ j u ≠ 0 := by
    intro u
    by_contra hcon
    push Not at hcon
    have h1 := telescope (fun i => D.α i u) (fun _ => 0) 0 1 D.N
    obtain ⟨j, hj, hy⟩ := D.cover u
    have h2 : ∏ i ∈ range D.N, Real.sin (D.α i u) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.2 hj)
      rw [alpha_zero D j hy.le, Real.sin_zero]
    rw [h2, Finset.sum_eq_zero] at h1
    · norm_num at h1
    · intro j hj
      have := hcon j (Finset.mem_range.1 hj)
      unfold Atlas.ρ at this
      rw [this]; ring
  obtain ⟨j, hj, hjx⟩ := hsum x
  have hcs : ∀ k, D.ρ j x * Real.cos (D.loc j x k / D.s) = D.ρ j y * Real.cos (D.loc j y k / D.s) ∧
      D.ρ j x * Real.sin (D.loc j x k / D.s) = D.ρ j y * Real.sin (D.loc j y k / D.s) := by
    intro k
    have h0 : D.s * D.ρ j x * Real.cos (D.loc j x k / D.s) =
        D.s * D.ρ j y * Real.cos (D.loc j y k / D.s) := hco ⟨j, hj⟩ k 0
    have h1 : D.s * D.ρ j x * Real.sin (D.loc j x k / D.s) =
        D.s * D.ρ j y * Real.sin (D.loc j y k / D.s) := hco ⟨j, hj⟩ k 1
    rw [mul_assoc, mul_assoc] at h0 h1
    exact ⟨mul_left_cancel₀ hs.ne' h0, mul_left_cancel₀ hs.ne' h1⟩
  -- the values of the third and fourth functions
  have hk : ∀ k : Fin 7, (∀ u : M, |D.loc j u (Sum.inl k) / D.s| < 1) →
      D.loc j x (Sum.inl k) = D.loc j y (Sum.inl k) ∧ D.ρ j x = D.ρ j y := by
    intro k hb
    obtain ⟨c1, s1⟩ := hcs (Sum.inl k)
    have bx := abs_lt.1 (hb x)
    have bY := abs_lt.1 (hb y)
    set X := D.loc j x (Sum.inl k) / D.s with hX
    set Y := D.loc j y (Sum.inl k) / D.s with hY
    have hpi := Real.pi_gt_three
    have cX : 0 < Real.cos X := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have cY : 0 < Real.cos Y := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin : Real.sin (X - Y) = 0 := by
      have : D.ρ j x * Real.sin (X - Y) = 0 := by
        rw [Real.sin_sub]
        have hy0 : D.ρ j y ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at c1
          exact (mul_ne_zero hjx cX.ne') c1
        have : D.ρ j y * (D.ρ j x * (Real.sin X * Real.cos Y - Real.cos X * Real.sin Y)) = 0 := by
          linear_combination (D.ρ j y * Real.cos Y) * s1 - (D.ρ j y * Real.sin Y) * c1
        exact (mul_eq_zero.1 this).resolve_left hy0
      exact (mul_eq_zero.1 this).resolve_left hjx
    have hXY : X - Y = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hsin
    have hXY' : X = Y := by linarith
    constructor
    · rw [hX, hY] at hXY'
      exact (div_left_inj' hs.ne').1 hXY'
    · rw [hXY'] at c1
      exact mul_right_cancel₀ cY.ne' c1
  have hbound : ∀ z : ℍ, |hA z / hT z| < 1 ∧ |hB z / hT z| < 1 := by
    intro z
    have h1 := one_le_hT z
    have h2 := hyp z
    constructor <;> rw [abs_div, abs_of_pos (show 0 < hT z by linarith),
      div_lt_one (by linarith)] <;> apply abs_lt_of_sq_lt_sq _ (by linarith) <;> nlinarith
  obtain ⟨q1, hρ⟩ := hk 2 (by
    intro u
    show |D.s * (hA (D.e j u) / hT (D.e j u)) / D.s| < 1
    rw [mul_div_cancel_left₀ _ hs.ne']; exact (hbound _).1)
  obtain ⟨q2, -⟩ := hk 3 (by
    intro u
    show |D.s * (hB (D.e j u) / hT (D.e j u)) / D.s| < 1
    rw [mul_div_cancel_left₀ _ hs.ne']; exact (hbound _).2)
  have r1 : hA (D.e j x) / hT (D.e j x) = hA (D.e j y) / hT (D.e j y) :=
    mul_left_cancel₀ hs.ne' q1
  have r2 : hB (D.e j x) / hT (D.e j x) = hB (D.e j y) / hT (D.e j y) :=
    mul_left_cancel₀ hs.ne' q2
  have ball_of : ∀ u, D.ρ j u ≠ 0 → u ∈ ball (D.p j) (2 * D.R) := by
    intro u hu
    rw [mem_ball]
    by_contra hcon
    exact hu (rho_far D j (by linarith))
  have hx := ball_of x hjx
  have hy := ball_of y (hρ ▸ hjx)
  have he : D.e j x = D.e j y := by
    have t1 := one_le_hT (D.e j x)
    have t2 := one_le_hT (D.e j y)
    have h1 := hyp (D.e j x)
    have h2 := hyp (D.e j y)
    have a1 := div_mul_cancel₀ (hA (D.e j x)) (show hT (D.e j x) ≠ 0 by linarith)
    have a2 := div_mul_cancel₀ (hA (D.e j y)) (show hT (D.e j y) ≠ 0 by linarith)
    have b1 := div_mul_cancel₀ (hB (D.e j x)) (show hT (D.e j x) ≠ 0 by linarith)
    have b2 := div_mul_cancel₀ (hB (D.e j y)) (show hT (D.e j y) ≠ 0 by linarith)
    rw [r1] at a1
    rw [r2] at b1
    generalize hA (D.e j y) / hT (D.e j y) = P at a1 a2
    generalize hB (D.e j y) / hT (D.e j y) = Q at b1 b2
    have k1 : hT (D.e j x) ^ 2 * (1 - P ^ 2 - Q ^ 2) = 1 := by
      rw [← a1, ← b1] at h1; linarith
    have k2 : hT (D.e j y) ^ 2 * (1 - P ^ 2 - Q ^ 2) = 1 := by
      rw [← a2, ← b2] at h2; linarith
    have k3 : hT (D.e j x) ^ 2 = hT (D.e j y) ^ 2 := by
      linear_combination (-hT (D.e j x) ^ 2) * k2 + hT (D.e j y) ^ 2 * k1
    have k4 : hT (D.e j x) = hT (D.e j y) :=
      (sq_eq_sq₀ (by linarith) (by linarith)).1 k3
    exact h_inj k4 (by rw [← a1, ← a2, k4]) (by rw [← b1, ← b2, k4])
  have := D.e_isom j hj x hx y hy
  rw [he, dist_self] at this
  exact dist_eq_zero.1 this.symm

lemma emb_embedding [CompactSpace M] (hK : HasCurvatureNegOne M) (D : Atlas M) :
    IsSmoothIsometricEmbedding D.embedding := by
  refine ⟨?_, fun φ z r h => ⟨emb_smooth D h, emb_isom D h⟩⟩
  have hc : Continuous D.embedding := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨φ, z, r, rfl, h⟩ := hK x
    have h1 : ContinuousAt (fun w : ℂ => D.embedding (φ (ofComplex w))) (z : ℂ) :=
      (emb_smooth D h).continuousAt
    have h2 : ContinuousAt (fun w : ℍ => D.embedding (φ w)) z := by
      have h3 := h1.comp (f := fun w : ℍ => (w : ℂ))
        (UpperHalfPlane.isEmbedding_coe.continuous.continuousAt (x := z))
      refine h3.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [Function.comp, ofComplex_apply]
    rw [Metric.continuousAt_iff] at h2 ⊢
    intro ε hε
    obtain ⟨δ, hδ, hh⟩ := h2 ε hε
    refine ⟨min δ r, lt_min hδ h.1, fun {y} hy => ?_⟩
    have hy2 : y ∈ φ '' ball z r := by
      rw [h.2.2]; exact mem_ball.2 (hy.trans_le (min_le_right _ _))
    obtain ⟨w, hw, rfl⟩ := hy2
    apply hh
    rw [h.2.1 w hw z (mem_ball_self h.1)] at hy
    exact hy.trans_le (min_le_left _ _)
  exact (hc.isClosedEmbedding (emb_inj D)).isEmbedding

lemma deriv_angle_bdd {R : ℝ} (hR : 0 < R) : ∃ C, ∀ t, |deriv (angle R) t| ≤ C := by
  have hd : ContDiff ℝ ∞ (deriv (angle R)) := (contDiff_infty_iff_deriv.1 (angle_smooth R)).2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := Real.cosh (R / 2)) (b := Real.cosh (3 * R / 4))
    ).exists_bound_of_continuousOn hd.continuous.continuousOn
  have h12 : Real.cosh (R / 2) < Real.cosh (3 * R / 4) :=
    cosh_smono (by linarith) (by linarith)
  refine ⟨max C 0, fun t => ?_⟩
  by_cases h1 : t < Real.cosh (R / 2)
  · have : angle R =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h1] with u hu
      unfold angle
      rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith [Set.mem_Iio.1 hu]
    rw [this.deriv_eq]; simp
  · by_cases h2 : Real.cosh (3 * R / 4) < t
    · have : angle R =ᶠ[nhds t] fun _ => Real.pi / 2 := by
        filter_upwards [Ioi_mem_nhds h2] with u hu
        unfold angle
        rw [Real.smoothTransition.one_of_one_le, mul_one]
        rw [one_le_div (by linarith)]
        linarith [Set.mem_Ioi.1 hu]
      rw [this.deriv_eq]; simp
    · push Not at h1 h2
      exact (hC t ⟨h1, h2⟩).trans (le_max_left _ _)

lemma exists_chart {φ : ℍ → M} {z : ℍ} {r : ℝ} (h : IsLocalParam φ z r) {x : M} {ρ : ℝ}
    (hx : ball x ρ ⊆ ball (φ z) r) :
    ∃ e : M → ℍ, e x = I ∧ ∀ a ∈ ball x ρ, ∀ b ∈ ball x ρ, dist (e a) (e b) = dist a b := by
  have hinv : ∀ a ∈ ball x ρ, ∃ w ∈ ball z r, φ w = a := by
    intro a ha
    have := hx ha
    rw [← h.2.2] at this
    exact this
  classical
  let f : M → ℍ := fun a => if ha : a ∈ ball x ρ then (hinv a ha).choose else I
  have hf : ∀ a ∈ ball x ρ, f a ∈ ball z r ∧ φ (f a) = a := by
    intro a ha
    simp only [f, dif_pos ha]
    exact (hinv a ha).choose_spec
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin 2) ℝ) (f x) I
  refine ⟨fun a => g • f a, hg, fun a ha b hb => ?_⟩
  rw [dist_smul, ← h.2.1 _ (hf a ha).1 _ (hf b hb).1, (hf a ha).2, (hf b hb).2]

lemma exists_atlas [CompactSpace M] [Nonempty M] (hK : HasCurvatureNegOne M) :
    Nonempty (Atlas M) := by
  choose φ z r hz h using hK
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set M))
    (c := fun x : M => ball x (r x)) isCompact_univ (fun _ => isOpen_ball)
    (fun x _ => Set.mem_iUnion.2 ⟨x, mem_ball_self (h x).1⟩)
  obtain ⟨R, hR, hRδ, hRc⟩ : ∃ R > 0, 2 * R ≤ δ ∧ Real.cosh R ^ 2 ≤ 2 := by
    have hc : ContinuousAt (fun x : ℝ => Real.cosh x ^ 2) 0 := by fun_prop
    have h1 : ∀ᶠ x in nhds (0 : ℝ), Real.cosh x ^ 2 < 2 :=
      hc.eventually (gt_mem_nhds (by simp))
    obtain ⟨η, hη, hh⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (δ / 2) (η / 2), by positivity, ?_, ?_⟩
    · linarith [min_le_left (δ / 2) (η / 2)]
    · apply (hh _).le
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith [min_le_right (δ / 2) (η / 2)]
  have hch : ∀ x : M, ∃ e : M → ℍ, e x = I ∧
      ∀ a ∈ ball x (2 * R), ∀ b ∈ ball x (2 * R), dist (e a) (e b) = dist a b := by
    intro x
    obtain ⟨y, hy⟩ := hleb x (Set.mem_univ _)
    apply exists_chart (h y)
    rw [hz y]
    exact (ball_subset_ball hRδ).trans hy
  choose e he1 he2 using hch
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_finite_subcover_image (b := (Set.univ : Set M))
    (c := fun x : M => ball x (R / 2)) (fun _ _ => isOpen_ball)
    (fun x _ => Set.mem_biUnion (Set.mem_univ x) (mem_ball_self (by linarith)))
  obtain ⟨htf, hcov⟩ := ht
  obtain ⟨N, p, hp⟩ : ∃ (N : ℕ) (p : ℕ → M), ∀ x ∈ t, ∃ j < N, p j = x := by
    classical
    let l := htf.toFinset.toList
    refine ⟨l.length, fun j => l.getD j (Classical.arbitrary M), fun x hx => ?_⟩
    have hxl : x ∈ l := by simpa [l] using hx
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxl
    exact ⟨j, hj, by simp [List.getD_eq_getElem?_getD, hj, hjx]⟩
  let S : ℕ → ℝ := fun j => ∑ i ∈ range (j + 1),
    (if dist (p i) (p j) < 2 * R then
      hT (e (p j) (p i)) ^ 2 + hA (e (p j) (p i)) ^ 2 + hB (e (p j) (p i)) ^ 2 else 0)
  have hS : ∀ j, 0 ≤ S j := fun j => Finset.sum_nonneg fun i _ => by
    split_ifs <;> positivity
  let Stot : ℝ := ∑ j ∈ range N, S j
  have hStot : 0 ≤ Stot := Finset.sum_nonneg fun j _ => hS j
  obtain ⟨C, hC⟩ := deriv_angle_bdd hR
  let ε : ℝ := 1 / (16 * (Stot + 1))
  have hε : 0 < ε := by positivity
  let q : ℝ := min (1 / 2) (ε / ((7 + 4 * N) * (C ^ 2 + 1)))
  have hq : 0 < q := by
    apply lt_min (by norm_num)
    positivity
  exact ⟨{
    N := N, p := p, e := fun j => e (p j), R := R, ε := ε, s := Real.sqrt q
    R_pos := hR
    R_small := hRc
    e_center := fun j _ => he1 (p j)
    e_isom := fun j _ => he2 (p j)
    cover := by
      intro x
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ x))
      obtain ⟨j, hj, rfl⟩ := hp y hy
      exact ⟨j, hj, hxy⟩
    ε_pos := hε
    ε_small := by
      intro j hj
      show ε * S j ≤ 1 / 16
      have h1 : S j ≤ Stot :=
        Finset.single_le_sum (f := S) (fun i _ => hS i) (Finset.mem_range.2 hj)
      show 1 / (16 * (Stot + 1)) * S j ≤ 1 / 16
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    s_pos := Real.sqrt_pos.2 hq
    s_small := by rw [Real.sq_sqrt hq.le]; exact min_le_left _ _
    s_deriv := by
      intro t
      rw [Real.sq_sqrt hq.le]
      have h1 : q ≤ ε / ((7 + 4 * N) * (C ^ 2 + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : deriv (angle R) t ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2
      have h3 : 0 < (7 + 4 * (N : ℝ)) * q := by positivity
      nlinarith }⟩

/-- The general statement: every nonempty compact surface of constant curvature `-1` has an atlas,
and for every atlas the explicit map is a smooth isometric embedding into a finite dimensional
Euclidean space. -/
private lemma every_surface (M : Type*) [MetricSpace M] [CompactSpace M] [Nonempty M]
    (hK : HasCurvatureNegOne M) :
    Nonempty (Atlas M) ∧ ∀ D : Atlas M, IsSmoothIsometricEmbedding D.embedding :=
  ⟨exists_atlas hK, emb_embedding hK⟩

/-! ### Numerical bounds for the cutoff -/

lemma glue_deriv (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  have := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  simpa using this

lemma glue_deriv_le (x : ℝ) :
    0 ≤ x⁻¹ ^ 2 * expNegInvGlue x ∧ x⁻¹ ^ 2 * expNegInvGlue x ≤ 4 * Real.exp (-2) := by
  refine ⟨mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg x), ?_⟩
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h, mul_zero]; positivity
  · have h0 : 0 < x⁻¹ := inv_pos.2 h
    have h1 : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 h]
    rw [h1]
    generalize x⁻¹ = u at *
    have h2 : u / 2 ≤ Real.exp (u / 2 - 1) := by
      have := Real.add_one_le_exp (u / 2 - 1); linarith
    have h3 : (u / 2) ^ 2 ≤ Real.exp (u / 2 - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h4 : Real.exp (u / 2 - 1) ^ 2 = Real.exp (u - 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h5 : Real.exp (u - 2) * Real.exp (-u) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4] at h3
    have h6 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-u)).le
    rw [h5] at h6
    linarith

lemma glue_sum (x : ℝ) : Real.exp (-2) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  have key : ∀ y : ℝ, 1 / 2 ≤ y → Real.exp (-2) ≤ expNegInvGlue y := by
    intro y hy
    have h1 : expNegInvGlue (1 / 2) = Real.exp (-2) := by
      unfold expNegInvGlue
      rw [if_neg (by norm_num)]; norm_num
    rw [← h1]
    exact expNegInvGlue.monotone hy
  rcases le_total (1 / 2) x with h | h
  · linarith [key x h, expNegInvGlue.nonneg (1 - x)]
  · linarith [key (1 - x) (by linarith), expNegInvGlue.nonneg x]

/-- The derivative of the smooth step is at most `8`. -/
lemma step_deriv (x : ℝ) : ∃ c, HasDerivAt Real.smoothTransition c x ∧ |c| ≤ 8 := by
  have d1 := glue_deriv x
  have d2 : HasDerivAt (fun x => expNegInvGlue (1 - x))
      (-((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x))) x := by
    refine ((glue_deriv (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
    ring
  have hp := Real.smoothTransition.pos_denom x
  have d3 := d1.div (d1.add d2) hp.ne'
  refine ⟨_, d3, ?_⟩
  obtain ⟨a1, a2⟩ := glue_deriv_le x
  obtain ⟨b1, b2⟩ := glue_deriv_le (1 - x)
  have hs := glue_sum x
  have g1 := expNegInvGlue.nonneg x
  have g2 := expNegInvGlue.nonneg (1 - x)
  have he := Real.exp_pos (-2)
  simp only [Pi.add_apply]
  generalize x⁻¹ ^ 2 * expNegInvGlue x = a at *
  generalize (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) = b at *
  generalize expNegInvGlue x = g at *
  generalize expNegInvGlue (1 - x) = k at *
  generalize Real.exp (-2) = m at *
  have e : a * (g + k) - g * (a + -b) = a * k + g * b := by ring
  rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have k1 : a * k ≤ 4 * m * (g + k) := mul_le_mul a2 (by linarith) g2 (by positivity)
  have k2 : g * b ≤ (g + k) * (4 * m) := mul_le_mul (by linarith) b2 b1 (by positivity)
  have k3 : (g + k) * m ≤ (g + k) * (g + k) := mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

lemma cosh_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b ^ 2 - a ^ 2) / 2 ≤ Real.cosh b - Real.cosh a := by
  have e1 : Real.cosh b = Real.cosh ((b + a) / 2 + (b - a) / 2) := by congr 1; ring
  have e2 : Real.cosh a = Real.cosh ((b + a) / 2 - (b - a) / 2) := by congr 1; ring
  rw [e1, e2, Real.cosh_add, Real.cosh_sub]
  have h1 : (b + a) / 2 ≤ Real.sinh ((b + a) / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h2 : (b - a) / 2 ≤ Real.sinh ((b - a) / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h3 := mul_le_mul h1 h2 (by linarith) (by linarith)
  nlinarith

/-- An upper bound for `cosh`. -/
lemma cosh_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) : Real.cosh a ≤ 1 + a ^ 2 := by
  have h := Real.cosh_le_exp_half_sq a
  have h2 := Real.exp_bound_div_one_sub_of_interval (x := a ^ 2 / 2) (by positivity) (by nlinarith)
  refine h.trans (h2.trans ?_)
  rw [div_le_iff₀ (by nlinarith)]
  have h3 : a ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 h3)]

/-- The derivative of the angle profile for `R = 1/64`. -/
lemma angle_deriv_le (t : ℝ) : |deriv (angle (1 / 64)) t| ≤ 400000 := by
  set c0 := Real.cosh (1 / 64 / 2) with hc0
  set c1 := Real.cosh (3 * (1 / 64) / 4) with hc1
  have hd : (5 : ℝ) / 131072 ≤ c1 - c0 := by
    have := cosh_diff (a := 1 / 64 / 2) (b := 3 * (1 / 64) / 4) (by norm_num) (by norm_num)
    rw [← hc0, ← hc1] at this
    norm_num at this ⊢
    linarith
  obtain ⟨c, h1, h2⟩ := step_deriv ((t - c0) / (c1 - c0))
  have h3 : HasDerivAt (fun t => (t - c0) / (c1 - c0)) (1 / (c1 - c0)) t :=
    ((hasDerivAt_id t).sub_const c0).div_const _
  have h4 : HasDerivAt (angle (1 / 64)) (Real.pi / 2 * (c * (1 / (c1 - c0)))) t :=
    (h1.comp t h3).const_mul _
  rw [h4.deriv]
  have hpos : 0 < c1 - c0 := by linarith [show (0 : ℝ) < 5 / 131072 by norm_num]
  have h5 : 1 / (c1 - c0) ≤ 131072 / 5 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
    abs_of_pos (by positivity : 0 < 1 / (c1 - c0))]
  calc Real.pi / 2 * (|c| * (1 / (c1 - c0))) ≤ 3.15 / 2 * (8 * (131072 / 5)) := by gcongr
    _ ≤ 400000 := by norm_num

/-! ### The explicit surface

* `Form.refl`, `refl_facts`: geodesics as linear forms in hyperboloid coordinates, and reflections.
* `pick`: every point of the hexagon has an explicit pair of adjacent (perpendicular) sides such that
  all other sides are at distance at least `6/16` from it.
* `Sheets`: a space with a map `p` to the hexagon and two functions `Y`, `Z` whose signs number the
  four copies. `Sheets.δ` is the hyperbolic distance after unfolding.
* `Sheets.unfold_isom`: on every disc of radius `1/16` the explicit unfolding is an isometry.
* `Sheets.chart_onto`: small discs are mapped onto hyperbolic discs.
* `metrize`: cutting `δ` off at `1/16` gives a metric with the same topology and curvature `-1`. -/

lemma hT_pos (z : ℍ) : 0 < hT z := by
  have := z.im_pos
  unfold hT
  positivity

lemma ofHyperboloid_facts {T A B : ℝ} (hT0 : 0 < T) (h : T ^ 2 = 1 + A ^ 2 + B ^ 2) :
    hT (ofHyperboloid T A B) = T ∧ hA (ofHyperboloid T A B) = A ∧ hB (ofHyperboloid T A B) = B := by
  have h1 : 0 < T - A := by
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg B]
  have h2 : 0 < (⟨B / (T - A), 1 / (T - A)⟩ : ℂ).im := by
    show 0 < 1 / (T - A)
    positivity
  unfold ofHyperboloid
  rw [ofComplex_apply_of_im_pos h2]
  have hre : (⟨⟨B / (T - A), 1 / (T - A)⟩, h2⟩ : ℍ).re = B / (T - A) := rfl
  have him : (⟨⟨B / (T - A), 1 / (T - A)⟩, h2⟩ : ℍ).im = 1 / (T - A) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [hT, hre, him]
    field_simp
    nlinarith
  · simp only [hA, hre, him]
    field_simp
    nlinarith
  · simp only [hB, hre, him]
    field_simp

lemma toI_facts (w z : ℍ) :
    (toI w z).re = (z.re - w.re) / w.im ∧ (toI w z).im = z.im / w.im := by
  have h2 : 0 < (⟨(z.re - w.re) / w.im, z.im / w.im⟩ : ℂ).im := div_pos z.im_pos w.im_pos
  unfold toI
  rw [ofComplex_apply_of_im_pos h2]
  exact ⟨rfl, rfl⟩

lemma toI_self (w : ℍ) : toI w w = I := by
  obtain ⟨h1, h2⟩ := toI_facts w w
  have := w.im_pos.ne'
  apply UpperHalfPlane.ext
  apply Complex.ext
  · show (toI w w).re = _
    rw [h1]; simp
  · show (toI w w).im = _
    rw [h2]; simp [this]

lemma toI_dist (w a b : ℍ) : dist (toI w a) (toI w b) = dist a b := by
  obtain ⟨a1, a2⟩ := toI_facts w a
  obtain ⟨b1, b2⟩ := toI_facts w b
  have hw := w.im_pos.ne'
  have ha := a.im_pos.ne'
  have hb := b.im_pos.ne'
  apply Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
  rw [cosh_eq, cosh_eq]
  unfold hT hA hB
  rw [a1, a2, b1, b2]
  field_simp
  ring

/-- orthogonality of two geodesics -/
def perp (n m : Form) : Prop := n.a * m.a + n.b * m.b - n.t * m.t = 0

/-- the properties of the reflection in the geodesic `n = 0` -/
lemma refl_facts (n : Form) (hn : 0 < n.N) :
    (∀ w, n.refl (n.refl w) = w) ∧ (∀ w, n.val (n.refl w) = - n.val w) ∧
      (∀ m : Form, perp n m → ∀ w, m.val (n.refl w) = m.val w) ∧
      (∀ z w, dist (n.refl z) (n.refl w) = dist z w) ∧
      ∀ z w, Real.cosh (dist z (n.refl w)) =
        Real.cosh (dist z w) + 2 / n.N * (n.val z * n.val w) := by
  have key : ∀ w : ℍ, hT (n.refl w) = hT w + 2 * n.val w / n.N * n.t ∧
      hA (n.refl w) = hA w - 2 * n.val w / n.N * n.a ∧
      hB (n.refl w) = hB w - 2 * n.val w / n.N * n.b := by
    intro w
    unfold Form.refl
    have h1 := hyp w
    have h0 := hT_pos w
    obtain ⟨c, hc⟩ : ∃ c, c = 2 * n.val w / n.N := ⟨_, rfl⟩
    have hc' : c * n.N = 2 * n.val w := by rw [hc]; field_simp
    rw [← hc]
    have h2 : (hT w + c * n.t) ^ 2 = 1 + (hA w - c * n.a) ^ 2 + (hB w - c * n.b) ^ 2 := by
      unfold Form.val Form.N at hc'
      linear_combination h1 - c * hc'
    apply ofHyperboloid_facts _ h2
    have h3 : hT w * (hT w + c * n.t) - hA w * (hA w - c * n.a) - hB w * (hB w - c * n.b) =
        1 + c ^ 2 * n.N / 2 := by
      have : c ^ 2 * n.N = c * (2 * n.val w) := by rw [← hc']; ring
      rw [this]
      unfold Form.val
      linear_combination h1
    have h4 : 0 ≤ c ^ 2 * n.N / 2 := by positivity
    generalize hT w + c * n.t = T' at h2 h3 ⊢
    generalize hA w - c * n.a = A' at h2 h3 ⊢
    generalize hB w - c * n.b = B' at h2 h3 ⊢
    by_contra hcon
    push Not at hcon
    have h5 : hT w * -T' < -(hA w * A' + hB w * B') := by linarith
    have h6 : (hT w * -T') ^ 2 < (-(hA w * A' + hB w * B')) ^ 2 :=
      pow_lt_pow_left₀ h5 (mul_nonneg h0.le (by linarith)) two_ne_zero
    have h7 : (hA w * A' + hB w * B') ^ 2 ≤ (hA w ^ 2 + hB w ^ 2) * (A' ^ 2 + B' ^ 2) := by
      nlinarith [sq_nonneg (hA w * B' - hB w * A')]
    have h8 : (hT w * -T') ^ 2 = (1 + (hA w ^ 2 + hB w ^ 2)) * (1 + (A' ^ 2 + B' ^ 2)) := by
      rw [mul_pow, neg_sq, h1, h2]; ring
    nlinarith [sq_nonneg (hA w), sq_nonneg (hB w), sq_nonneg A', sq_nonneg B']
  set R := n.refl with hRdef
  have r1 := fun w => (key w).1
  have r2 := fun w => (key w).2.1
  have r3 := fun w => (key w).2.2
  have hN : n.N ≠ 0 := hn.ne'
  have e1 : ∀ w, n.val (R w) = - n.val w := by
    intro w
    obtain ⟨c, hc⟩ : ∃ c, c = 2 * n.val w / n.N := ⟨_, rfl⟩
    have hc' : c * n.N = 2 * n.val w := by rw [hc]; field_simp
    have h1 := r1 w
    have h2 := r2 w
    have h3 := r3 w
    rw [← hc] at h1 h2 h3
    unfold Form.val Form.N at *
    rw [h1, h2, h3]
    linear_combination -hc'
  have e2 : ∀ z w, Real.cosh (dist z (R w)) =
      Real.cosh (dist z w) + 2 / n.N * (n.val z * n.val w) := by
    intro z w
    rw [cosh_eq, cosh_eq, r1, r2, r3]
    have : 2 / n.N * (n.val z * n.val w) = 2 * n.val w / n.N * n.val z := by ring
    rw [this]
    conv_rhs => rw [show n.val z = n.t * hT z + n.a * hA z + n.b * hB z from rfl]
    ring
  refine ⟨fun w => ?_, e1, ?_, ?_, e2⟩
  · apply h_inj
    · rw [r1, r1, e1]; ring
    · rw [r2, r2, e1]; ring
    · rw [r3, r3, e1]; ring
  · intro m hm w
    unfold perp at hm
    show m.t * hT (R w) + m.a * hA (R w) + m.b * hB (R w) = m.t * hT w + m.a * hA w + m.b * hB w
    rw [r1, r2, r3]
    linear_combination (- (2 * n.val w / n.N)) * hm
  · intro z w
    have h1 := e2 (R z) w
    rw [dist_comm (R z) w, e2 w z, e1, dist_comm w z] at h1
    have h2 : Real.cosh (dist (R z) (R w)) = Real.cosh (dist z w) := by rw [h1]; ring
    exact Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg h2

/-- applying a reflection or not on either side -/
lemma refl_ite {n : Form} {R : ℍ → ℍ} (h1 : ∀ z w, dist (R z) (R w) = dist z w)
    (h2 : ∀ z w, Real.cosh (dist z (R w)) =
      Real.cosh (dist z w) + 2 / n.N * (n.val z * n.val w))
    (P Q : Prop) [Decidable P] [Decidable Q] (z w : ℍ) :
    Real.cosh (dist (if P then R z else z) (if Q then R w else w)) =
      Real.cosh (dist z w) + if (P ↔ Q) then 0 else 2 / n.N * (n.val z * n.val w) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, if_true, if_false, iff_self,
    iff_true, iff_false, not_true, add_zero]
  · rw [h1]
  · rw [dist_comm, h2, dist_comm]; ring
  · rw [h2]

lemma faN (i : Fin 3) : 0 < (fa i).N := by
  fin_cases i <;> simp [fa, Form.N] <;> norm_num
lemma fbN (i : Fin 3) : 0 < (fb i).N := by
  fin_cases i <;> simp [fb, Form.N] <;> norm_num

lemma small_dist {M : Type} [MetricSpace M] [CompactSpace M] {δ : M → M → ℝ}
    (hc : Continuous fun q : M × M => δ q.1 q.2) (h0 : ∀ x y, 0 ≤ δ x y)
    (he : ∀ x y, δ x y = 0 → x = y) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ x y, δ x y < c → dist x y < η := by
  have hK : IsCompact {q : M × M | η ≤ dist q.1 q.2} :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  rcases Set.eq_empty_or_nonempty {q : M × M | η ≤ dist q.1 q.2} with h | h
  · refine ⟨1, one_pos, fun x y _ => ?_⟩
    by_contra hcon
    push Not at hcon
    have : (x, y) ∈ {q : M × M | η ≤ dist q.1 q.2} := hcon
    rw [h] at this
    exact this
  · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn h hc.continuousOn
    refine ⟨δ q.1 q.2, lt_of_le_of_ne (h0 _ _) fun h1 => ?_, fun x y hxy => ?_⟩
    · have := he _ _ h1.symm
      have hq' : η ≤ dist q.1 q.2 := hq
      rw [this, dist_self] at hq'
      linarith
    · by_contra hcon
      push Not at hcon
      have h2 : δ q.1 q.2 ≤ δ x y := hmin (show (x, y) ∈ _ from hcon)
      linarith

/-- A continuous function `δ` on a compact space `M` which is the hyperbolic distance on all
`δ`-discs of radius `c` gives, after cutting off at `c`, a metric of curvature `-1` with the same
topology. The metric is put on another copy `N` of `M`. -/
lemma metrize {M N : Type} (E : M ≃ N) [MetricSpace M] [CompactSpace M] {δ : M → M → ℝ} {c : ℝ}
    (hc0 : 0 < c)
    (hc : Continuous fun q : M × M => δ q.1 q.2) (h0 : ∀ x y, 0 ≤ δ x y)
    (he : ∀ x y, δ x y = 0 ↔ x = y) (hs : ∀ x y, δ x y = δ y x)
    (hu : ∀ w : M, ∃ e : M → ℍ, ∀ x y, δ w x < c → δ w y < c → δ x y = dist (e x) (e y))
    (hl : ∀ w : M, ∃ U ∈ nhds w, ∃ e : M → ℍ, (∀ x ∈ U, ∀ y ∈ U, δ x y = dist (e x) (e y)) ∧
      ∃ r > 0, ∀ q ∈ ball (e w) r, ∃ x, e x = q ∧ δ w x = dist (e w) q) :
    ∃ _ : MetricSpace N, (∀ x y : N, dist x y = min (δ (E.symm x) (E.symm y)) c) ∧
      Nonempty (N ≃ₜ M) ∧ HasCurvatureNegOne N := by
  choose U hU e hiso r hr hsurj using hl
  have tri : ∀ x y z, min (δ x z) c ≤ min (δ x y) c + min (δ y z) c := by
    intro x y z
    by_cases h1 : δ x y < c
    · by_cases h2 : δ y z < c
      · obtain ⟨f, hf⟩ := hu y
        have h3 : δ y x < c := by rwa [hs]
        have h4 : δ y y < c := by rwa [(he y y).2 rfl]
        rw [min_eq_left h1.le, min_eq_left h2.le]
        refine (min_le_left _ _).trans ?_
        rw [hf x y h3 h4, hf y z h4 h2, hf x z h3 h2]
        exact dist_triangle _ _ _
      · rw [min_eq_right (not_lt.1 h2)]
        have : 0 ≤ min (δ x y) c := le_min (h0 _ _) hc0.le
        linarith [min_le_right (δ x z) c]
    · rw [min_eq_right (not_lt.1 h1)]
      have : 0 ≤ min (δ y z) c := le_min (h0 _ _) hc0.le
      linarith [min_le_right (δ x z) c]
  let inst : MetricSpace N :=
    { dist := fun x y => min (δ (E.symm x) (E.symm y)) c
      dist_self := fun x => by
        show min (δ (E.symm x) (E.symm x)) c = 0
        rw [(he _ _).2 rfl, min_eq_left hc0.le]
      dist_comm := fun x y => by
        show min (δ (E.symm x) (E.symm y)) c = min (δ (E.symm y) (E.symm x)) c
        rw [hs]
      dist_triangle := fun x y z => tri (E.symm x) (E.symm y) (E.symm z)
      eq_of_dist_eq_zero := fun {x y} h => by
        have h1 : min (δ (E.symm x) (E.symm y)) c = 0 := h
        have h2 : δ (E.symm x) (E.symm y) = 0 := by
          rcases min_choice (δ (E.symm x) (E.symm y)) c with h3 | h3
          · rw [← h3, h1]
          · rw [h3] at h1; exact absurd h1 hc0.ne'
        exact E.symm.injective ((he _ _).1 h2) }
  have hd' : ∀ x y : N, dist x y = min (δ (E.symm x) (E.symm y)) c := fun _ _ => rfl
  have hd : ∀ x y : M, dist (E x) (E y) = min (δ x y) c := fun x y => by
    rw [hd', E.symm_apply_apply, E.symm_apply_apply]
  have hcont : Continuous E := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Continuous fun y : M => min (δ y x) c :=
      (hc.comp (continuous_id.prodMk continuous_const)).min continuous_const
    have h2 := h1.tendsto x
    rw [(he x x).2 rfl, min_eq_left hc0.le] at h2
    simp only [hd]
    exact h2
  let H : M ≃ₜ N := Continuous.homeoOfEquivCompactToT2 (f := E) hcont
  refine ⟨inst, hd', ⟨H.symm⟩, ?_⟩
  intro w'
  obtain ⟨w, rfl⟩ := E.surjective w'
  obtain ⟨η', hη', hb⟩ := Metric.mem_nhds_iff.1 (hU w)
  obtain ⟨c', hc', hcη'⟩ := small_dist hc h0 (fun x y => (he x y).1) hη'
  have hin : ∀ x, δ w x < c' → x ∈ U w := fun x hx => hb (mem_ball'.2 (hcη' _ _ hx))
  have hne : Nonempty M := ⟨w⟩
  choose! g hg1 hg2 using hsurj w
  set R := min (r w) (min c' (c / 2)) with hR
  have hR0 : 0 < R := lt_min (hr w) (lt_min hc' (by linarith))
  have hR1 : R ≤ r w := min_le_left _ _
  have hR2 : R ≤ c' := (min_le_right _ _).trans (min_le_left _ _)
  have hR3 : R ≤ c / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hgU : ∀ q ∈ ball (e w w) R, g q ∈ U w ∧ e w (g q) = q ∧ δ w (g q) = dist (e w w) q := by
    intro q hq
    have hq' := ball_subset_ball hR1 hq
    refine ⟨hin _ ?_, hg1 q hq', hg2 q hq'⟩
    rw [hg2 q hq']
    exact (mem_ball'.1 hq).trans_le hR2
  have hgw : g (e w w) = w := by
    have := (hgU _ (mem_ball_self hR0)).2.2
    rw [dist_self] at this
    exact ((he _ _).1 this).symm
  refine ⟨fun q => E (g q), e w w, R, congrArg E hgw, hR0, ?_, ?_⟩
  · intro a ha b hb'
    obtain ⟨a1, a2, -⟩ := hgU a ha
    obtain ⟨b1, b2, -⟩ := hgU b hb'
    rw [hd]
    show min (δ (g a) (g b)) c = dist a b
    rw [hiso w _ a1 _ b1, a2, b2, min_eq_left]
    have := dist_triangle_right a b (e w w)
    rw [mem_ball] at ha hb'
    linarith
  · ext x'
    obtain ⟨x, rfl⟩ := E.surjective x'
    simp only [hgw, Set.mem_image, mem_ball, hd]
    constructor
    · rintro ⟨q, hq, hqx⟩
      have hqx' : g q = x := E.injective hqx
      rw [← hqx', hs, (hgU q (mem_ball.2 hq)).2.2, dist_comm]
      exact (min_le_left _ _).trans_lt hq
    · intro hx
      have h1 : δ x w < R := by
        rcases min_lt_iff.1 hx with h | h
        · exact h
        · linarith
      have hxU : x ∈ U w := hin x (by rw [hs]; linarith)
      have hq : dist (e w x) (e w w) < R := by
        rw [← hiso w x hxU w (mem_of_mem_nhds (hU w))]; exact h1
      refine ⟨e w x, hq, ?_⟩
      obtain ⟨a1, a2, -⟩ := hgU _ (mem_ball.2 hq)
      congr 1
      apply (he _ _).1
      rw [hiso w _ a1 _ hxU, a2, dist_self]

lemma cont_h : Continuous hT ∧ Continuous hA ∧ Continuous hB := by
  have h1 : Continuous fun z : ℍ => z.re :=
    Complex.continuous_re.comp UpperHalfPlane.isEmbedding_coe.continuous
  have h2 : Continuous fun z : ℍ => z.im :=
    Complex.continuous_im.comp UpperHalfPlane.isEmbedding_coe.continuous
  have h3 : ∀ z : ℍ, z.im ≠ 0 := fun z => z.im_pos.ne'
  have h4 : ∀ z : ℍ, 2 * z.im ≠ 0 := fun z => mul_ne_zero two_ne_zero (h3 z)
  refine ⟨?_, ?_, ?_⟩
  · exact (((h1.pow 2).add (h2.pow 2)).add continuous_const).div (continuous_const.mul h2) h4
  · exact (((h1.pow 2).add (h2.pow 2)).sub continuous_const).div (continuous_const.mul h2) h4
  · exact h1.div h2 h3

lemma cont_val (n : Form) : Continuous n.val := by
  obtain ⟨h1, h2, h3⟩ := cont_h
  exact ((continuous_const.mul h1).add (continuous_const.mul h2)).add (continuous_const.mul h3)

lemma min3_le (g : Fin 3 → ℝ) (i : Fin 3) : min3 g ≤ g i := by
  unfold min3
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

lemma min3_mem (g : Fin 3 → ℝ) : ∃ i, min3 g = g i := by
  unfold min3
  rcases min_choice (min (g 0) (g 1)) (g 2) with h | h
  · rcases min_choice (g 0) (g 1) with h' | h'
    · exact ⟨0, by rw [h, h']⟩
    · exact ⟨1, by rw [h, h']⟩
  · exact ⟨2, h⟩

/-- The correction of `cosh` of the distance for two points on different sides of the sheets of
one colour; `Y` is the coordinate whose sign numbers the sheets. -/
def cr {M : Type} (f : Fin 3 → Form) (p : M → ℍ) (Y : M → ℝ) (x y : M) : ℝ :=
  cross f (p x) (p y) (Y x) (Y y)

/-- a point with `(n.val w)² ≥ n.N / 16` has distance at least `3/8` from its mirror image -/
lemma refl_far {n : Form} (hn : 0 < n.N) {w : ℍ} (h : n.N / 16 ≤ n.val w ^ 2) :
    3 / 8 ≤ dist w (n.refl w) := by
  by_contra hcon
  push Not at hcon
  have h1 := cosh_smono dist_nonneg hcon
  rw [(refl_facts n hn).2.2.2.2, dist_self, Real.cosh_zero] at h1
  have h2 : (1 : ℝ) / 8 ≤ 2 / n.N * (n.val w * n.val w) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]; nlinarith
  have h3 := Real.cosh_le_exp_half_sq (3 / 8)
  have h4 := Real.exp_bound_div_one_sub_of_interval (x := (3 / 8 : ℝ) ^ 2 / 2) (by norm_num)
    (by norm_num)
  norm_num at h3 h4
  linarith

lemma refl_lip {n : Form} (hn : 0 < n.N) (w z : ℍ) :
    dist w (n.refl w) ≤ dist z (n.refl z) + 2 * dist w z := by
  have h1 := dist_triangle4 w z (n.refl z) (n.refl w)
  rw [(refl_facts n hn).2.2.2.1, dist_comm z w] at h1
  linarith

lemma refl_sq {n : Form} (hn : 0 < n.N) (w : ℍ) :
    2 / n.N * n.val w ^ 2 = Real.cosh (dist w (n.refl w)) - 1 := by
  rw [(refl_facts n hn).2.2.2.2, dist_self, Real.cosh_zero]; ring

section colour
variable {M : Type} {f : Fin 3 → Form} {p : M → ℍ} {Y : M → ℝ}

lemma pr_nonneg (hN : ∀ i, 0 < (f i).N) (h0 : ∀ x i, 0 ≤ (f i).val (p x)) (x y : M) (i : Fin 3) :
    0 ≤ pr f (p x) (p y) i := by
  have := hN i
  exact mul_nonneg (by positivity) (mul_nonneg (h0 x i) (h0 y i))

lemma cr_nonneg (hN : ∀ i, 0 < (f i).N) (h0 : ∀ x i, 0 ≤ (f i).val (p x)) (x y : M) :
    0 ≤ cr f p Y x y := by
  unfold cr cross
  split_ifs
  · exact le_rfl
  · obtain ⟨i, hi⟩ := min3_mem (pr f (p x) (p y))
    rw [hi]; exact pr_nonneg hN h0 x y i

lemma cr_symm (x y : M) : cr f p Y x y = cr f p Y y x := by
  have : pr f (p x) (p y) = pr f (p y) (p x) := by
    funext i; unfold pr; ring
  unfold cr cross
  rw [this, mul_comm (Y x)]

lemma cr_zero (hN : ∀ i, 0 < (f i).N) (hY : ∀ x, Y x = 0 ↔ ∃ i, (f i).val (p x) = 0) {x y : M}
    (hxy : p x = p y) (h : cr f p Y x y = 0) : 0 ≤ Y x * Y y := by
  by_contra hcon
  unfold cr cross at h
  rw [if_neg hcon] at h
  obtain ⟨i, hi⟩ := min3_mem (pr f (p x) (p y))
  rw [hi, hxy] at h
  unfold pr at h
  have hNi := hN i
  have h1 : (f i).val (p y) * (f i).val (p y) = 0 :=
    (mul_eq_zero.1 h).resolve_left (by positivity)
  have h2 : Y y = 0 := (hY y).2 ⟨i, mul_self_eq_zero.1 h1⟩
  rw [h2, mul_zero] at hcon
  exact hcon le_rfl

variable [TopologicalSpace M]

lemma cont_pr (cp : Continuous p) (i : Fin 3) :
    Continuous fun q : M × M => pr f (p q.1) (p q.2) i :=
  continuous_const.mul (((cont_val (f i)).comp (cp.comp continuous_fst)).mul
    ((cont_val (f i)).comp (cp.comp continuous_snd)))

lemma cr_cont (hN : ∀ i, 0 < (f i).N) (h0 : ∀ x i, 0 ≤ (f i).val (p x))
    (hY : ∀ x, Y x = 0 ↔ ∃ i, (f i).val (p x) = 0) (cp : Continuous p) (cY : Continuous Y) :
    Continuous fun q : M × M => cr f p Y q.1 q.2 := by
  unfold cr cross
  apply Continuous.if_le continuous_const
  · unfold min3
    exact ((cont_pr cp 0).min (cont_pr cp 1)).min (cont_pr cp 2)
  · exact continuous_const
  · exact (cY.comp continuous_fst).mul (cY.comp continuous_snd)
  · intro q hq
    have : ∃ i, pr f (p q.1) (p q.2) i = 0 := by
      rcases mul_eq_zero.1 hq.symm with h | h
      · obtain ⟨i, hi⟩ := (hY _).1 h
        exact ⟨i, by unfold pr; rw [hi]; ring⟩
      · obtain ⟨i, hi⟩ := (hY _).1 h
        exact ⟨i, by unfold pr; rw [hi]; ring⟩
    obtain ⟨i, hi⟩ := this
    apply le_antisymm
    · obtain ⟨k, hk⟩ := min3_mem (pr f (p q.1) (p q.2))
      rw [hk]; exact pr_nonneg hN h0 _ _ k
    · rw [← hi]; exact min3_le _ i

omit [TopologicalSpace M] in
lemma le_of_sq_le_sq₀' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

omit [TopologicalSpace M] in
/-- Near a point `w` which is far from all sides except possibly side `s`, only side `s`
matters. -/
lemma cr_quant (hN : ∀ i, 0 < (f i).N) (h0 : ∀ x i, 0 ≤ (f i).val (p x))
    (hY : ∀ x, Y x = 0 ↔ ∃ i, (f i).val (p x) = 0)
    (w : M) (s : Fin 3) (hs : ∀ i ≠ s, (f i).N / 16 ≤ (f i).val (p w) ^ 2) {σ : ℝ}
    (hσ : σ * σ = 1) {x y : M}
    (dx : Real.cosh (dist (p w) (p x)) + cr f p Y w x < Real.cosh (1 / 16))
    (dy : Real.cosh (dist (p w) (p y)) + cr f p Y w y < Real.cosh (1 / 16)) :
    (∀ i, i ≠ s → 0 < (f i).val (p x)) ∧ cr f p Y x y =
      if (σ * Y x < 0 ↔ σ * Y y < 0) then 0
        else 2 / (f s).N * ((f s).val (p x) * (f s).val (p y)) := by
  have lt_of : ∀ a b : ℍ, Real.cosh (dist a b) < Real.cosh (1 / 16) → dist a b < 1 / 16 := by
    intro a b h
    by_contra hcon
    push Not at hcon
    exact absurd h (not_lt.2 (cosh_mono (by norm_num) hcon))
  have hd : ∀ u : M, Real.cosh (dist (p w) (p u)) + cr f p Y w u < Real.cosh (1 / 16) →
      dist (p w) (p u) < 1 / 16 := fun u hu =>
    lt_of _ _ (by linarith [cr_nonneg (Y := Y) hN h0 w u])
  have far : ∀ i, i ≠ s → 3 / 8 ≤ dist (p w) ((f i).refl (p w)) := fun i hi =>
    refl_far (hN i) (hs i hi)
  have far' : ∀ u : M, dist (p w) (p u) < 1 / 16 → ∀ i, i ≠ s →
      1 / 4 < dist (p u) ((f i).refl (p u)) := by
    intro u hu i hi
    have h1 := far i hi
    have h2 := refl_lip (hN i) (p w) (p u)
    linarith
  have pos : ∀ u : M, dist (p w) (p u) < 1 / 16 → ∀ i, i ≠ s → 0 < (f i).val (p u) := by
    intro u hu i hi
    apply lt_of_le_of_ne (h0 u i)
    intro h
    have h1 := refl_sq (hN i) (p u)
    rw [← h] at h1
    have h2 := far' u hu i hi
    have h3 := Real.one_lt_cosh.2 (show dist (p u) ((f i).refl (p u)) ≠ 0 by linarith)
    norm_num at h1
    linarith
  have hx := pos x (hd x dx)
  have hy := pos y (hd y dy)
  -- if the sheets are different, then `w` is near side `s`
  have near : ∀ u : M, Real.cosh (dist (p w) (p u)) + cr f p Y w u < Real.cosh (1 / 16) →
      Y w * Y u < 0 → dist (p w) ((f s).refl (p w)) < 1 / 8 := by
    intro u hu hYu
    unfold cr cross at hu
    rw [if_neg (not_le.2 hYu)] at hu
    obtain ⟨k, hk⟩ := min3_mem (pr f (p w) (p u))
    rw [hk] at hu
    have e1 := (refl_facts (f k) (hN k)).2.2.2.2 (p w) (p u)
    have e2 : dist (p w) ((f k).refl (p u)) < 1 / 16 := lt_of _ _ (by rw [e1]; exact hu)
    have e3 : dist (p w) ((f k).refl (p w)) < 1 / 8 := by
      have h1 := dist_triangle (p w) ((f k).refl (p u)) ((f k).refl (p w))
      rw [(refl_facts (f k) (hN k)).2.2.2.1, dist_comm (p u)] at h1
      have h2 : dist (p w) (p u) < 1 / 16 := by
        apply lt_of
        have := pr_nonneg (p := p) hN h0 w u k
        linarith
      linarith
    by_cases hks : k = s
    · rwa [hks] at e3
    · have := far k hks
      linarith
  have hle : Y x * Y y < 0 → ∀ i, i ≠ s → pr f (p x) (p y) s ≤ pr f (p x) (p y) i := by
    intro hxy i hi
    have hnear : dist (p w) ((f s).refl (p w)) < 1 / 8 := by
      by_cases hw : Y w = 0
      · obtain ⟨k, hk⟩ := (hY w).1 hw
        have e1 := refl_sq (hN k) (p w)
        rw [hk] at e1
        have e2 : dist (p w) ((f k).refl (p w)) < 1 / 8 := by
          by_contra hcon
          push Not at hcon
          have h3 := Real.one_lt_cosh.2 (show dist (p w) ((f k).refl (p w)) ≠ 0 by linarith)
          norm_num at e1
          linarith
        by_cases hks : k = s
        · rwa [hks] at e2
        · have := far k hks
          linarith
      · have hw2 : 0 < Y w * Y w := mul_self_pos.2 hw
        by_cases h1 : Y w * Y x < 0
        · exact near x dx h1
        · apply near y dy
          push Not at h1
          by_contra h2
          push Not at h2
          have h3 := mul_nonneg h1 h2
          have h4 : Y w * Y x * (Y w * Y y) = (Y w * Y w) * (Y x * Y y) := by ring
          rw [h4] at h3
          nlinarith
    have sq : ∀ u : M, dist (p w) (p u) < 1 / 16 →
        2 / (f s).N * (f s).val (p u) ^ 2 ≤ 2 / (f i).N * (f i).val (p u) ^ 2 := by
      intro u hu
      rw [refl_sq (hN s), refl_sq (hN i)]
      have h1 := refl_lip (hN s) (p u) (p w)
      rw [dist_comm (p u) (p w)] at h1
      have h2 := far' u hu i hi
      have := cosh_mono (a := dist (p u) ((f s).refl (p u))) (b := dist (p u) ((f i).refl (p u)))
        dist_nonneg (by linarith)
      linarith
    have q1 := sq x (hd x dx)
    have q2 := sq y (hd y dy)
    have n1 := h0 x s
    have n2 := h0 y s
    have n3 := h0 x i
    have n4 := h0 y i
    have m1 : 0 < 2 / (f s).N := by have := hN s; positivity
    have m2 : 0 < 2 / (f i).N := by have := hN i; positivity
    unfold pr
    generalize 2 / (f s).N = a at *
    generalize 2 / (f i).N = b at *
    apply le_of_sq_le_sq₀' (by positivity)
    calc (a * ((f s).val (p x) * (f s).val (p y))) ^ 2
        = (a * (f s).val (p x) ^ 2) * (a * (f s).val (p y) ^ 2) := by ring
      _ ≤ (b * (f i).val (p x) ^ 2) * (b * (f i).val (p y) ^ 2) :=
          mul_le_mul q1 q2 (by positivity) (by positivity)
      _ = (b * ((f i).val (p x) * (f i).val (p y))) ^ 2 := by ring
  refine ⟨hx, ?_⟩
  have hsq : (σ * Y x) * (σ * Y y) = Y x * Y y := by linear_combination (Y x * Y y) * hσ
  have hz : ∀ u : M, (∀ i, i ≠ s → 0 < (f i).val (p u)) → σ * Y u = 0 → (f s).val (p u) = 0 := by
    intro u hu hu0
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    obtain ⟨i, hi⟩ := (hY u).1 ((mul_eq_zero.1 hu0).resolve_left hσ0)
    by_cases his : i = s
    · rwa [his] at hi
    · exact absurd hi (hu i his).ne'
  unfold cr cross
  by_cases h : 0 ≤ Y x * Y y
  · rw [if_pos h]
    rw [← hsq] at h
    split_ifs with h3
    · rfl
    · by_cases h4 : σ * Y x < 0
      · have h5 : ¬ σ * Y y < 0 := fun h5 => h3 ⟨fun _ => h5, fun _ => h4⟩
        have h6 : σ * Y y = 0 := by nlinarith
        rw [hz y hy h6]; ring
      · have h5 : σ * Y y < 0 := by
          by_contra h5
          exact h3 ⟨fun h => absurd h h4, fun h => absurd h h5⟩
        have h6 : σ * Y x = 0 := by nlinarith
        rw [hz x hx h6]; ring
  · rw [if_neg h]
    have h' := h
    rw [← hsq] at h
    push Not at h h'
    rw [if_neg]
    · apply le_antisymm (min3_le _ s)
      obtain ⟨k, hk⟩ := min3_mem (pr f (p x) (p y))
      rw [hk]
      by_cases hks : k = s
      · rw [hks]
      · exact hle h' k hks
    · intro h3
      by_cases h4 : σ * Y x < 0
      · have := h3.1 h4
        nlinarith
      · have : ¬ σ * Y y < 0 := fun h5 => h4 (h3.2 h5)
        nlinarith

end colour

/-- Data describing a space as four copies of the hexagon `{fa i ≥ 0, fb j ≥ 0}`: a map `p` to
the hexagon and two functions whose signs number the copies. -/
structure Sheets (M : Type) [TopologicalSpace M] where
  /-- the point of the hexagon -/
  p : M → ℍ
  /-- the first sign -/
  Y : M → ℝ
  /-- the second sign -/
  Z : M → ℝ
  cp : Continuous p
  cY : Continuous Y
  cZ : Continuous Z
  ha : ∀ x i, 0 ≤ (fa i).val (p x)
  hb : ∀ x i, 0 ≤ (fb i).val (p x)
  hY : ∀ x, Y x = 0 ↔ ∃ i, (fa i).val (p x) = 0
  hZ : ∀ x, Z x = 0 ↔ ∃ i, (fb i).val (p x) = 0
  inj : ∀ x y, p x = p y → 0 ≤ Y x * Y y → 0 ≤ Z x * Z y → x = y
  surj : ∀ z, (∀ i, 0 ≤ (fa i).val z) → (∀ i, 0 ≤ (fb i).val z) → ∀ σ τ : ℝ,
    ∃ x, p x = z ∧ 0 ≤ σ * Y x ∧ 0 ≤ τ * Z x

lemma dist_fix {n : Form} {R : ℍ → ℍ} (h2 : ∀ z w, Real.cosh (dist z (R w)) =
      Real.cosh (dist z w) + 2 / n.N * (n.val z * n.val w)) {z : ℍ} (hz : n.val z = 0) (w : ℍ) :
    dist z (R w) = dist z w := by
  apply Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
  rw [h2, hz]; ring

/-- one step of folding a point back into the hexagon -/
lemma fold_step {n : Form} {R : ℍ → ℍ} (h1 : ∀ w, n.val (R w) = - n.val w)
    (h2 : ∀ z w, Real.cosh (dist z (R w)) =
      Real.cosh (dist z w) + 2 / n.N * (n.val z * n.val w)) {z0 q : ℍ} (h0 : 0 ≤ n.val z0)
    (hq : 0 < n.val z0 → 0 < n.val q) :
    dist z0 (if n.val q < 0 then R q else q) = dist z0 q ∧
      0 ≤ n.val (if n.val q < 0 then R q else q) ∧
      (n.val q < 0 → n.val (if n.val q < 0 then R q else q) ≠ 0) := by
  split_ifs with h
  · have h3 : n.val z0 = 0 := by
      by_contra hne
      have := hq (lt_of_le_of_ne h0 (Ne.symm hne))
      linarith
    refine ⟨dist_fix h2 h3 q, by rw [h1]; linarith, fun _ => by rw [h1]; linarith⟩
  · exact ⟨rfl, not_lt.1 h, fun h' => absurd h' h⟩

namespace Sheets
variable {M : Type} [TopologicalSpace M] (S : Sheets M)

/-- `cosh` of the distance after unfolding -/
def C (x y : M) : ℝ :=
  Real.cosh (dist (S.p x) (S.p y)) + cr fa S.p S.Y x y + cr fb S.p S.Z x y

/-- the distance after unfolding -/
def δ (x y : M) : ℝ := Real.arcosh (S.C x y)

lemma one_le_C (x y : M) : 1 ≤ S.C x y := by
  have h1 := Real.one_le_cosh (dist (S.p x) (S.p y))
  have h2 := cr_nonneg (Y := S.Y) faN S.ha x y
  have h3 := cr_nonneg (Y := S.Z) fbN S.hb x y
  unfold C
  linarith

lemma δ_cont : Continuous fun q : M × M => S.δ q.1 q.2 := by
  have h1 : Continuous fun q : M × M => Real.cosh (dist (S.p q.1) (S.p q.2)) :=
    Real.continuous_cosh.comp ((S.cp.comp continuous_fst).dist (S.cp.comp continuous_snd))
  have h2 : Continuous fun q : M × M => cr fa S.p S.Y q.1 q.2 :=
    cr_cont faN S.ha S.hY S.cp S.cY
  have h3 : Continuous fun q : M × M => cr fb S.p S.Z q.1 q.2 :=
    cr_cont fbN S.hb S.hZ S.cp S.cZ
  have h4 : Continuous fun q : M × M => S.C q.1 q.2 := (h1.add h2).add h3
  have h5 : ∀ q : M × M, S.C q.1 q.2 ∈ Set.Ici (1 : ℝ) := fun q => S.one_le_C q.1 q.2
  exact Real.continuousOn_arcosh.comp_continuous h4 h5

lemma δ_zero (x y : M) : S.δ x y = 0 ↔ x = y := by
  unfold δ
  rw [Real.arcosh_eq_zero_iff (S.one_le_C x y)]
  constructor
  · intro h
    have h1 := Real.one_le_cosh (dist (S.p x) (S.p y))
    have h2 := cr_nonneg (Y := S.Y) faN S.ha x y
    have h3 := cr_nonneg (Y := S.Z) fbN S.hb x y
    unfold C at h
    have hp : S.p x = S.p y := by
      by_contra hne
      have := Real.one_lt_cosh.2 (dist_ne_zero.2 hne)
      linarith
    exact S.inj x y hp (cr_zero faN S.hY hp (by linarith)) (cr_zero fbN S.hZ hp (by linarith))
  · rintro rfl
    unfold C cr cross
    rw [if_pos (mul_self_nonneg _), if_pos (mul_self_nonneg _), dist_self, Real.cosh_zero]
    ring

lemma δ_symm (x y : M) : S.δ x y = S.δ y x := by
  unfold δ C
  rw [dist_comm, cr_symm (f := fa) x y, cr_symm (f := fb) x y]

lemma δ_nhds (w : M) {c : ℝ} (hc : 0 < c) : {x | S.δ w x < c} ∈ nhds w := by
  have hf : Continuous fun x : M => (w, x) := by fun_prop
  have h1 := S.δ_cont.comp hf
  simp only [Function.comp_def] at h1
  have h2 : S.δ w w < c := by
    rw [(S.δ_zero w w).2 rfl]; exact hc
  exact (isOpen_lt h1 continuous_const).mem_nhds h2

/-- The unfolding in the sides `s` and `t` around a point with signs `σ` and `τ`. -/
def unf (s t : Fin 3) (σ τ : ℝ) (x : M) : ℍ :=
  if σ * S.Y x < 0 then (fa s).refl (if τ * S.Z x < 0 then (fb t).refl (S.p x) else S.p x)
    else if τ * S.Z x < 0 then (fb t).refl (S.p x) else S.p x

lemma perp_symm {n m : Form} (h : perp n m) : perp m n := by unfold perp at h ⊢; linarith

/-- On the disc of radius `1/16` around `w` the unfolding is an isometry. -/
lemma unf_isom {w : M} {s t : Fin 3} {σ τ : ℝ} (hst : perp (fa s) (fb t))
    (hs : ∀ i ≠ s, (fa i).N / 16 ≤ (fa i).val (S.p w) ^ 2)
    (ht : ∀ i ≠ t, (fb i).N / 16 ≤ (fb i).val (S.p w) ^ 2)
    (hσ : σ * σ = 1) (hτ : τ * τ = 1) {x y : M} (hx : S.δ w x < 1 / 16) (hy : S.δ w y < 1 / 16) :
    S.δ x y = dist (S.unf s t σ τ x) (S.unf s t σ τ y) := by
  obtain ⟨R1, R2, R3, R4, R5⟩ := refl_facts (fa s) (faN s)
  obtain ⟨Q1, Q2, Q3, Q4, Q5⟩ := refl_facts (fb t) (fbN t)
  have hC : ∀ u : M, S.δ w u < 1 / 16 → S.C w u < Real.cosh (1 / 16) := by
    intro u hu
    have h1 := cosh_smono (Real.arcosh_nonneg (S.one_le_C w u)) hu
    rwa [Real.cosh_arcosh (S.one_le_C w u)] at h1
  have hCx := hC x hx
  have hCy := hC y hy
  unfold C at hCx hCy
  have k1 := (cr_quant faN S.ha S.hY w s hs hσ (x := x) (y := y)
    (by linarith [cr_nonneg (Y := S.Z) fbN S.hb w x])
    (by linarith [cr_nonneg (Y := S.Z) fbN S.hb w y])).2
  have k2 := (cr_quant fbN S.hb S.hZ w t ht hτ (x := x) (y := y)
    (by linarith [cr_nonneg (Y := S.Y) faN S.ha w x])
    (by linarith [cr_nonneg (Y := S.Y) faN S.ha w y])).2
  have vQ : ∀ (P : Prop) [Decidable P] z,
      (fa s).val (if P then (fb t).refl z else z) = (fa s).val z := by
    intro P _ z; split_ifs
    · exact Q3 _ (perp_symm hst) z
    · rfl
  have h := refl_ite R4 R5 (σ * S.Y x < 0) (σ * S.Y y < 0)
    (if τ * S.Z x < 0 then (fb t).refl (S.p x) else S.p x)
    (if τ * S.Z y < 0 then (fb t).refl (S.p y) else S.p y)
  rw [refl_ite Q4 Q5, vQ, vQ, ← k1, ← k2] at h
  have h' : S.C x y = Real.cosh (dist (S.unf s t σ τ x) (S.unf s t σ τ y)) := by
    show _ + _ + _ = _
    rw [add_right_comm]; exact h.symm
  unfold δ
  rw [h', Real.arcosh_cosh dist_nonneg]

lemma unf_self {w : M} {s t : Fin 3} {σ τ : ℝ} (hσw : 0 ≤ σ * S.Y w) (hτw : 0 ≤ τ * S.Z w) :
    S.unf s t σ τ w = S.p w := by
  simp only [unf, if_neg (not_lt.2 hσw), if_neg (not_lt.2 hτw)]

/-- The unfolding maps small discs onto hyperbolic discs. -/
lemma unf_onto {w : M} {s t : Fin 3} {σ τ : ℝ} (hst : perp (fa s) (fb t))
    (hs : ∀ i ≠ s, (fa i).val (S.p w) ≠ 0) (ht : ∀ i ≠ t, (fb i).val (S.p w) ≠ 0)
    (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hσw : 0 ≤ σ * S.Y w) (hτw : 0 ≤ τ * S.Z w) :
    ∃ r > 0, ∀ q ∈ ball (S.unf s t σ τ w) r, ∃ x, S.unf s t σ τ x = q ∧
      S.δ w x = dist (S.unf s t σ τ w) q := by
  obtain ⟨R1, R2, R3, R4, R5⟩ := refl_facts (fa s) (faN s)
  obtain ⟨Q1, Q2, Q3, Q4, Q5⟩ := refl_facts (fb t) (fbN t)
  rw [S.unf_self hσw hτw]
  unfold unf
  set R := (fa s).refl
  set Q := (fb t).refl
  have hts := perp_symm hst
  have vQ : ∀ (P : Prop) [Decidable P] z, (fa s).val (if P then Q z else z) = (fa s).val z := by
    intro P _ z; split_ifs
    · exact Q3 _ hts z
    · rfl
  have vR : ∀ (P : Prop) [Decidable P] z, (fb t).val (if P then R z else z) = (fb t).val z := by
    intro P _ z; split_ifs
    · exact R3 _ hst z
    · rfl
  have ev : ∀ n : Form, 0 < n.val (S.p w) → ∀ᶠ z in nhds (S.p w), 0 < n.val z := fun n hn =>
    (cont_val n).continuousAt.eventually (lt_mem_nhds hn)
  have ev1 : ∀ᶠ z in nhds (S.p w), ∀ i, 0 < (fa i).val (S.p w) → 0 < (fa i).val z := by
    rw [Filter.eventually_all]; intro i
    by_cases h : 0 < (fa i).val (S.p w)
    · filter_upwards [ev _ h] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have ev2 : ∀ᶠ z in nhds (S.p w), ∀ i, 0 < (fb i).val (S.p w) → 0 < (fb i).val z := by
    rw [Filter.eventually_all]; intro i
    by_cases h : 0 < (fb i).val (S.p w)
    · filter_upwards [ev _ h] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
  refine ⟨r, hr, fun q hq => ?_⟩
  obtain ⟨q1, q2⟩ := hball q hq
  obtain ⟨a1, a2, a3⟩ := fold_step R2 R5 (S.ha w s) (q1 s)
  set z1 := if (fa s).val q < 0 then R q else q with hz1
  have hv1 : (fb t).val z1 = (fb t).val q := vR _ q
  have q2' : 0 < (fb t).val (S.p w) → 0 < (fb t).val z1 := by rw [hv1]; exact q2 t
  obtain ⟨b1, b2, b3⟩ := fold_step Q2 Q5 (S.hb w t) q2'
  set z := if (fb t).val z1 < 0 then Q z1 else z1 with hz
  have hv2 : (fa s).val z = (fa s).val z1 := vQ _ z1
  have hzq : dist (S.p w) z = dist (S.p w) q := b1.trans a1
  obtain ⟨c1, c2⟩ := hball z (mem_ball'.2 (by rw [hzq]; exact mem_ball'.1 hq))
  have za : ∀ i, i ≠ s → 0 < (fa i).val z := fun i hi =>
    c1 i (lt_of_le_of_ne (S.ha w i) (hs i hi).symm)
  have zb : ∀ i, i ≠ t → 0 < (fb i).val z := fun i hi =>
    c2 i (lt_of_le_of_ne (S.hb w i) (ht i hi).symm)
  obtain ⟨x, hx, hx1, hx2⟩ := S.surj z
    (fun i => by
      by_cases hi : i = s
      · rw [hi, hv2]; exact a2
      · exact (za i hi).le)
    (fun i => by
      by_cases hi : i = t
      · rw [hi]; exact b2
      · exact (zb i hi).le)
    (if (fa s).val q < 0 then -σ else σ) (if (fb t).val z1 < 0 then -τ else τ)
  have i1 : σ * S.Y x < 0 ↔ (fa s).val q < 0 := by
    constructor
    · intro h
      by_contra h'
      rw [if_neg h'] at hx1
      linarith
    · intro h
      rw [if_pos h] at hx1
      apply lt_of_le_of_ne (by linarith)
      intro h0
      have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
      obtain ⟨i, hi⟩ := (S.hY x).1 ((mul_eq_zero.1 h0).resolve_left hσ0)
      rw [hx] at hi
      by_cases his : i = s
      · rw [his, hv2] at hi; exact a3 h hi
      · exact (za i his).ne' hi
  have i2 : τ * S.Z x < 0 ↔ (fb t).val z1 < 0 := by
    constructor
    · intro h
      by_contra h'
      rw [if_neg h'] at hx2
      linarith
    · intro h
      rw [if_pos h] at hx2
      apply lt_of_le_of_ne (by linarith)
      intro h0
      have hτ0 : τ ≠ 0 := by rintro rfl; norm_num at hτ
      obtain ⟨i, hi⟩ := (S.hZ x).1 ((mul_eq_zero.1 h0).resolve_left hτ0)
      rw [hx] at hi
      by_cases his : i = t
      · rw [his] at hi; exact b3 h hi
      · exact (zb i his).ne' hi
  refine ⟨x, ?_, ?_⟩
  · have e1 : (if τ * S.Z x < 0 then Q (S.p x) else S.p x) = z1 := by
      rw [hx]
      by_cases h : (fb t).val z1 < 0
      · rw [if_pos (i2.2 h), hz, if_pos h, Q1]
      · rw [if_neg (fun h' => h (i2.1 h')), hz, if_neg h]
    show (if σ * S.Y x < 0 then R (if τ * S.Z x < 0 then Q (S.p x) else S.p x)
      else if τ * S.Z x < 0 then Q (S.p x) else S.p x) = q
    rw [e1]
    by_cases h : (fa s).val q < 0
    · rw [if_pos (i1.2 h), hz1, if_pos h, R1]
    · rw [if_neg (fun h' => h (i1.1 h')), hz1, if_neg h]
  · have n1 : 0 ≤ S.Y w * S.Y x := by
      by_cases h : (fa s).val q < 0
      · have h3 : (fa s).val (S.p w) = 0 := by
          by_contra hne
          have := q1 s (lt_of_le_of_ne (S.ha w s) (Ne.symm hne))
          linarith
        rw [(S.hY w).2 ⟨s, h3⟩, zero_mul]
      · rw [if_neg h] at hx1
        have := mul_nonneg hσw hx1
        have e1 : (σ * S.Y w) * (σ * S.Y x) = S.Y w * S.Y x := by
          linear_combination (S.Y w * S.Y x) * hσ
        rwa [e1] at this
    have n2 : 0 ≤ S.Z w * S.Z x := by
      by_cases h : (fb t).val z1 < 0
      · have h3 : (fb t).val (S.p w) = 0 := by
          by_contra hne
          have := q2' (lt_of_le_of_ne (S.hb w t) (Ne.symm hne))
          linarith
        rw [(S.hZ w).2 ⟨t, h3⟩, zero_mul]
      · rw [if_neg h] at hx2
        have := mul_nonneg hτw hx2
        have e1 : (τ * S.Z w) * (τ * S.Z x) = S.Z w * S.Z x := by
          linear_combination (S.Z w * S.Z x) * hτ
        rwa [e1] at this
    unfold δ C cr cross
    rw [if_pos n1, if_pos n2, hx, hzq, add_zero, add_zero, Real.arcosh_cosh dist_nonneg]

end Sheets

/-! ### The hexagon and the four sheets -/

lemma ofKlein_facts {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) :
    ((ofKlein x y : ℍ) : ℂ) = ⟨y / (1 - x), Real.sqrt (1 - x ^ 2 - y ^ 2) / (1 - x)⟩ ∧
    hA (ofKlein x y) = x * hT (ofKlein x y) ∧ hB (ofKlein x y) = y * hT (ofKlein x y) := by
  have h1 : 0 < 1 - x := by nlinarith [sq_nonneg y]
  have hD : 0 < Real.sqrt (1 - x ^ 2 - y ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hD2 : Real.sqrt (1 - x ^ 2 - y ^ 2) ^ 2 = 1 - x ^ 2 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h2 : 0 < (⟨y / (1 - x), Real.sqrt (1 - x ^ 2 - y ^ 2) / (1 - x)⟩ : ℂ).im := div_pos hD h1
  have e : ofKlein x y = ⟨_, h2⟩ := ofComplex_apply_of_im_pos h2
  have hre : (ofKlein x y).re = y / (1 - x) := by rw [e]; rfl
  have him : (ofKlein x y).im = Real.sqrt (1 - x ^ 2 - y ^ 2) / (1 - x) := by rw [e]; rfl
  refine ⟨by rw [e], ?_⟩
  unfold hA hB hT
  rw [hre, him]
  generalize Real.sqrt (1 - x ^ 2 - y ^ 2) = D at hD hD2
  constructor
  · field_simp
    linear_combination (1 - x) * hD2
  · field_simp
    linear_combination (-y) * hD2

lemma kl_unique {x y : ℝ} {z w : ℍ} (h1 : hA z = x * hT z) (h2 : hB z = y * hT z)
    (h3 : hA w = x * hT w) (h4 : hB w = y * hT w) : z = w := by
  have k1 := hyp z
  have k2 := hyp w
  rw [h1, h2] at k1
  rw [h3, h4] at k2
  have k3 : hT z ^ 2 = hT w ^ 2 := by
    linear_combination (hT w ^ 2) * k1 - (hT z ^ 2) * k2
  have k4 : hT z = hT w := (sq_eq_sq₀ (hT_pos z).le (hT_pos w).le).1 k3
  exact h_inj k4 (by rw [h1, h3, k4]) (by rw [h2, h4, k4])

/-- values of the six forms in Klein coordinates -/
lemma forms {x y : ℝ} {z : ℍ} (h1 : hA z = x * hT z) (h2 : hB z = y * hT z) :
    (fa 0).val z = hT z * y ∧ (fa 1).val z = hT z * (5 - 4 * x - 4 * y) ∧
    (fa 2).val z = hT z * (5 + 4 * x - 4 * y) ∧ (fb 0).val z = hT z * (4 - 5 * y) ∧
    (fb 1).val z = hT z * (4 - 5 * x) ∧ (fb 2).val z = hT z * (4 + 5 * x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [fa, fb, Form.val, h1, h2] <;> simp <;> ring

lemma fin3_all {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption

lemma fin3_ex {P : Fin 3 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, h⟩; fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

lemma hex_bound {x y : ℝ} (h1 : |x| ≤ 4 / 5) (h2 : 0 ≤ y) (h3 : y ≤ 4 / 5)
    (h4 : |x| + y ≤ 5 / 4) : x ^ 2 + y ^ 2 < 1 := by
  rw [← sq_abs x]
  have h0 := abs_nonneg x
  generalize |x| = u at *
  by_cases h : u + y ≤ 4 / 5
  · nlinarith [mul_nonneg h0 h2]
  · push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]

lemma eq_of_sq_of_mul {a b : ℝ} (h1 : a ^ 2 = b ^ 2) (h2 : 0 ≤ a * b) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact h
  · rw [h] at h2 ⊢
    have : b = 0 := by nlinarith [sq_nonneg b]
    rw [this]; norm_num

lemma exists_signed {a σ : ℝ} (ha : 0 ≤ a) : ∃ b : ℝ, b ^ 2 = a ∧ 0 ≤ σ * b := by
  rcases le_total 0 σ with h | h
  · exact ⟨Real.sqrt a, Real.sq_sqrt ha, mul_nonneg h (Real.sqrt_nonneg _)⟩
  · exact ⟨-Real.sqrt a, by rw [neg_sq, Real.sq_sqrt ha],
      by nlinarith [Real.sqrt_nonneg a]⟩

/-- The surface as a subset of `ℝ⁴`. -/
def Hex : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | |q.1| ≤ 4 / 5 ∧ (0 ≤ q.2.1 ∧ q.2.1 ≤ 4 / 5) ∧ |q.1| + q.2.1 ≤ 5 / 4 ∧
    q.2.2.1 ^ 2 = q.2.1 * ((5 - 4 * q.1 - 4 * q.2.1) * (5 + 4 * q.1 - 4 * q.2.1)) ∧
    q.2.2.2 ^ 2 = (4 - 5 * q.2.1) * ((4 - 5 * q.1) * (4 + 5 * q.1))}

/-- The surface of the statement and the subset of `ℝ⁴`. -/
def toS : Hex ≃ Surface where
  toFun q := ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1,
    q.2.2.2.2.2⟩
  invFun q := ⟨(q.x, q.y, q.u, q.v), q.hx, q.hy, q.hxy, q.hu, q.hv⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma hex_lt (q : Hex) : q.1.1 ^ 2 + q.1.2.1 ^ 2 < 1 :=
  hex_bound q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2.1

lemma hex_cont : Continuous fun q : Hex => ofKlein q.1.1 q.1.2.1 := by
  have cx : Continuous fun q : Hex => q.1.1 := by fun_prop
  have cy : Continuous fun q : Hex => q.1.2.1 := by fun_prop
  have h1 : ∀ q : Hex, 1 - q.1.1 ≠ 0 := fun q => by
    have := hex_lt q
    nlinarith [sq_nonneg q.1.2.1]
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.2
  have c1 : Continuous fun q : Hex => q.1.2.1 / (1 - q.1.1) :=
    cy.div (continuous_const.sub cx) h1
  have c2 : Continuous fun q : Hex =>
      Real.sqrt (1 - q.1.1 ^ 2 - q.1.2.1 ^ 2) / (1 - q.1.1) :=
    ((continuous_const.sub (cx.pow 2)).sub (cy.pow 2)).sqrt.div (continuous_const.sub cx) h1
  have : (UpperHalfPlane.coe ∘ fun q : Hex => ofKlein q.1.1 q.1.2.1) = fun q : Hex =>
      ((q.1.2.1 / (1 - q.1.1) : ℝ) : ℂ) +
        ((Real.sqrt (1 - q.1.1 ^ 2 - q.1.2.1 ^ 2) / (1 - q.1.1) : ℝ) : ℂ) * Complex.I := by
    funext q
    simp only [Function.comp]
    rw [(ofKlein_facts (hex_lt q)).1]
    exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  exact (Complex.continuous_ofReal.comp c1).add
    ((Complex.continuous_ofReal.comp c2).mul continuous_const)

/-- The surface as four copies of the hexagon. -/
def hexSheets : Sheets Hex where
  p := fun q => ofKlein q.1.1 q.1.2.1
  Y := fun q => q.1.2.2.1
  Z := fun q => q.1.2.2.2
  cp := hex_cont
  cY := by fun_prop
  cZ := by fun_prop
  ha := by
    intro q
    obtain ⟨-, h1, h2⟩ := ofKlein_facts (hex_lt q)
    obtain ⟨f1, f2, f3, -⟩ := forms h1 h2
    obtain ⟨b1, ⟨b2, b3⟩, b4, -⟩ := q.2
    have hT0 := (hT_pos (ofKlein q.1.1 q.1.2.1)).le
    rw [fin3_all, f1, f2, f3]
    have k1 := le_abs_self q.1.1
    have k2 := neg_abs_le q.1.1
    exact ⟨mul_nonneg hT0 b2, mul_nonneg hT0 (by linarith), mul_nonneg hT0 (by linarith)⟩
  hb := by
    intro q
    obtain ⟨-, h1, h2⟩ := ofKlein_facts (hex_lt q)
    obtain ⟨-, -, -, f1, f2, f3⟩ := forms h1 h2
    obtain ⟨b1, ⟨b2, b3⟩, b4, -⟩ := q.2
    have hT0 := (hT_pos (ofKlein q.1.1 q.1.2.1)).le
    rw [fin3_all, f1, f2, f3]
    have k1 := le_abs_self q.1.1
    have k2 := neg_abs_le q.1.1
    exact ⟨mul_nonneg hT0 (by linarith), mul_nonneg hT0 (by linarith),
      mul_nonneg hT0 (by linarith)⟩
  hY := by
    intro q
    obtain ⟨-, h1, h2⟩ := ofKlein_facts (hex_lt q)
    obtain ⟨f1, f2, f3, -⟩ := forms h1 h2
    have hT0 := (hT_pos (ofKlein q.1.1 q.1.2.1)).ne'
    rw [fin3_ex, f1, f2, f3, ← sq_eq_zero_iff, q.2.2.2.2.1]
    simp only [mul_eq_zero, hT0, false_or]
  hZ := by
    intro q
    obtain ⟨-, h1, h2⟩ := ofKlein_facts (hex_lt q)
    obtain ⟨-, -, -, f1, f2, f3⟩ := forms h1 h2
    have hT0 := (hT_pos (ofKlein q.1.1 q.1.2.1)).ne'
    rw [fin3_ex, f1, f2, f3, ← sq_eq_zero_iff, q.2.2.2.2.2]
    simp only [mul_eq_zero, hT0, false_or]
  inj := by
    intro q q' h hY hZ
    obtain ⟨-, a1, a2⟩ := ofKlein_facts (hex_lt q)
    obtain ⟨-, b1, b2⟩ := ofKlein_facts (hex_lt q')
    have h' : ofKlein q.1.1 q.1.2.1 = ofKlein q'.1.1 q'.1.2.1 := h
    rw [← h'] at b1 b2
    have hT0 := (hT_pos (ofKlein q.1.1 q.1.2.1)).ne'
    have ex : q.1.1 = q'.1.1 := mul_right_cancel₀ hT0 (a1.symm.trans b1)
    have ey : q.1.2.1 = q'.1.2.1 := mul_right_cancel₀ hT0 (a2.symm.trans b2)
    have eu : q.1.2.2.1 = q'.1.2.2.1 :=
      eq_of_sq_of_mul (by rw [q.2.2.2.2.1, q'.2.2.2.2.1, ex, ey]) hY
    have ev : q.1.2.2.2 = q'.1.2.2.2 :=
      eq_of_sq_of_mul (by rw [q.2.2.2.2.2, q'.2.2.2.2.2, ex, ey]) hZ
    exact Subtype.ext (Prod.ext ex (Prod.ext ey (Prod.ext eu ev)))
  surj := by
    intro z ha hb σ τ
    have hT0 := hT_pos z
    obtain ⟨x, hx⟩ : ∃ x, x = hA z / hT z := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = hB z / hT z := ⟨_, rfl⟩
    have hx1 : hA z = x * hT z := by rw [hx, div_mul_cancel₀ _ hT0.ne']
    have hy1 : hB z = y * hT z := by rw [hy, div_mul_cancel₀ _ hT0.ne']
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := forms hx1 hy1
    rw [fin3_all, f1, f2, f3] at ha
    rw [fin3_all, f4, f5, f6] at hb
    simp only [mul_nonneg_iff_of_pos_left hT0] at ha hb
    obtain ⟨a1, a2, a3⟩ := ha
    obtain ⟨b1, b2, b3⟩ := hb
    obtain ⟨u, hu1, hu2⟩ := exists_signed (σ := σ) (mul_nonneg a1 (mul_nonneg a2 a3))
    obtain ⟨v, hv1, hv2⟩ := exists_signed (σ := τ) (mul_nonneg b1 (mul_nonneg b2 b3))
    have hxa : |x| ≤ 4 / 5 := abs_le.2 ⟨by linarith, by linarith⟩
    have hxy : |x| + y ≤ 5 / 4 := by
      rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
    let q : Hex := ⟨(x, y, u, v), hxa, ⟨a1, by linarith⟩, hxy, hu1, hv1⟩
    obtain ⟨-, k1, k2⟩ := ofKlein_facts (hex_lt q)
    exact ⟨q, kl_unique k1 k2 hx1 hy1, hu2, hv2⟩

lemma hex_compact : CompactSpace Hex := by
  rw [← isCompact_iff_compactSpace]
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := ((-1, -1, -9, -9) : ℝ × ℝ × ℝ × ℝ)) (b := (1, 1, 9, 9)))
  · have c1 : IsClosed {q : ℝ × ℝ × ℝ × ℝ | |q.1| ≤ 4 / 5} :=
      isClosed_le (by fun_prop) continuous_const
    have c2 : IsClosed {q : ℝ × ℝ × ℝ × ℝ | 0 ≤ q.2.1} := isClosed_le continuous_const (by fun_prop)
    have c3 : IsClosed {q : ℝ × ℝ × ℝ × ℝ | q.2.1 ≤ 4 / 5} :=
      isClosed_le (by fun_prop) continuous_const
    have c4 : IsClosed {q : ℝ × ℝ × ℝ × ℝ | |q.1| + q.2.1 ≤ 5 / 4} :=
      isClosed_le (by fun_prop) continuous_const
    have c5 : IsClosed {q : ℝ × ℝ × ℝ × ℝ |
        q.2.2.1 ^ 2 = q.2.1 * ((5 - 4 * q.1 - 4 * q.2.1) * (5 + 4 * q.1 - 4 * q.2.1))} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have c6 : IsClosed {q : ℝ × ℝ × ℝ × ℝ |
        q.2.2.2 ^ 2 = (4 - 5 * q.2.1) * ((4 - 5 * q.1) * (4 + 5 * q.1))} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact c1.inter ((c2.inter c3).inter (c4.inter (c5.inter c6)))
  · rintro ⟨x, y, u, v⟩ ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    obtain ⟨x1, x2⟩ := abs_le.1 h1
    have k0 : 0 ≤ (5 - 4 * x - 4 * y) * (5 + 4 * x - 4 * y) := by
      apply mul_nonneg <;> linarith [le_abs_self x, neg_abs_le x]
    have k1 : (5 - 4 * x - 4 * y) * (5 + 4 * x - 4 * y) ≤ 25 := by nlinarith [sq_nonneg x]
    have k2 : u ^ 2 ≤ 9 ^ 2 := by rw [h5]; nlinarith
    have k3 : 0 ≤ (4 - 5 * x) * (4 + 5 * x) := by apply mul_nonneg <;> linarith
    have k4 : (4 - 5 * x) * (4 + 5 * x) ≤ 16 := by nlinarith [sq_nonneg x]
    have k5 : v ^ 2 ≤ 9 ^ 2 := by rw [h6]; nlinarith
    have a2 := abs_le.1 (abs_le_of_sq_le_sq k2 (by norm_num))
    have a3 := abs_le.1 (abs_le_of_sq_le_sq k5 (by norm_num))
    exact ⟨⟨by show -1 ≤ x; linarith, by show -1 ≤ y; linarith, a2.1, a3.1⟩,
      ⟨by show x ≤ 1; linarith, by show y ≤ 1; linarith, a2.2, a3.2⟩⟩

lemma sq_big {T a m n : ℝ} (hT : 1 ≤ T) (hm : 0 ≤ m) (h : m ≤ a) (hn : n ≤ m ^ 2) :
    n ≤ (T * a) ^ 2 := by
  have h1 : m ≤ T * a := by nlinarith
  exact hn.trans (pow_le_pow_left₀ hm h1 2)

/-- The two sides which are chosen by `sideA` and `sideB` are perpendicular, and all other sides are
far away. -/
lemma pick {x y : ℝ} (h1 : |x| ≤ 4 / 5) (h3 : y ≤ 4 / 5) (h4 : |x| + y ≤ 5 / 4) {z : ℍ}
    (e1 : hA z = x * hT z) (e2 : hB z = y * hT z) :
    perp (fa (sideA x y)) (fb (sideB x y)) ∧
      (∀ i ≠ sideA x y, (fa i).N / 16 ≤ (fa i).val z ^ 2) ∧
      ∀ i ≠ sideB x y, (fb i).N / 16 ≤ (fb i).val z ^ 2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := forms e1 e2
  have hT1 := one_le_hT z
  have k1 := le_abs_self x
  have k2 := neg_abs_le x
  have n1 : (fa 0).N = 1 := by simp [fa, Form.N]
  have n2 : (fa 1).N = 7 := by simp [fa, Form.N]; norm_num
  have n3 : (fa 2).N = 7 := by simp [fa, Form.N]; norm_num
  have n4 : (fb 0).N = 9 := by simp [fb, Form.N]; norm_num
  have n5 : (fb 1).N = 9 := by simp [fb, Form.N]; norm_num
  have n6 : (fb 2).N = 9 := by simp [fb, Form.N]; norm_num
  have p01 : perp (fa 0) (fb 1) := by simp [fa, fb, perp]
  have p02 : perp (fa 0) (fb 2) := by simp [fa, fb, perp]
  have p10 : perp (fa 1) (fb 0) := by simp [fa, fb, perp]; norm_num
  have p11 : perp (fa 1) (fb 1) := by simp [fa, fb, perp]; norm_num
  have p20 : perp (fa 2) (fb 0) := by simp [fa, fb, perp]; norm_num
  have p22 : perp (fa 2) (fb 2) := by simp [fa, fb, perp]; norm_num
  have a0 : 1 / 4 ≤ y → (fa 0).N / 16 ≤ (fa 0).val z ^ 2 := fun h => by
    rw [f1, n1]; exact sq_big hT1 (m := 1 / 4) (by norm_num) h (by norm_num)
  have a1 : 7 / 10 ≤ 5 - 4 * x - 4 * y → (fa 1).N / 16 ≤ (fa 1).val z ^ 2 := fun h => by
    rw [f2, n2]; exact sq_big hT1 (by norm_num) h (by norm_num)
  have a2 : 7 / 10 ≤ 5 + 4 * x - 4 * y → (fa 2).N / 16 ≤ (fa 2).val z ^ 2 := fun h => by
    rw [f3, n3]; exact sq_big hT1 (by norm_num) h (by norm_num)
  have b0 : 3 / 4 ≤ 4 - 5 * y → (fb 0).N / 16 ≤ (fb 0).val z ^ 2 := fun h => by
    rw [f4, n4]; exact sq_big hT1 (by norm_num) h (by norm_num)
  have b1 : 3 / 4 ≤ 4 - 5 * x → (fb 1).N / 16 ≤ (fb 1).val z ^ 2 := fun h => by
    rw [f5, n5]; exact sq_big hT1 (by norm_num) h (by norm_num)
  have b2 : 3 / 4 ≤ 4 + 5 * x → (fb 2).N / 16 ≤ (fb 2).val z ^ 2 := fun h => by
    rw [f6, n6]; exact sq_big hT1 (by norm_num) h (by norm_num)
  unfold sideA sideB
  split_ifs with c1 c2 c3 c4 c5 c6
  · linarith
  · exact ⟨p01, fin3_all.2 ⟨fun h => absurd rfl h, fun _ => a1 (by linarith),
      fun _ => a2 (by linarith)⟩, fin3_all.2 ⟨fun _ => b0 (by linarith), fun h => absurd rfl h,
      fun _ => b2 (by linarith)⟩⟩
  · exact ⟨p02, fin3_all.2 ⟨fun h => absurd rfl h, fun _ => a1 (by linarith),
      fun _ => a2 (by linarith)⟩, fin3_all.2 ⟨fun _ => b0 (by linarith),
      fun _ => b1 (by linarith), fun h => absurd rfl h⟩⟩
  · exact ⟨p10, fin3_all.2 ⟨fun _ => a0 (by linarith), fun h => absurd rfl h,
      fun _ => a2 (by linarith)⟩, fin3_all.2 ⟨fun h => absurd rfl h, fun _ => b1 (by linarith),
      fun _ => b2 (by linarith)⟩⟩
  · exact ⟨p11, fin3_all.2 ⟨fun _ => a0 (by linarith), fun h => absurd rfl h,
      fun _ => a2 (by linarith)⟩, fin3_all.2 ⟨fun _ => b0 (by linarith), fun h => absurd rfl h,
      fun _ => b2 (by linarith)⟩⟩
  · exact ⟨p20, fin3_all.2 ⟨fun _ => a0 (by linarith), fun _ => a1 (by linarith),
      fun h => absurd rfl h⟩, fin3_all.2 ⟨fun h => absurd rfl h, fun _ => b1 (by linarith),
      fun _ => b2 (by linarith)⟩⟩
  · exact ⟨p22, fin3_all.2 ⟨fun _ => a0 (by linarith), fun _ => a1 (by linarith),
      fun h => absurd rfl h⟩, fin3_all.2 ⟨fun _ => b0 (by linarith),
      fun _ => b1 (by linarith), fun h => absurd rfl h⟩⟩

lemma sgn_facts (y : ℝ) : sgn y * sgn y = 1 ∧ 0 ≤ sgn y * y := by
  unfold sgn
  split_ifs with h
  · exact ⟨by norm_num, by linarith⟩
  · exact ⟨by norm_num, by push Not at h; linarith⟩

lemma hex_pick (w : Hex) :
    perp (fa (sideA w.1.1 w.1.2.1)) (fb (sideB w.1.1 w.1.2.1)) ∧
      (∀ i ≠ sideA w.1.1 w.1.2.1, (fa i).N / 16 ≤ (fa i).val (hexSheets.p w) ^ 2) ∧
      ∀ i ≠ sideB w.1.1 w.1.2.1, (fb i).N / 16 ≤ (fb i).val (hexSheets.p w) ^ 2 :=
  pick w.2.1 w.2.2.1.2 w.2.2.2.1 (ofKlein_facts (hex_lt w)).2.1
    (ofKlein_facts (hex_lt w)).2.2

/-- the unfolding of the statement -/
def hexUnf (w x : Hex) : ℍ :=
  hexSheets.unf (sideA w.1.1 w.1.2.1) (sideB w.1.1 w.1.2.1) (sgn w.1.2.2.1) (sgn w.1.2.2.2) x

lemma hexUnf_isom (w x y : Hex) (hx : hexSheets.δ w x < 1 / 16) (hy : hexSheets.δ w y < 1 / 16) :
    hexSheets.δ x y = dist (hexUnf w x) (hexUnf w y) := by
  obtain ⟨h1, h2, h3⟩ := hex_pick w
  exact hexSheets.unf_isom h1 h2 h3 (sgn_facts _).1 (sgn_facts _).1 hx hy

lemma hex_nhds (w : Hex) : {x | hexSheets.δ w x < 1 / 16} ∈ nhds w :=
  hexSheets.δ_nhds w (by norm_num)

lemma hex_onto (w : Hex) : ∃ r > 0, ∀ q ∈ ball (hexUnf w w) r, ∃ x, hexUnf w x = q ∧
    hexSheets.δ w x = dist (hexUnf w w) q := by
  obtain ⟨k1, k2, k3⟩ := hex_pick w
  have a1 : 0 ≤ sgn w.1.2.2.1 * hexSheets.Y w := (sgn_facts w.1.2.2.1).2
  have a2 : 0 ≤ sgn w.1.2.2.2 * hexSheets.Z w := (sgn_facts w.1.2.2.2).2
  have b1 : ∀ i ≠ sideA w.1.1 w.1.2.1, (fa i).val (hexSheets.p w) ≠ 0 := by
    intro i hi h
    have h1 := k2 i hi
    have h2 := faN i
    rw [h] at h1
    linarith
  have b2 : ∀ i ≠ sideB w.1.1 w.1.2.1, (fb i).val (hexSheets.p w) ≠ 0 := by
    intro i hi h
    have h1 := k3 i hi
    have h2 := fbN i
    rw [h] at h1
    linarith
  exact hexSheets.unf_onto k1 b1 b2 (sgn_facts w.1.2.2.1).1 (sgn_facts w.1.2.2.2).1 a1 a2

/-- The explicit distance is a metric of curvature `-1`, with the topology of `ℝ⁴`. -/
lemma exists_metric : ∃ _ : MetricSpace Surface,
    (∀ q q' : Surface, dist q q' = surfaceDist q q') ∧ Nonempty (Surface ≃ₜ Hex) ∧
      HasCurvatureNegOne Surface := by
  have := hex_compact
  have h0 : ∀ x y, 0 ≤ hexSheets.δ x y := fun x y =>
    Real.arcosh_nonneg (hexSheets.one_le_C x y)
  have hu : ∀ w : Hex, ∃ e : Hex → ℍ, ∀ x y, hexSheets.δ w x < 1 / 16 →
      hexSheets.δ w y < 1 / 16 → hexSheets.δ x y = dist (e x) (e y) :=
    fun w => ⟨hexUnf w, fun x y => hexUnf_isom w x y⟩
  have hl : ∀ w : Hex, ∃ U ∈ nhds w, ∃ e : Hex → ℍ,
      (∀ x ∈ U, ∀ y ∈ U, hexSheets.δ x y = dist (e x) (e y)) ∧
      ∃ r > 0, ∀ q ∈ ball (e w) r, ∃ x, e x = q ∧ hexSheets.δ w x = dist (e w) q :=
    fun w => ⟨_, hex_nhds w, hexUnf w, fun x hx y hy => hexUnf_isom w x y hx hy, hex_onto w⟩
  obtain ⟨i, h1, h2, h3⟩ := metrize toS (by norm_num) hexSheets.δ_cont h0 hexSheets.δ_zero
    hexSheets.δ_symm hu hl
  exact ⟨i, h1, h2, h3⟩

/-! ### The numerical atlas -/

lemma grid {M : ℕ} (hM : 0 < M) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ M / 625) :
    ∃ i < M, |t - (2 * (i : ℝ) + 1) / 1250| ≤ 1 / 1250 := by
  have a1 := Nat.floor_le (show 0 ≤ t * 625 by positivity)
  have a2 := Nat.lt_floor_add_one (t * 625)
  by_cases h : ⌊t * 625⌋₊ < M
  · refine ⟨_, h, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · push Not at h
    have h2 : (M : ℝ) ≤ ⌊t * 625⌋₊ := by exact_mod_cast h
    refine ⟨M - 1, by omega, ?_⟩
    rw [Nat.cast_sub hM, abs_le]
    push_cast
    constructor <;> linarith

lemma hex_bound' {x y : ℝ} (h1 : |x| ≤ 4 / 5) (h2 : 0 ≤ y) (h3 : y ≤ 4 / 5)
    (h4 : |x| + y ≤ 5 / 4) : x ^ 2 + y ^ 2 ≤ 337 / 400 := by
  rw [← sq_abs x]
  have h0 := abs_nonneg x
  generalize |x| = u at *
  by_cases h : u + y ≤ 4 / 5
  · nlinarith [mul_nonneg h0 h2]
  · push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]

/-- Points with nearby Klein coordinates are close. -/
lemma klein_close {x y x' y' : ℝ} (h : x ^ 2 + y ^ 2 ≤ 337 / 400) (h' : x' ^ 2 + y' ^ 2 ≤ 337 / 400)
    (hx : |x - x'| ≤ 1 / 1250) (hy : |y - y'| ≤ 1 / 1250) {z w : ℍ} (a1 : hA z = x * hT z)
    (a2 : hB z = y * hT z) (b1 : hA w = x' * hT w) (b2 : hB w = y' * hT w) :
    dist z w < 1 / 128 := by
  by_contra hcon
  push Not at hcon
  have h1 := cosh_mono (by norm_num) hcon
  have h2 : (1 : ℝ) / 128 ≤ Real.sinh (1 / 128) := Real.self_le_sinh_iff.2 (by norm_num)
  have h3 := Real.cosh_sq (1 / 128)
  have h4 := Real.one_le_cosh (1 / 128 : ℝ)
  have k1 := hyp z
  have k2 := hyp w
  have e := cosh_eq z w
  rw [a1, a2, b1, b2] at e
  rw [a1, a2] at k1
  rw [b1, b2] at k2
  have m1 : hT z ^ 2 * (1 - x ^ 2 - y ^ 2) = 1 := by linear_combination k1
  have m2 : hT w ^ 2 * (1 - x' ^ 2 - y' ^ 2) = 1 := by linear_combination k2
  have m3 : hT z ^ 2 ≤ 400 / 63 := by nlinarith [sq_nonneg (hT z)]
  have m4 : hT w ^ 2 ≤ 400 / 63 := by nlinarith [sq_nonneg (hT w)]
  have m5 : hT z ^ 2 * hT w ^ 2 ≤ 400 / 63 * (400 / 63) :=
    mul_le_mul m3 m4 (sq_nonneg _) (by norm_num)
  have d1 : (x - x') ^ 2 ≤ (1 / 1250) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have d2 : (y - y') ^ 2 ≤ (1 / 1250) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have e2 : Real.cosh (dist z w) ^ 2 = 1 + hT z ^ 2 * hT w ^ 2 *
      ((x - x') ^ 2 + (y - y') ^ 2 - (x * y' - y * x') ^ 2) := by
    rw [e]
    linear_combination (hT w ^ 2 * (1 - x' ^ 2 - y' ^ 2)) * m1 + m2
  have e3 : hT z ^ 2 * hT w ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2 - (x * y' - y * x') ^ 2) ≤
      400 / 63 * (400 / 63) * (2 * (1 / 1250) ^ 2) := by
    calc _ ≤ hT z ^ 2 * hT w ^ 2 * (2 * (1 / 1250) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [sq_nonneg (x * y' - y * x')]
      _ ≤ _ := mul_le_mul_of_nonneg_right m5 (by norm_num)
  have e4 : Real.cosh (1 / 128) ^ 2 ≤ Real.cosh (dist z w) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have e5 : ((1 : ℝ) / 128) ^ 2 ≤ Real.sinh (1 / 128) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h2 2
  norm_num at e3 e5
  linarith

lemma sign_choice (u : ℝ) : ∃ a : ℕ, a < 2 ∧ ∀ r : ℝ, 0 ≤ r → 0 ≤ u * ((-1) ^ a * r) := by
  rcases le_total 0 u with h | h
  · exact ⟨0, by norm_num, fun r hr => by rw [pow_zero, one_mul]; exact mul_nonneg h hr⟩
  · exact ⟨1, by norm_num, fun r hr => by nlinarith⟩

/-- The discs of radius `R / 2 = 1/128` around the centres cover the surface. -/
lemma cover (q : Surface) : ∃ j < 2000000, surfaceDist q (centre j) < 1 / 128 := by
  obtain ⟨x1, x2⟩ := abs_le.1 q.hx
  obtain ⟨i, hi, hi'⟩ := grid (M := 1000) (t := q.x + 4 / 5) (by norm_num) (by linarith)
    (by norm_num; linarith)
  obtain ⟨l, hl, hl'⟩ := grid (M := 500) (t := q.y) (by norm_num) q.hy.1
    (by norm_num; linarith [q.hy.2])
  obtain ⟨a, ha, ha'⟩ := sign_choice q.u
  obtain ⟨b, hb, hb'⟩ := sign_choice q.v
  obtain ⟨k, hk⟩ : ∃ k, k = i + 1000 * (l + 500 * (a + 2 * b)) := ⟨_, rfl⟩
  have k1 : k % 1000 = i := by omega
  have k2 : k / 1000 % 500 = l := by omega
  have k3 : k / 500000 = a + 2 * b := by omega
  have k4 : k / 1000000 = b := by omega
  refine ⟨k, by omega, ?_⟩
  have gx : (centre k).x = (2 * (i : ℝ) + 1) / 1250 - 4 / 5 := by
    show gridX k = _
    unfold gridX; rw [k1]
  have gy : (centre k).y = min ((2 * (l : ℝ) + 1) / 1250) (5 / 4 - |(centre k).x|) := by
    show gridY k = min _ (5 / 4 - |gridX k|)
    unfold gridY; rw [k2]
  have dx : |q.x - (centre k).x| ≤ 1 / 1250 := by
    rw [gx, show q.x - ((2 * (i : ℝ) + 1) / 1250 - 4 / 5) =
      q.x + 4 / 5 - (2 * (i : ℝ) + 1) / 1250 by ring]
    exact hi'
  have dy : |q.y - (centre k).y| ≤ 1 / 1250 := by
    obtain ⟨l1, l2⟩ := abs_le.1 hl'
    have h1 := abs_sub_abs_le_abs_sub (centre k).x q.x
    rw [abs_sub_comm] at h1
    have h2 := q.hxy
    rw [abs_le, gy]
    constructor
    · linarith [min_le_left ((2 * (l : ℝ) + 1) / 1250) (5 / 4 - |(centre k).x|)]
    · have : q.y - 1 / 1250 ≤ min ((2 * (l : ℝ) + 1) / 1250) (5 / 4 - |(centre k).x|) := by
        apply le_min <;> linarith
      linarith
  have su : 0 ≤ q.u * (centre k).u := by
    show 0 ≤ q.u * ((-1) ^ (k / 500000) * _)
    rw [k3, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    exact ha' _ (Real.sqrt_nonneg _)
  have sv : 0 ≤ q.v * (centre k).v := by
    show 0 ≤ q.v * ((-1) ^ (k / 1000000) * _)
    rw [k4]
    exact hb' _ (Real.sqrt_nonneg _)
  generalize centre k = p at *
  obtain ⟨-, a1, a2⟩ := ofKlein_facts (hex_bound q.hx q.hy.1 q.hy.2 q.hxy)
  obtain ⟨-, b1, b2⟩ := ofKlein_facts (hex_bound p.hx p.hy.1 p.hy.2 p.hxy)
  have hdist := klein_close (hex_bound' q.hx q.hy.1 q.hy.2 q.hxy)
    (hex_bound' p.hx p.hy.1 p.hy.2 p.hxy) dx dy a1 a2 b1 b2
  have hC : coshDist q p = Real.cosh (dist q.pt p.pt) := by
    unfold coshDist cross
    rw [if_pos su, if_pos sv, add_zero, add_zero]
  unfold surfaceDist
  rw [hC, Real.arcosh_cosh dist_nonneg]
  exact (min_le_left _ _).trans_lt hdist

lemma chart_self (w : Surface) : chart w w = I := by
  have h : unfoldAt w w = w.pt := by
    unfold unfoldAt
    rw [if_neg (not_lt.2 (sgn_facts _).2), if_neg (not_lt.2 (sgn_facts _).2)]
  unfold chart
  rw [h, toI_self]

/-- The data of an atlas. -/
def Atlas.toData {M : Type*} [MetricSpace M] (D : Atlas M) : AtlasData M where
  d := dist
  N := D.N
  p := D.p
  e := D.e
  R := D.R
  ε := D.ε
  s := D.s

lemma toData_loc {M : Type*} [MetricSpace M] (D : Atlas M) (j : ℕ) (x : M)
    (k : Fin 7 ⊕ (Fin D.N × Fin 4)) : D.toData.loc j x k = D.loc j x k := by
  rcases k with k | ⟨i, k⟩ <;> rfl

lemma toData_embedding {M : Type*} [MetricSpace M] (D : Atlas M) :
    D.toData.embedding = D.embedding := by
  funext x
  show WithLp.toLp 2 _ = WithLp.toLp 2 _
  congr 1
  funext q
  exact congrArg (fun t : ℝ => D.s * D.ρ q.1 x *
    (if q.2.2 = 0 then Real.cos (t / D.s) else Real.sin (t / D.s))) (toData_loc D q.1 x q.2.1)

section
variable [MetricSpace Surface] (hd : ∀ q q' : Surface, dist q q' = surfaceDist q q')
include hd

lemma chart_isom (w x y : Surface) (hx : dist x w < 1 / 32) (hy : dist y w < 1 / 32) :
    dist (chart w x) (chart w y) = dist x y := by
  have key : ∀ u : Surface, dist u w < 1 / 32 →
      hexSheets.δ (toS.symm w) (toS.symm u) < 1 / 16 := by
    intro u hu
    rw [dist_comm, hd] at hu
    have h1 : min (hexSheets.δ (toS.symm w) (toS.symm u)) (1 / 16) < 1 / 32 := hu
    rcases min_lt_iff.1 h1 with h | h
    · linarith
    · norm_num at h
  have h1 := hexUnf_isom _ _ _ (key x hx) (key y hy)
  have h2 : dist (chart w x) (chart w y) = hexSheets.δ (toS.symm x) (toS.symm y) := by
    rw [h1]; exact toI_dist _ _ _
  have h3 : dist x y = min (hexSheets.δ (toS.symm x) (toS.symm y)) (1 / 16) := hd x y
  have h4 := dist_triangle_right x y w
  rw [h2, h3]
  rw [h3] at h4
  rcases min_lt_iff.1 (h4.trans_lt (show dist x w + dist y w < 1 / 16 by linarith)) with h | h
  · rw [min_eq_left h.le]
  · exact absurd h (lt_irrefl _)

/-- The numerical data of the statement define an atlas. -/
def numAtlas : Atlas Surface where
  N := 2000000
  p := centre
  e := fun k => chart (centre k)
  R := 1 / 64
  ε := 1 / 64000000
  s := 1 / 10 ^ 13
  R_pos := by norm_num
  R_small := by
    have h1 := cosh_le (a := 1 / 64) (by norm_num) (by norm_num)
    have h2 := Real.one_le_cosh (1 / 64 : ℝ)
    norm_num at h1
    nlinarith
  e_center := fun j _ => chart_self _
  e_isom := by
    intro j _ x hx y hy
    rw [mem_ball] at hx hy
    exact chart_isom hd _ x y (by linarith) (by linarith)
  cover := by
    intro x
    obtain ⟨j, hj, h⟩ := cover x
    refine ⟨j, hj, ?_⟩
    rw [hd]
    linarith
  ε_pos := by norm_num
  ε_small := by
    intro j hj
    have h1 : ∀ i ∈ range (j + 1), (if dist (centre i) (centre j) < 2 * (1 / 64) then
        hT (chart (centre j) (centre i)) ^ 2 + hA (chart (centre j) (centre i)) ^ 2 +
          hB (chart (centre j) (centre i)) ^ 2 else 0) ≤ (2 : ℝ) := by
      intro i _
      split_ifs with h
      · have h2 : hT (chart (centre j) (centre i)) = Real.cosh (dist (centre i) (centre j)) := by
          rw [← cosh_I, ← chart_self (centre j),
            chart_isom hd _ _ _ (by linarith) (by rw [dist_self]; norm_num)]
        have h3 := hyp (chart (centre j) (centre i))
        have h4 := cosh_mono dist_nonneg h.le
        have h5 := cosh_le (a := 2 * (1 / 64)) (by norm_num) (by norm_num)
        have h6 := one_le_hT (chart (centre j) (centre i))
        rw [← h2] at h4
        norm_num at h5
        nlinarith
      · norm_num
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : ((j + 1 : ℕ) : ℝ) ≤ 2000000 := by exact_mod_cast hj
    linarith
  s_pos := by norm_num
  s_small := by norm_num
  s_deriv := by
    intro t
    have h1 := angle_deriv_le t
    have h2 : deriv (angle (1 / 64)) t ^ 2 ≤ 400000 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    push_cast
    linarith

lemma numAtlas_data : (numAtlas hd).toData = surfaceAtlas := by
  have : (dist : Surface → Surface → ℝ) = surfaceDist := by
    funext q q'; exact hd q q'
  unfold Atlas.toData numAtlas surfaceAtlas
  rw [this]

lemma num_embedding [CompactSpace Surface] (hK : HasCurvatureNegOne Surface) :
    IsSmoothIsometricEmbedding surfaceAtlas.embedding := by
  have h := emb_embedding hK (numAtlas hd)
  rw [← toData_embedding] at h
  rw [← numAtlas_data hd]
  exact h

end

/-- the dimension of the target -/
lemma index_card : Fintype.card surfaceAtlas.Index = 32000028000000 := by
  show Fintype.card (Fin 2000000 × (Fin 7 ⊕ (Fin 2000000 × Fin 4)) × Fin 2) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_prod]
  simp only [Fintype.card_fin]

/-! ### The triangulation

Each of the four hexagons is divided into 12 triangles by joining its centre with the 6 corners and
with the midpoints of the 6 sides. The points on the boundary are numbered by `Fin 12`,
counterclockwise: `2 k` is the midpoint of side `k`, `2 k + 1` is the corner between the sides `k`
and `k + 1`. The sides `0, 2, 4` have the first colour, the sides `1, 3, 5` the second one. There are
`22 = 6 + 12 + 4` vertices: a corner belongs to all four hexagons, a midpoint to two of them. -/

/-- the vertices: corners, midpoints of sides, centres -/
abbrev VV : Type := Fin 6 ⊕ (Fin 6 × Bool) ⊕ (Bool × Bool)
/-- the triangles: a sheet and a number of a sector -/
abbrev FF : Type := (Bool × Bool) × Fin 12

/-- the number of the side or the corner -/
def half (n : Fin 12) : Fin 6 := ⟨n.1 / 2, by omega⟩

/-- the label of the midpoint of side `k` on the sheet `(σ, τ)`: a side of the first colour is
common to the sheets which differ in `σ` -/
def lab (σ τ : Bool) (k : Fin 6) : Bool := if k.1 % 2 = 0 then τ else σ

/-- the boundary points of the hexagon on the sheet `(σ, τ)` -/
def bd (σ τ : Bool) (n : Fin 12) : VV :=
  if n.1 % 2 = 1 then .inl (half n) else .inr (.inl (half n, lab σ τ (half n)))

/-- the triangles, oriented -/
def tri (f : FF) : Fin 3 → VV :=
  ![.inr (.inr f.1), bd f.1.1 f.1.2 (if f.1.1 = f.1.2 then f.2 else f.2 + 1),
    bd f.1.1 f.1.2 (if f.1.1 = f.1.2 then f.2 + 1 else f.2)]

/-- the neighbour of a triangle across an edge -/
def opp (d : FF × Fin 3) : FF × Fin 3 :=
  if d.2 = 1 then
    ((if ((d.1.2.1 + 1) / 2) % 2 = 0 then (!d.1.1.1, d.1.1.2) else (d.1.1.1, !d.1.1.2), d.1.2), 1)
  else if (d.2 = 0) = (d.1.1.1 = d.1.1.2) then ((d.1.1, d.1.2 - 1), if d.2 = 0 then 2 else 0)
  else ((d.1.1, d.1.2 + 1), if d.2 = 0 then 2 else 0)

/-- the next triangle around the vertex `d` -/
def nx (d : FF × Fin 3) : FF × Fin 3 := opp (d.1, d.2 + 2)

/-- one triangle at each vertex -/
def base : VV → FF × Fin 3
  | .inl k => (((true, true), ⟨2 * k.1 + 1, by omega⟩), 1)
  | .inr (.inl (k, s)) => (((s, s), ⟨2 * k.1, by omega⟩), 1)
  | .inr (.inr f) => ((f, 0), 0)

lemma tri_inj : ∀ (f : FF) (i j : Fin 3), tri f i = tri f j → i = j := by decide +kernel

lemma tri_ne : ∀ f g : FF, (∀ i, ∃ j, tri g j = tri f i) → f = g := by decide +kernel

lemma tri_opp : ∀ (f : FF) (i : Fin 3), tri (opp (f, i)).1 (opp (f, i)).2 = tri f (i + 1) ∧
    tri (opp (f, i)).1 ((opp (f, i)).2 + 1) = tri f i := by decide +kernel

lemma tri_dart : ∀ d e : FF × Fin 3, tri d.1 d.2 = tri e.1 e.2 →
    tri d.1 (d.2 + 1) = tri e.1 (e.2 + 1) → d = e := by decide +kernel

lemma tri_base1 : ∀ d : FF × Fin 3, ∃ m : Fin 12, nx^[m.1] (base (tri d.1 d.2)) = d := by
  decide +kernel

lemma tri_base2 : ∀ d : FF × Fin 3, ∃ m : Fin 12, nx^[m.1] d = base (tri d.1 d.2) := by
  decide +kernel

lemma tri_base : ∀ v : VV, tri (base v).1 (base v).2 = v := by decide +kernel

lemma tri_c0 : ∀ g : Bool × Bool, ∃ j : Fin 3, tri (g, 0) j = .inl 0 := by decide +kernel

/-- The triangulated surface with 22 vertices and 48 triangles. -/
def KK : TriangulatedSurface VV FF where
  t := tri
  vertices_ne := fun f i j h => tri_inj f i j h
  triangles_ne := by
    intro f g h
    apply tri_ne
    intro i
    have h1 : tri f i ∈ Set.range (tri g) := by
      have h2 : Set.range (tri f) = Set.range (tri g) := h
      rw [← h2]; exact ⟨i, rfl⟩
    exact h1
  edges := by
    intro f i
    refine ⟨opp (f, i), tri_opp f i, ?_⟩
    rintro e ⟨h1, h2⟩
    obtain ⟨k1, k2⟩ := tri_opp f i
    exact tri_dart _ _ (h1.trans k1.symm) (h2.trans k2.symm)
  links := by
    intro d e h
    have step : ∀ d : FF × Fin 3, tri (nx d).1 (nx d).2 = tri d.1 d.2 ∧
        tri (nx d).1 ((nx d).2 + 1) = tri d.1 (d.2 + 2) := by
      intro d
      obtain ⟨k1, k2⟩ := tri_opp d.1 (d.2 + 2)
      refine ⟨k1.trans ?_, k2⟩
      rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
    have iter : ∀ (m : ℕ) (d : FF × Fin 3), Relation.ReflTransGen (fun d e : FF × Fin 3 =>
        tri e.1 e.2 = tri d.1 d.2 ∧ tri e.1 (e.2 + 1) = tri d.1 (d.2 + 2)) d (nx^[m] d) := by
      intro m
      induction m with
      | zero => intro d; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro d
        rw [Function.iterate_succ_apply']
        exact (ih d).tail (step _)
    obtain ⟨m, hm⟩ := tri_base2 d
    obtain ⟨m', hm'⟩ := tri_base1 e
    have h1 := iter m d
    have h2 := iter m' (base (tri e.1 e.2))
    rw [hm] at h1
    rw [hm', ← h] at h2
    exact h1.trans h2
  connected := by
    rintro S ⟨v0, hv0⟩ hS
    have hS' : ∀ f i j, tri f i ∈ S → tri f j ∈ S := by
      intro f i j h
      have h1 := hS f _ h
      have h2 := hS f _ h1
      have h3 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
      rcases h3 i j with rfl | rfl | rfl
      · exact h
      · exact h1
      · exact h2
    have to0 : (.inl 0 : VV) ∈ S := by
      rw [← tri_base v0] at hv0
      have h1 : tri ((base v0).1.1, 0) 0 ∈ S := hS' (base v0).1 _ 0 hv0
      obtain ⟨j, hj⟩ := tri_c0 (base v0).1.1
      rw [← hj]
      exact hS' _ _ j h1
    rw [Set.eq_univ_iff_forall]
    intro v
    obtain ⟨j, hj⟩ := tri_c0 (base v).1.1
    rw [← hj] at to0
    have h1 : tri (base v).1 0 ∈ S := hS' ((base v).1.1, 0) _ 0 to0
    rw [← tri_base v]
    exact hS' _ _ _ h1

/-! ### Barycentric coordinates in the hexagon

Coordinates `X = 40 x`, `Y = 40 y - 16`; the centre is the origin. The 12 boundary points, the
determinants of pairs of them, and the six linear functions which define the hexagon have integral
values, and their combinatorics is checked by computation. -/

/-- first coordinates of the 12 boundary points -/
def bxZ : Fin 12 → ℤ := ![0, 32, 32, 32, 25, 18, 0, -18, -25, -32, -32, -32]
/-- second coordinates of the 12 boundary points -/
def byZ : Fin 12 → ℤ := ![-16, -16, -7, 2, 9, 16, 16, 16, 9, 2, -7, -16]
/-- determinants of two boundary points -/
def dz (m n : Fin 12) : ℤ := bxZ m * byZ n - byZ m * bxZ n
/-- the side `k` is `cz k + pz k * X + qz k * Y = 0` -/
def cz : Fin 6 → ℤ := ![16, 32, 34, 16, 34, 32]
/-- coefficient of `X` -/
def pz : Fin 6 → ℤ := ![0, -1, -1, 0, 1, 1]
/-- coefficient of `Y` -/
def qz : Fin 6 → ℤ := ![1, 0, -1, -1, -1, 0]
/-- values of the side functions at the boundary points -/
def lz (k : Fin 6) (m : Fin 12) : ℤ := cz k + pz k * bxZ m + qz k * byZ m
/-- the side functions -/
def ls (k : Fin 6) (X Y : ℝ) : ℝ := cz k + pz k * X + qz k * Y

/-- midpoint of side `k` -/
def mid (k : Fin 6) : Fin 12 := ⟨2 * k.1, by omega⟩
/-- corner after side `k` -/
def cor (k : Fin 6) : Fin 12 := ⟨2 * k.1 + 1, by omega⟩

lemma dz_pos : ∀ n, 0 < dz n (n + 1) := by decide +kernel
lemma dz_two : ∀ m, 0 ≤ dz (m - 1) (m + 1) := by decide +kernel
lemma dz_far : ∀ m n, m ≠ n → m ≠ n + 1 → (dz (m - 1) n ≤ 0 ∧ dz (m - 1) (n + 1) ≤ 0) ∨
    (dz n (m + 1) ≤ 0 ∧ dz (n + 1) (m + 1) ≤ 0) := by decide +kernel
lemma lz_nonneg : ∀ k m, 0 ≤ lz k m := by decide +kernel
lemma cz_pos : ∀ k, 0 < cz k := by decide +kernel
lemma lz_mid : ∀ k j, k ≠ j → 0 < lz k (mid j) := by decide +kernel
lemma lz_side : ∀ n : Fin 12, ∃ j j' : Fin 6, j.1 % 2 ≠ j'.1 % 2 ∧ lz j n = 0 ∧ lz j (n + 1) = 0 ∧
    ((n = mid j ∧ lz j' (n + 1) = 0) ∨ (n + 1 = mid j ∧ lz j' n = 0)) := by decide +kernel

/-- the piecewise linear function which is `1` at the boundary point `m` and `0` at the centre and
at the other boundary points -/
def hat (m : Fin 12) (X Y : ℝ) : ℝ :=
  max 0 (min ((bxZ (m - 1) * Y - byZ (m - 1) * X) / dz (m - 1) m)
    ((byZ (m + 1) * X - bxZ (m + 1) * Y) / dz m (m + 1)))

lemma hat_nonneg (m : Fin 12) (X Y : ℝ) : 0 ≤ hat m X Y := le_max_left _ _

/-- The values of the functions `hat m` in the sector `n`. -/
lemma hat_eq (n : Fin 12) {b c X Y : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hX : X = b * bxZ n + c * bxZ (n + 1)) (hY : Y = b * byZ n + c * byZ (n + 1)) (m : Fin 12) :
    hat m X Y = if m = n then b else if m = n + 1 then c else 0 := by
  have e1 : (bxZ (m - 1) * Y - byZ (m - 1) * X : ℝ) = b * dz (m - 1) n + c * dz (m - 1) (n + 1) := by
    rw [hX, hY]; unfold dz; push_cast; ring
  have e2 : (byZ (m + 1) * X - bxZ (m + 1) * Y : ℝ) = b * dz n (m + 1) + c * dz (n + 1) (m + 1) := by
    rw [hX, hY]; unfold dz; push_cast; ring
  have p1 : (0 : ℝ) < dz m (m + 1) := by exact_mod_cast dz_pos m
  have p2 : (0 : ℝ) < dz (m - 1) m := by
    have := dz_pos (m - 1)
    rw [sub_add_cancel] at this
    exact_mod_cast this
  have p3 : (0 : ℝ) ≤ dz (m - 1) (m + 1) := by exact_mod_cast dz_two m
  have z0 : ∀ k : Fin 12, (dz k k : ℝ) = 0 := by intro k; unfold dz; push_cast; ring
  unfold hat
  rw [e1, e2]
  split_ifs with h1 h2
  · subst h1
    rw [z0, mul_zero, add_zero, mul_div_cancel_right₀ _ p1.ne', min_eq_right, max_eq_right hb]
    rw [le_div_iff₀ p2]
    nlinarith [mul_nonneg hc p3]
  · have h3 : n = m - 1 := by rw [h2, add_sub_cancel_right]
    rw [← h2, h3, z0, mul_zero, zero_add, mul_div_cancel_right₀ _ p2.ne', min_eq_left,
      max_eq_right hc]
    rw [le_div_iff₀ p1]
    nlinarith [mul_nonneg hb p3]
  · apply max_eq_left
    rcases dz_far m n h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h3' : (dz (m - 1) n : ℝ) ≤ 0 := by exact_mod_cast h3
      have h4' : (dz (m - 1) (n + 1) : ℝ) ≤ 0 := by exact_mod_cast h4
      exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by nlinarith) p2.le)
    · have h3' : (dz n (m + 1) : ℝ) ≤ 0 := by exact_mod_cast h3
      have h4' : (dz (n + 1) (m + 1) : ℝ) ≤ 0 := by exact_mod_cast h4
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by nlinarith) p1.le)

/-- the value of a side function in terms of barycentric coordinates in a sector -/
lemma ls_eq (n : Fin 12) (k : Fin 6) {a b c X Y : ℝ} (h1 : a + b + c = 1)
    (hX : X = b * bxZ n + c * bxZ (n + 1)) (hY : Y = b * byZ n + c * byZ (n + 1)) :
    ls k X Y = a * cz k + b * lz k n + c * lz k (n + 1) := by
  have h2 : a = 1 - b - c := by linarith
  rw [h2, hX, hY]; unfold ls lz; push_cast; ring

/-- Every point of the hexagon is in one of the 12 sectors. -/
lemma sector {X Y : ℝ} (h : ∀ k, 0 ≤ ls k X Y) : ∃ (n : Fin 12) (a b c : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a + b + c = 1 ∧ X = b * bxZ n + c * bxZ (n + 1) ∧ Y = b * byZ n + c * byZ (n + 1) := by
  set H : Fin 12 → ℝ := fun m => bxZ m * Y - byZ m * X with hH
  have hn : ∃ n, 0 ≤ H n ∧ H (n + 1) ≤ 0 := by
    have key : ∀ m : Fin 12, 0 ≤ H m → H (m + 6) ≤ 0 → ∃ n, 0 ≤ H n ∧ H (n + 1) ≤ 0 := by
      intro m h0 h6
      by_contra hcon
      push Not at hcon
      have h1 := hcon _ h0
      have h2 := hcon _ h1.le
      have h3 := hcon _ h2.le
      have h4 := hcon _ h3.le
      have h5 := hcon _ h4.le
      have h7 := hcon _ h5.le
      rw [add_assoc, add_assoc, add_assoc, add_assoc, add_assoc,
        show (1 : Fin 12) + (1 + (1 + (1 + (1 + 1)))) = 6 from rfl] at h7
      linarith
    have k0 : H 0 = 16 * X := by simp [hH, bxZ, byZ]
    have k6 : H 6 = -16 * X := by simp [hH, bxZ, byZ]
    rcases le_total 0 X with hx | hx
    · exact key 0 (by rw [k0]; linarith) (by rw [zero_add, k6]; linarith)
    · exact key 6 (by rw [k6]; linarith) (by rw [show (6 : Fin 12) + 6 = 0 from rfl, k0]; linarith)
  obtain ⟨n, h1, h2⟩ := hn
  have hd : (0 : ℝ) < dz n (n + 1) := by exact_mod_cast dz_pos n
  have eX : X = -H (n + 1) / dz n (n + 1) * bxZ n + H n / dz n (n + 1) * bxZ (n + 1) := by
    field_simp
    simp only [hH, dz]; push_cast; ring
  have eY : Y = -H (n + 1) / dz n (n + 1) * byZ n + H n / dz n (n + 1) * byZ (n + 1) := by
    field_simp
    simp only [hH, dz]; push_cast; ring
  refine ⟨n, 1 - -H (n + 1) / dz n (n + 1) - H n / dz n (n + 1), _, _, ?_,
    div_nonneg (by linarith) hd.le, div_nonneg h1 hd.le, by ring, eX, eY⟩
  obtain ⟨j, -, -, l1, l2, -⟩ := lz_side n
  have e := ls_eq n j (a := 1 - -H (n + 1) / dz n (n + 1) - H n / dz n (n + 1)) (by ring) eX eY
  rw [l1, l2, Int.cast_zero, mul_zero, mul_zero, add_zero, add_zero] at e
  have hj := h j
  rw [e] at hj
  have hc : (0 : ℝ) < cz j := by exact_mod_cast cz_pos j
  exact nonneg_of_mul_nonneg_left hj hc

/-- the barycentric coordinate of the centre -/
def gam (X Y : ℝ) : ℝ := 1 - ∑ m, hat m X Y

lemma sum_two (n : Fin 12) (b c : ℝ) (f : Fin 12 → ℝ) :
    ∑ m, (if m = n then b else if m = n + 1 then c else 0) * f m = b * f n + c * f (n + 1) := by
  have h : ∀ m, (if m = n then b else if m = n + 1 then c else 0) * f m =
      (if m = n then b * f m else 0) + (if m = n + 1 then c * f m else 0) := by
    intro m
    have hne : n ≠ n + 1 := by revert n; decide
    by_cases h1 : m = n
    · subst h1; simp [hne]
    · simp [h1]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma gam_eq (n : Fin 12) {a b c X Y : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a + b + c = 1)
    (hX : X = b * bxZ n + c * bxZ (n + 1)) (hY : Y = b * byZ n + c * byZ (n + 1)) :
    gam X Y = a := by
  unfold gam
  have := sum_two n b c fun _ => 1
  simp only [mul_one] at this
  simp only [hat_eq n hb hc hX hY, this]
  linarith

/-- All global facts about the barycentric coordinates. -/
lemma bary {X Y : ℝ} (h : ∀ k, 0 ≤ ls k X Y) :
    0 ≤ gam X Y ∧ X = ∑ m, hat m X Y * bxZ m ∧ Y = ∑ m, hat m X Y * byZ m ∧
    (∃ n, ∀ m, hat m X Y ≠ 0 → m = n ∨ m = n + 1) ∧
    (∀ k, ls k X Y = 0 → gam X Y = 0 ∧ ∀ j, k ≠ j → hat (mid j) X Y = 0) ∧
    ∀ p : ℕ, p < 2 → (∀ k : Fin 6, k.1 % 2 = p → ls k X Y ≠ 0) →
      gam X Y ≠ 0 ∨ ∃ j : Fin 6, j.1 % 2 ≠ p ∧ hat (mid j) X Y ≠ 0 := by
  obtain ⟨n, a, b, c, ha, hb, hc, h1, hX, hY⟩ := sector h
  have hh := hat_eq n hb hc hX hY
  have hg := gam_eq n hb hc h1 hX hY
  have hl := fun k => ls_eq n k h1 hX hY
  rw [hg]
  refine ⟨ha, ?_, ?_, ⟨n, ?_⟩, ?_, ?_⟩
  · simp only [hh]; rw [sum_two n b c fun m => (bxZ m : ℝ)]; exact hX
  · simp only [hh]; rw [sum_two n b c fun m => (byZ m : ℝ)]; exact hY
  · intro m hm
    rw [hh] at hm
    by_contra hcon
    push Not at hcon
    rw [if_neg hcon.1, if_neg hcon.2] at hm
    exact hm rfl
  · intro k hk
    rw [hl] at hk
    have c1 : (0 : ℝ) < cz k := by exact_mod_cast cz_pos k
    have c2 : (0 : ℝ) ≤ lz k n := by exact_mod_cast lz_nonneg k n
    have c3 : (0 : ℝ) ≤ lz k (n + 1) := by exact_mod_cast lz_nonneg k (n + 1)
    have m1 := mul_nonneg ha c1.le
    have m2 := mul_nonneg hb c2
    have m3 := mul_nonneg hc c3
    refine ⟨(mul_eq_zero.1 (show a * (cz k : ℝ) = 0 by linarith)).resolve_right c1.ne', ?_⟩
    intro j hj
    have c4 : (lz k (mid j) : ℝ) ≠ 0 := by exact_mod_cast (lz_mid k j hj).ne'
    rw [hh]
    split_ifs with q1 q2
    · rw [← q1] at m2 m3 hk
      exact (mul_eq_zero.1 (show b * (lz k (mid j) : ℝ) = 0 by linarith)).resolve_right c4
    · rw [← q2] at m3 hk
      exact (mul_eq_zero.1 (show c * (lz k (mid j) : ℝ) = 0 by linarith)).resolve_right c4
    · rfl
  · intro p hp2 hp
    by_cases ha0 : a = 0
    · right
      obtain ⟨j, j', hjj, l1, l2, l3⟩ := lz_side n
      have hj : ls j X Y = 0 := by rw [hl, ha0, l1, l2]; norm_num
      have hjp : j.1 % 2 ≠ p := fun h => hp j h hj
      refine ⟨j, hjp, fun h0 => ?_⟩
      have hj' : j'.1 % 2 = p := by omega
      apply hp j' hj'
      rw [hh] at h0
      rcases l3 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · rw [if_pos q1.symm] at h0
        rw [hl, ha0, h0, q2]; norm_num
      · have : mid j ≠ n := by
          rw [← q1]; clear * -; revert n; decide
        rw [if_neg this, if_pos q1.symm] at h0
        rw [hl, ha0, h0, q2]; norm_num
    · exact Or.inl ha0

/-! ### The homeomorphism of the surface with the triangulated surface -/

lemma bd_cor : ∀ σ τ k, bd σ τ (cor k) = .inl k := by decide +kernel
lemma bd_mid : ∀ σ τ k, bd σ τ (mid k) = .inr (.inl (k, lab σ τ k)) := by decide +kernel
lemma tri_mem : ∀ (f : FF) (m : Fin 12), (m = f.2 ∨ m = f.2 + 1) →
    ∃ i, tri f i = bd f.1.1 f.1.2 m := by decide +kernel
lemma tri_mem' : ∀ (f : FF) (m : Fin 12), (∃ i, tri f i = bd f.1.1 f.1.2 m) →
    m = f.2 ∨ m = f.2 + 1 := by decide +kernel
lemma tri_lab : ∀ (f : FF) (k : Fin 6) (s : Bool), (∃ i, tri f i = .inr (.inl (k, s))) →
    s = lab f.1.1 f.1.2 k := by decide +kernel
lemma tri_ctr : ∀ (f : FF) (g : Bool × Bool), (∃ i, tri f i = .inr (.inr g)) → g = f.1 := by
  decide +kernel
lemma cor_mid_inj : ∀ a b : Fin 6 ⊕ Fin 6, Sum.elim cor mid a = Sum.elim cor mid b → a = b := by
  decide +kernel
lemma cor_mid_surj : ∀ m : Fin 12, ∃ k, m = cor k ∨ m = mid k := by decide +kernel

lemma sum12 (f : Fin 12 → ℝ) : ∑ m, f m = ∑ k, f (cor k) + ∑ k, f (mid k) := by
  have hb : Function.Bijective (Sum.elim cor mid) := by
    refine ⟨fun a b h => cor_mid_inj a b h, fun m => ?_⟩
    obtain ⟨k, h | h⟩ := cor_mid_surj m
    · exact ⟨.inl k, h.symm⟩
    · exact ⟨.inr k, h.symm⟩
  rw [← hb.sum_comp f, Fintype.sum_sum_type]
  rfl

/-- `t` if the sign of `u` is `s`, and `0` otherwise -/
def ind (s : Bool) (u t : ℝ) : ℝ := if 0 ≤ u then (if s then t else 0) else (if s then 0 else t)

/-- `s` is a sign of `u` -/
def IsSign (s : Bool) (u : ℝ) : Prop := if s then 0 ≤ u else u ≤ 0

lemma ind_sum (u t : ℝ) : ind true u t + ind false u t = t := by
  unfold ind; split_ifs <;> simp_all

lemma ind_add (s : Bool) (u a b : ℝ) : ind s u a + ind s u b = ind s u (a + b) := by
  unfold ind; split_ifs <;> simp

lemma ind_nonneg (s : Bool) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ind s u t := by
  unfold ind; split_ifs <;> first | exact ht | exact le_rfl

lemma ind_zero (s : Bool) (u : ℝ) : ind s u 0 = 0 := by
  unfold ind; split_ifs <;> rfl

lemma ind_eq {s σ : Bool} {u t : ℝ} (hσ : IsSign σ u) (h0 : u = 0 → t = 0) :
    ind s u t = if s = σ then t else 0 := by
  unfold IsSign at hσ
  unfold ind
  cases s <;> cases σ <;> simp at hσ ⊢
  · intro h; exact (h0 (le_antisymm hσ h)).symm
  · intro h; linarith
  · intro h; exact h0 (le_antisymm hσ h)
  · intro h; linarith

lemma isSign_decide (u : ℝ) : IsSign (decide (0 ≤ u)) u := by
  unfold IsSign
  by_cases h : 0 ≤ u
  · simp [h]
  · simp [h]; exact (not_le.1 h).le

lemma ind_sign {u u' t : ℝ} (ht : t ≠ 0) (h : ∀ s, ind s u t = ind s u' t) : 0 ≤ u * u' := by
  have h1 := h true
  unfold ind at h1
  by_cases a : 0 ≤ u <;> by_cases b : 0 ≤ u' <;> simp [a, b] at h1
  · exact mul_nonneg a b
  · exact absurd h1 ht
  · exact absurd h1.symm ht
  · push Not at a b
    exact mul_nonneg_of_nonpos_of_nonpos a.le b.le

lemma ind_cont {M : Type} [TopologicalSpace M] {u t : M → ℝ} (hu : Continuous u)
    (ht : Continuous t) (h : ∀ x, u x = 0 → t x = 0) (s : Bool) :
    Continuous fun x => ind s (u x) (t x) := by
  unfold ind
  cases s
  · simp only [Bool.false_eq_true, if_false]
    exact Continuous.if_le continuous_const ht continuous_const hu
      (fun x hx => (h x hx.symm).symm)
  · simp only [if_true]
    exact Continuous.if_le ht continuous_const continuous_const hu (fun x hx => h x hx.symm)

/-- centred coordinates -/
def cX (q : Hex) : ℝ := 40 * q.1.1
/-- centred coordinates -/
def cY (q : Hex) : ℝ := 40 * q.1.2.1 - 16

lemma ls_vals (X Y : ℝ) : ls 0 X Y = 16 + Y ∧ ls 1 X Y = 32 - X ∧ ls 2 X Y = 34 - X - Y ∧
    ls 3 X Y = 16 - Y ∧ ls 4 X Y = 34 + X - Y ∧ ls 5 X Y = 32 + X := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ls, cz, pz, qz] <;> ring

lemma fin6_all {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) : ∀ k, P k := by
  intro k; fin_cases k <;> assumption

lemma hex_ls (q : Hex) : ∀ k, 0 ≤ ls k (cX q) (cY q) := by
  obtain ⟨b1, ⟨b2, b3⟩, b4, -⟩ := q.2
  have k1 := le_abs_self q.1.1
  have k2 := neg_abs_le q.1.1
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := ls_vals (cX q) (cY q)
  unfold cX cY at *
  apply fin6_all
  · rw [l0]; linarith
  · rw [l1]; linarith
  · rw [l2]; linarith
  · rw [l3]; linarith
  · rw [l4]; linarith
  · rw [l5]; linarith

lemma u_zero (q : Hex) : q.1.2.2.1 = 0 ↔ ∃ k : Fin 6, k.1 % 2 = 0 ∧ ls k (cX q) (cY q) = 0 := by
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := ls_vals (cX q) (cY q)
  rw [← sq_eq_zero_iff, q.2.2.2.2.1, mul_eq_zero, mul_eq_zero]
  unfold cX cY at *
  constructor
  · rintro (h | h | h)
    · exact ⟨0, rfl, by rw [l0]; linarith⟩
    · exact ⟨2, rfl, by rw [l2]; linarith⟩
    · exact ⟨4, rfl, by rw [l4]; linarith⟩
  · rintro ⟨k, hk, h⟩
    fin_cases k
    · left; change ls 0 _ _ = 0 at h; rw [l0] at h; linarith
    · exact absurd hk (by decide)
    · right; left; change ls 2 _ _ = 0 at h; rw [l2] at h; linarith
    · exact absurd hk (by decide)
    · right; right; change ls 4 _ _ = 0 at h; rw [l4] at h; linarith
    · exact absurd hk (by decide)

lemma v_zero (q : Hex) : q.1.2.2.2 = 0 ↔ ∃ k : Fin 6, k.1 % 2 = 1 ∧ ls k (cX q) (cY q) = 0 := by
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := ls_vals (cX q) (cY q)
  rw [← sq_eq_zero_iff, q.2.2.2.2.2, mul_eq_zero, mul_eq_zero]
  unfold cX cY at *
  constructor
  · rintro (h | h | h)
    · exact ⟨3, rfl, by rw [l3]; linarith⟩
    · exact ⟨1, rfl, by rw [l1]; linarith⟩
    · exact ⟨5, rfl, by rw [l5]; linarith⟩
  · rintro ⟨k, hk, h⟩
    fin_cases k
    · exact absurd hk (by decide)
    · right; left; change ls 1 _ _ = 0 at h; rw [l1] at h; linarith
    · exact absurd hk (by decide)
    · left; change ls 3 _ _ = 0 at h; rw [l3] at h; linarith
    · exact absurd hk (by decide)
    · right; right; change ls 5 _ _ = 0 at h; rw [l5] at h; linarith

lemma u_facts (q : Hex) (h : q.1.2.2.1 = 0) : gam (cX q) (cY q) = 0 ∧
    ∀ j : Fin 6, j.1 % 2 ≠ 0 → hat (mid j) (cX q) (cY q) = 0 := by
  obtain ⟨k, hk, hl⟩ := (u_zero q).1 h
  obtain ⟨-, -, -, -, h5, -⟩ := bary (hex_ls q)
  obtain ⟨h6, h7⟩ := h5 k hl
  exact ⟨h6, fun j hj => h7 j (by rintro rfl; exact hj hk)⟩

lemma v_facts (q : Hex) (h : q.1.2.2.2 = 0) : gam (cX q) (cY q) = 0 ∧
    ∀ j : Fin 6, j.1 % 2 = 0 → hat (mid j) (cX q) (cY q) = 0 := by
  obtain ⟨k, hk, hl⟩ := (v_zero q).1 h
  obtain ⟨-, -, -, -, h5, -⟩ := bary (hex_ls q)
  obtain ⟨h6, h7⟩ := h5 k hl
  exact ⟨h6, fun j hj => h7 j (by rintro rfl; omega)⟩

/-- the sheet coordinate which numbers the two midpoints of side `k` -/
def sc (q : Hex) (k : Fin 6) : ℝ := if k.1 % 2 = 0 then q.1.2.2.2 else q.1.2.2.1

lemma sc_facts (q : Hex) (k : Fin 6) (h : sc q k = 0) : hat (mid k) (cX q) (cY q) = 0 := by
  unfold sc at h
  split_ifs at h with hk
  · exact (v_facts q h).2 k hk
  · exact (u_facts q h).2 k hk

/-- The barycentric coordinates of a point of the surface. -/
def Wt (q : Hex) : VV → ℝ
  | .inl k => hat (cor k) (cX q) (cY q)
  | .inr (.inl (k, s)) => ind s (sc q k) (hat (mid k) (cX q) (cY q))
  | .inr (.inr (σ, τ)) => ind σ q.1.2.2.1 (ind τ q.1.2.2.2 (gam (cX q) (cY q)))

lemma cX_cont : Continuous cX := by unfold cX; fun_prop
lemma cY_cont : Continuous cY := by unfold cY; fun_prop

lemma hat_cont (m : Fin 12) : Continuous fun q : Hex => hat m (cX q) (cY q) := by
  have h1 := cX_cont
  have h2 := cY_cont
  unfold hat
  exact continuous_const.max
    ((((continuous_const.mul h2).sub (continuous_const.mul h1)).div_const _).min
      (((continuous_const.mul h1).sub (continuous_const.mul h2)).div_const _))

lemma gam_cont : Continuous fun q : Hex => gam (cX q) (cY q) := by
  unfold gam
  exact continuous_const.sub (continuous_finsetSum _ fun m _ => hat_cont m)

lemma Wt_cont : Continuous Wt := by
  have hu : Continuous fun q : Hex => q.1.2.2.1 := by fun_prop
  have hv : Continuous fun q : Hex => q.1.2.2.2 := by fun_prop
  apply continuous_pi
  rintro (k | ⟨k, s⟩ | ⟨σ, τ⟩)
  · exact hat_cont _
  · apply ind_cont _ (hat_cont _) (fun q => sc_facts q k)
    unfold sc
    split_ifs
    · exact hv
    · exact hu
  · apply ind_cont hu (ind_cont hv gam_cont (fun q h => (v_facts q h).1) τ)
    intro q h
    rw [(u_facts q h).1, ind_zero]

lemma Wt_mem (q : Hex) : Wt q ∈ KK.polyhedron := by
  obtain ⟨h1, -, -, ⟨n, hn⟩, -, -⟩ := bary (hex_ls q)
  refine ⟨?_, ?_, ((decide (0 ≤ q.1.2.2.1), decide (0 ≤ q.1.2.2.2)), n), ?_⟩
  · rintro (k | ⟨k, s⟩ | ⟨σ, τ⟩)
    · exact hat_nonneg _ _ _
    · exact ind_nonneg _ _ (hat_nonneg _ _ _)
    · exact ind_nonneg _ _ (ind_nonneg _ _ h1)
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Wt, ind_sum, ind_add]
    unfold gam
    rw [sum12]
    ring
  · set f : FF := ((decide (0 ≤ q.1.2.2.1), decide (0 ≤ q.1.2.2.2)), n) with hf
    have su := isSign_decide q.1.2.2.1
    have sv := isSign_decide q.1.2.2.2
    rintro (k | ⟨k, s⟩ | ⟨σ, τ⟩) hv
    · have h2 := tri_mem f (cor k) (hn _ hv)
      rwa [bd_cor] at h2
    · have h3 : IsSign (lab f.1.1 f.1.2 k) (sc q k) := by
        unfold lab sc
        split_ifs
        · exact sv
        · exact su
      have h4 : Wt q (.inr (.inl (k, s))) =
          if s = lab f.1.1 f.1.2 k then hat (mid k) (cX q) (cY q) else 0 :=
        ind_eq h3 (sc_facts q k)
      rw [h4] at hv
      split_ifs at hv with h5
      · have h2 := tri_mem f (mid k) (hn _ hv)
        rw [bd_mid, ← h5] at h2
        exact h2
      · exact absurd rfl hv
    · have h4 : Wt q (.inr (.inr (σ, τ))) = if σ = f.1.1 then (if τ = f.1.2 then
          gam (cX q) (cY q) else 0) else 0 := by
        show ind σ _ (ind τ _ _) = _
        rw [ind_eq sv (fun h => (v_facts q h).1), ind_eq su]
        intro h
        rw [(u_facts q h).1]; simp
      rw [h4] at hv
      split_ifs at hv with h5 h6
      · refine ⟨0, ?_⟩
        rw [h5, h6]; rfl
      · exact absurd rfl hv
      · exact absurd rfl hv

lemma Wt_inj : Function.Injective Wt := by
  intro q q' h
  have hmid : ∀ k, hat (mid k) (cX q) (cY q) = hat (mid k) (cX q') (cY q') := by
    intro k
    rw [← ind_sum (sc q k) (hat (mid k) (cX q) (cY q)),
      ← ind_sum (sc q' k) (hat (mid k) (cX q') (cY q'))]
    exact congrArg₂ (· + ·) (congrFun h (.inr (.inl (k, true))))
      (congrFun h (.inr (.inl (k, false))))
  have hall : ∀ m, hat m (cX q) (cY q) = hat m (cX q') (cY q') := by
    intro m
    obtain ⟨k, rfl | rfl⟩ := cor_mid_surj m
    · exact congrFun h (.inl k)
    · exact hmid k
  obtain ⟨-, x1, y1, -, -, p1⟩ := bary (hex_ls q)
  obtain ⟨-, x2, y2, -, -, -⟩ := bary (hex_ls q')
  have eX : cX q = cX q' := by
    rw [x1, x2]; exact Finset.sum_congr rfl fun m _ => by rw [hall m]
  have eY : cY q = cY q' := by
    rw [y1, y2]; exact Finset.sum_congr rfl fun m _ => by rw [hall m]
  have ex : q.1.1 = q'.1.1 := by unfold cX at eX; linarith
  have ey : q.1.2.1 = q'.1.2.1 := by unfold cY at eY; linarith
  have hm : ∀ k s, ind s (sc q k) (hat (mid k) (cX q) (cY q)) =
      ind s (sc q' k) (hat (mid k) (cX q) (cY q)) := by
    intro k s
    have h1 : ind s (sc q k) (hat (mid k) (cX q) (cY q)) =
      ind s (sc q' k) (hat (mid k) (cX q') (cY q')) := congrFun h (.inr (.inl (k, s)))
    rwa [← hmid k] at h1
  have hg : ∀ σ τ, ind σ q.1.2.2.1 (ind τ q.1.2.2.2 (gam (cX q) (cY q))) =
      ind σ q'.1.2.2.1 (ind τ q'.1.2.2.2 (gam (cX q) (cY q))) := by
    intro σ τ
    have h1 : ind σ q.1.2.2.1 (ind τ q.1.2.2.2 (gam (cX q) (cY q))) =
      ind σ q'.1.2.2.1 (ind τ q'.1.2.2.2 (gam (cX q') (cY q'))) :=
      congrFun h (.inr (.inr (σ, τ)))
    rwa [← eX, ← eY] at h1
  have eu : q.1.2.2.1 = q'.1.2.2.1 := by
    apply eq_of_sq_of_mul (by rw [q.2.2.2.2.1, q'.2.2.2.2.1, ex, ey])
    by_cases h0 : q.1.2.2.1 = 0
    · rw [h0, zero_mul]
    · rcases p1 0 (by norm_num) (fun k hk hl => h0 ((u_zero q).2 ⟨k, hk, hl⟩)) with h1 | ⟨j, hj, h1⟩
      · apply ind_sign h1
        intro σ
        have h2 := congrArg₂ (· + ·) (hg σ true) (hg σ false)
        simp only [ind_add, ind_sum] at h2
        exact h2
      · apply ind_sign h1
        intro s
        have h2 := hm j s
        unfold sc at h2
        rwa [if_neg hj, if_neg hj] at h2
  have ev : q.1.2.2.2 = q'.1.2.2.2 := by
    apply eq_of_sq_of_mul (by rw [q.2.2.2.2.2, q'.2.2.2.2.2, ex, ey])
    by_cases h0 : q.1.2.2.2 = 0
    · rw [h0, zero_mul]
    · rcases p1 1 (by norm_num) (fun k hk hl => h0 ((v_zero q).2 ⟨k, hk, hl⟩)) with h1 | ⟨j, hj, h1⟩
      · apply ind_sign h1
        intro τ
        have h2 := congrArg₂ (· + ·) (hg true τ) (hg false τ)
        simp only [ind_sum] at h2
        exact h2
      · apply ind_sign h1
        intro s
        have h2 := hm j s
        unfold sc at h2
        have hj' : j.1 % 2 = 0 := by omega
        rwa [if_pos hj', if_pos hj'] at h2
  exact Subtype.ext (Prod.ext ex (Prod.ext ey (Prod.ext eu ev)))

lemma sign_exists (s : Bool) {a : ℝ} (ha : 0 ≤ a) : ∃ u : ℝ, u ^ 2 = a ∧ IsSign s u := by
  unfold IsSign
  cases s
  · exact ⟨-Real.sqrt a, by rw [neg_sq, Real.sq_sqrt ha], by simp⟩
  · exact ⟨Real.sqrt a, Real.sq_sqrt ha, by simp⟩

lemma Wt_surj (w : VV → ℝ) (hw : w ∈ KK.polyhedron) : ∃ q, Wt q = w := by
  obtain ⟨h1, h2, ⟨⟨σ, τ⟩, n⟩, h3⟩ := hw
  have h3' : ∀ v, w v ≠ 0 → ∃ i, tri ((σ, τ), n) i = v := h3
  obtain ⟨a, ha⟩ : ∃ a, a = w (.inr (.inr (σ, τ))) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = w (bd σ τ n) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = w (bd σ τ (n + 1)) := ⟨_, rfl⟩
  have hbd : ∀ m, w (bd σ τ m) = if m = n then b else if m = n + 1 then c else 0 := by
    intro m
    split_ifs with k1 k2
    · rw [k1, hb]
    · rw [k2, hc]
    · by_contra hne
      rcases tri_mem' ((σ, τ), n) m (h3' _ hne) with h | h
      · exact k1 h
      · exact k2 h
  have hml : ∀ k s, w (.inr (.inl (k, s))) = if s = lab σ τ k then w (bd σ τ (mid k)) else 0 := by
    intro k s
    split_ifs with k1
    · rw [bd_mid, k1]
    · by_contra hne
      exact k1 (tri_lab ((σ, τ), n) k s (h3' _ hne))
  have hct : ∀ σ' τ', w (.inr (.inr (σ', τ'))) = if σ' = σ then (if τ' = τ then a else 0) else 0 := by
    intro σ' τ'
    by_cases k1 : (σ', τ') = (σ, τ)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k1
      simp [ha]
    · have h4 : w (.inr (.inr (σ', τ'))) = 0 := by
        by_contra hne
        exact k1 (tri_ctr ((σ, τ), n) (σ', τ') (h3' _ hne))
      rw [h4]
      split_ifs with k2 k3
      · exact absurd (by rw [k2, k3]) k1
      · rfl
      · rfl
  have hsum : a + b + c = 1 := by
    have e1 := sum12 fun m => w (bd σ τ m)
    have e2 := sum_two n b c fun _ => 1
    simp only [mul_one] at e2
    simp only [hbd] at e1
    rw [e2] at e1
    simp only [← hbd] at e1
    rw [← h2, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [hml, hct, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [bd_cor] at e1
    have e3 : (∑ x : Bool, ∑ y : Bool, if x = σ then (if y = τ then a else 0) else 0) = a := by
      cases σ <;> cases τ <;> simp
    rw [e3]
    linarith
  have ha0 : 0 ≤ a := ha ▸ h1 _
  have hb0 : 0 ≤ b := hb ▸ h1 _
  have hc0 : 0 ≤ c := hc ▸ h1 _
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = b * bxZ n + c * bxZ (n + 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = b * byZ n + c * byZ (n + 1) := ⟨_, rfl⟩
  have hls : ∀ k, 0 ≤ ls k X Y := by
    intro k
    rw [ls_eq n k hsum hX hY]
    have c1 : (0 : ℝ) < cz k := by exact_mod_cast cz_pos k
    have c2 : (0 : ℝ) ≤ lz k n := by exact_mod_cast lz_nonneg k n
    have c3 : (0 : ℝ) ≤ lz k (n + 1) := by exact_mod_cast lz_nonneg k (n + 1)
    positivity
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := ls_vals X Y
  have g0 := hls 0
  have g1 := hls 1
  have g2 := hls 2
  have g3 := hls 3
  have g4 := hls 4
  have g5 := hls 5
  rw [l0] at g0
  rw [l1] at g1
  rw [l2] at g2
  rw [l3] at g3
  rw [l4] at g4
  rw [l5] at g5
  obtain ⟨x, hx⟩ : ∃ x, x = X / 40 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (Y + 16) / 40 := ⟨_, rfl⟩
  have hx' : X = 40 * x := by rw [hx]; ring
  have hy' : Y = 40 * y - 16 := by rw [hy]; ring
  simp only [hx', hy'] at g0 g1 g2 g3 g4 g5
  obtain ⟨u, hu1, hu2⟩ := sign_exists σ
    (show 0 ≤ y * ((5 - 4 * x - 4 * y) * (5 + 4 * x - 4 * y)) from
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  obtain ⟨v, hv1, hv2⟩ := sign_exists τ
    (show 0 ≤ (4 - 5 * y) * ((4 - 5 * x) * (4 + 5 * x)) from
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  let q : Hex := ⟨(x, y, u, v), abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by
    show |x| + y ≤ 5 / 4
    rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith, hu1, hv1⟩
  have qX : cX q = X := hx'.symm
  have qY : cY q = Y := hy'.symm
  have hh : ∀ m, hat m (cX q) (cY q) = w (bd σ τ m) := by
    intro m
    rw [qX, qY, hat_eq n hb0 hc0 hX hY, hbd]
  have hgam : gam (cX q) (cY q) = a := by rw [qX, qY, gam_eq n hb0 hc0 hsum hX hY]
  refine ⟨q, ?_⟩
  funext v'
  rcases v' with k | ⟨k, s⟩ | ⟨σ', τ'⟩
  · show hat (cor k) (cX q) (cY q) = _
    rw [hh, bd_cor]
  · have h4 : IsSign (lab σ τ k) (sc q k) := by
      unfold lab sc
      split_ifs
      · exact hv2
      · exact hu2
    show ind s (sc q k) (hat (mid k) (cX q) (cY q)) = _
    rw [ind_eq h4 (sc_facts q k), hml, hh]
  · show ind σ' u (ind τ' v (gam (cX q) (cY q))) = _
    rw [ind_eq hv2 (fun h => (v_facts q h).1), ind_eq hu2, hct, hgam]
    intro h
    rw [(u_facts q h).1]; simp

/-- The surface is homeomorphic to the polyhedron of the triangulation. -/
lemma hex_homeo : Nonempty (Hex ≃ₜ KK.polyhedron) := by
  have := hex_compact
  let g : Hex → KK.polyhedron := fun q => ⟨Wt q, Wt_mem q⟩
  have hg : Function.Bijective g := by
    refine ⟨fun q q' h => Wt_inj (congrArg Subtype.val h), fun w => ?_⟩
    obtain ⟨q, hq⟩ := Wt_surj w.1 w.2
    exact ⟨q, Subtype.ext hq⟩
  have hc : Continuous (Equiv.ofBijective g hg) := Wt_cont.subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 hc⟩

lemma genus_two {M : Type} [TopologicalSpace M] (h : Nonempty (M ≃ₜ Hex)) : IsGenusTwo M := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := hex_homeo
  refine ⟨VV, FF, inferInstance, inferInstance, KK, 72, ?_, ?_, ⟨e.trans f⟩⟩
  · simp
  · simp

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_366980.main := by
  obtain ⟨i, hd, hh, hK⟩ := OMA.Aux.exists_metric
  have hg : IsGenusTwo Surface := OMA.Aux.genus_two hh
  have hc : CompactSpace Surface := by
    have := OMA.Aux.hex_compact
    obtain ⟨e⟩ := hh
    exact e.symm.compactSpace
  exact ⟨i, hd, hg, hK, OMA.Aux.num_embedding hd hK⟩
