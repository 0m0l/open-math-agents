import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1.R1.H1.R1 of step InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1.R1.H1
-- Credit: @andrewleber

/-!
# Descent of the smoothed chord torus to a Lagrangian Klein bottle

Reference: Greene and Lobb, The Rectangular Peg Problem, Proposition 1.1 and the proof
of the main theorem. The punctured-plane fold identifies precisely opposite vectors.
-/

namespace OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1

open Topology ContDiff Manifold
open scoped EuclideanGeometry

/-- The equivariant orientable torus supplied by Greene and Lobb's smoothing
in Proposition 1.1 of The Rectangular Peg Problem. Its two periods are 2 and 1,
and translation by one in the first coordinate combined with reflection in the
second lifts the ambient sign involution. Every extra double point is inherited
from a crossing of the original tori, with its location recorded. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²), IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ →
    ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 →
      let e := Complex.orthonormalBasisOneI.repr.symm
      let f (v : ℂ) := v^2 / ((Real.sqrt 2 : ℂ) * (‖v‖ : ℂ))
      ∃ G : ℝ × ℝ → ℂ × ℂ,
        ContDiff ℝ ∞ G ∧ (∀ p, (G p).2 ≠ 0) ∧
        (∀ x y : ℝ, G (x + 1, -y) = ((G (x,y)).1, -(G (x,y)).2) ∧ G (x,y+1) = G (x,y)) ∧
        (∀ p : ℝ × ℝ, LinearIndependent ℝ ![fderiv ℝ G p (1,0), fderiv ℝ G p (0,1)]) ∧
        (∀ p q : ℝ × ℝ, G p = G q →
          (∃ m n : ℤ, q.1 = p.1 + 2 * (m : ℝ) ∧ q.2 = p.2 + (n : ℝ)) ∨
          ∃ a b c d : Circle, a ≠ c ∧ b ≠ d ∧
            (e (γ a) + e (γ c)) / 2 = (e (γ b) + e (γ d)) / 2 ∧
            f ((e (γ b) - e (γ d)) / 2) = w * f ((e (γ a) - e (γ c)) / 2) ∧
            ((e (γ b) + e (γ d)) / 2, (e (γ b) - e (γ d)) / 2) = G p) ∧
        (∀ p : ℝ × ℝ,
          let dx := fderiv ℝ G p (1,0)
          let dy := fderiv ℝ G p (0,1)
          (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0)

/-- The radial angle-doubling map on the punctured plane is smooth and preserves
the standard area form. This is the analytic ingredient in descent. -/
def H2 : Prop :=
  let f (z : ℂ) := z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))
  ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ f z ∧
    ∀ a b : ℂ, (starRingEnd ℂ (fderiv ℝ f z a) * fderiv ℝ f z b).im =
      (starRingEnd ℂ a * b).im

private lemma norm_fold (z : ℂ) :
    ‖z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))‖ = ‖z‖ / Real.sqrt 2 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_nonneg (norm_nonneg _)]
    field_simp [hs.ne', norm_ne_zero_iff.mpr hz]

private lemma fold_fibers {a b : ℂ} (ha : a ≠ 0)
    (h : a^2 / ((Real.sqrt 2 : ℂ) * (‖a‖ : ℂ)) = b^2 / ((Real.sqrt 2 : ℂ) * (‖b‖ : ℂ))) :
    b = a ∨ b = -a := by
  have hn := congrArg norm h
  simp only [norm_fold] at hn
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hab : ‖a‖ = ‖b‖ := (div_left_inj' hs).mp hn
  rw [← hab] at h
  have hh : (Real.sqrt 2 : ℂ) * (‖a‖ : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hs) (by exact_mod_cast norm_ne_zero_iff.mpr ha)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp ((div_left_inj' hh).mp h).symm

private lemma area_injective (L : ℂ →L[ℝ] ℂ)
    (h : ∀ a b, (starRingEnd ℂ (L a) * L b).im = (starRingEnd ℂ a * b).im) :
    Function.Injective L := by
  apply (injective_iff_map_eq_zero L).mpr
  intro a ha
  have hz := h a (Complex.I*a)
  have he : starRingEnd ℂ a * (Complex.I * a) = Complex.I * (Complex.normSq a : ℂ) := by
    rw [← Complex.mul_conj]; ring
  simp only [ha, map_zero, zero_mul, Complex.zero_im, he, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at hz
  exact Complex.normSq_eq_zero.mp hz.symm

theorem main : H1 → H2 → OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1.H1 := by
  intro upstairs area γ hγ w hw hw1 e hdis
  obtain ⟨G, smooth, offAxis, periods, immersion, classify, lagrangian⟩ := upstairs γ hγ w hw hw1
  have fibers (p q : ℝ × ℝ) (he : G p = G q) :
      ∃ m n : ℤ, q.1 = p.1 + 2 * (m : ℝ) ∧ q.2 = p.2 + (n : ℝ) := by
    refine (classify p q he).resolve_right ?_
    rintro ⟨a,b,c,d,hac,hbd,hmid,hrot,_⟩
    exact hdis a b c d hac hbd ⟨hmid,hrot⟩
  let f (z : ℂ) := z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))
  let P : ℂ × ℂ → ℂ × ℂ := Prod.map id f
  let F := P ∘ G
  have hf (p : ℝ × ℝ) : ContDiffAt ℝ ∞ f (G p).2 := (area _ (offAxis p)).1
  let L (p : ℝ × ℝ) := (ContinuousLinearMap.id ℝ ℂ).prodMap (fderiv ℝ f (G p).2)
  have dF (p : ℝ × ℝ) : fderiv ℝ F p = (L p).comp (fderiv ℝ G p) := by
    have dp : HasFDerivAt P (L p) (G p) :=
      HasFDerivAt.prodMap (G p) (hasFDerivAt_id (G p).1) ((hf p).differentiableAt (by simp)).hasFDerivAt
    exact (dp.comp p ((smooth.differentiable (by simp)) p).hasFDerivAt).fderiv
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    have hs : ContDiffAt ℝ ∞ (fun x => f (G x).2) p := by
      simpa only [Function.comp_def] using (hf p).comp p smooth.snd.contDiffAt
    exact smooth.fst.contDiffAt.prodMk hs
  · intro x y
    obtain ⟨hgl, hper⟩ := periods x y
    change P (G (x+1,-y)) = P (G (x,y)) ∧ P (G (x,y+1)) = P (G (x,y))
    rw [hgl, hper]
    simp [P, f, Prod.map]
  · intro p
    have hinj : Function.Injective (L p) := by
      intro a b he
      change (a.1, fderiv ℝ f (G p).2 a.2) = (b.1, fderiv ℝ f (G p).2 b.2) at he
      exact Prod.ext (Prod.mk.inj he).1
        (area_injective _ (area _ (offAxis p)).2 (Prod.mk.inj he).2)
    have hli := (immersion p).map' (L p).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    rw [dF]
    have hfamily : ![((L p).comp (fderiv ℝ G p)) (1,0), ((L p).comp (fderiv ℝ G p)) (0,1)] =
        (L p).toLinearMap ∘ ![fderiv ℝ G p (1,0), fderiv ℝ G p (0,1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hfamily]
    exact hli
  · intro p q he
    change ((G p).1, f (G p).2) = ((G q).1, f (G q).2) at he
    have hfst : (G p).1 = (G q).1 := (Prod.mk.inj he).1
    have hsnd : f (G p).2 = f (G q).2 := (Prod.mk.inj he).2
    rcases fold_fibers (offAxis p) hsnd with hpos | hneg
    · obtain ⟨m,n,hm,hn⟩ := fibers p q (Prod.ext hfst hpos.symm)
      refine ⟨2*m, n, ?_, ?_⟩
      · simpa using hm
      · simpa using hn
    · have hgl := (periods p.1 p.2).1
      have hhit : G (p.1+1,-p.2) = G q := hgl.trans (Prod.ext hfst hneg.symm)
      obtain ⟨m,n,hm,hn⟩ := fibers _ q hhit
      refine ⟨2*m+1, n, ?_, ?_⟩
      · dsimp only at hm
        push_cast
        linarith
      · have ho : ¬ Even (2*m+1) := by rintro ⟨k,hk⟩; omega
        simpa only [if_neg ho] using hn
  · intro p
    dsimp only
    rw [dF]
    change (starRingEnd ℂ (fderiv ℝ G p (1,0)).1 * (fderiv ℝ G p (0,1)).1 +
      starRingEnd ℂ (fderiv ℝ f (G p).2 (fderiv ℝ G p (1,0)).2) *
        fderiv ℝ f (G p).2 (fderiv ℝ G p (0,1)).2).im = 0
    rw [Complex.add_im, (area _ (offAxis p)).2]
    exact (Complex.add_im ..) ▸ lagrangian p

end OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1



/-!
# Equivariant Lagrangian smoothing of the chord torus (Greene–Lobb, Proposition 1.1)

Constructs the smooth equivariant Lagrangian immersion `G : ℝ × ℝ → ℂ × ℂ` proving
`OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H1`.
-/

open Topology ContDiff Manifold MeasureTheory Set Filter Metric
open scoped EuclideanGeometry

noncomputable section

namespace InscribedRectH1

/- Section 1: Unit square root, smooth cutoffs, neck curve, and symplectic algebra -/

private lemma periodic_int_shift {α : Type*} {f : ℝ → α} (h : ∀ x, f (x + 1) = f x)
    (k : ℤ) (x : ℝ) : f (x + (k : ℝ)) = f x := by
  have h1 := Function.Periodic.int_mul h k x
  simpa using h1

private lemma quasiperiodic_int_shift {f : ℝ → ℝ} (h : ∀ x, f (x + 1) = f x + 1)
    (k : ℤ) (x : ℝ) : f (x + (k : ℝ)) = f x + (k : ℝ) := by
  let g : ℝ → ℝ := fun u => f u - u
  have hg : ∀ u, g (u + 1) = g u := fun u => by simp only [g, h]; ring
  have h1 := periodic_int_shift hg k x
  simp only [g] at h1
  linarith

private lemma hasDerivAt_fst_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {u q : ℝ} (hf : DifferentiableAt ℝ f (u, q)) :
    HasDerivAt (fun s : ℝ => f (s, q)) (fderiv ℝ f (u, q) (1, 0)) u := by
  have hline : HasDerivAt (fun s : ℝ => (s, q)) (1, 0) u :=
    (hasDerivAt_id' u).prodMk (hasDerivAt_const u q)
  exact hf.hasFDerivAt.comp_hasDerivAt u hline

private lemma hasDerivAt_snd_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {u q : ℝ} (hf : DifferentiableAt ℝ f (u, q)) :
    HasDerivAt (fun s : ℝ => f (u, s)) (fderiv ℝ f (u, q) (0, 1)) q := by
  have hline : HasDerivAt (fun s : ℝ => (u, s)) (0, 1) q :=
    (hasDerivAt_const q u).prodMk (hasDerivAt_id' q)
  exact hf.hasFDerivAt.comp_hasDerivAt q hline

private lemma hasFDerivAt_congr_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L₁ x) (heq : ∀ v, L₁ v = L₂ v) : HasFDerivAt f L₂ x := by
  have hL : L₁ = L₂ := ContinuousLinearMap.ext heq
  rwa [← hL]

private lemma hasFDerivAt_congr_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L x) (heq : ∀ y, f y = g y) : HasFDerivAt g L x := by
  have hfg : f = g := funext heq
  rwa [← hfg]

private lemma exists_unit_sqrt {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ∃ (ζ : ℂ) (φ : ℝ), 0 < φ ∧ φ < Real.pi ∧
      ζ = Complex.exp (Complex.I * (φ : ℂ)) ∧
      ‖ζ‖ = 1 ∧ ζ ^ 2 = w ∧ 0 < ζ.im := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  set θ := Complex.arg w
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg w
  have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi w
  have hθ_ne : θ ≠ 0 := by
    intro h0
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [hw] at h1
    change ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = w at h1
    rw [h0] at h1
    simp at h1
    exact hw1 h1.symm
  have hre : w = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [hw] at h1
    simpa [θ] using h1.symm
  rcases lt_or_gt_of_ne hθ_ne with hneg | hpos
  · refine ⟨Complex.exp (Complex.I * (((θ + 2 * Real.pi) / 2 : ℝ) : ℂ)),
      (θ + 2 * Real.pi) / 2, by linarith, by linarith, rfl, ?_, ?_, ?_⟩
    · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    · rw [← Complex.exp_nat_mul, hre]
      have harg : (2 : ℕ) * (Complex.I * (((θ + 2 * Real.pi) / 2 : ℝ) : ℂ)) =
          (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · rw [mul_comm, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · refine ⟨Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)), θ / 2,
      by linarith, by linarith, rfl, ?_, ?_, ?_⟩
    · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    · rw [← Complex.exp_nat_mul, hre]
      have harg : (2 : ℕ) * (Complex.I * ((θ / 2 : ℝ) : ℂ)) = (θ : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
    · rw [mul_comm, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  simpa [Polynomial.derivative_one] using h

private lemma deriv_smoothTransition_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < deriv Real.smoothTransition x := by
  have h1 : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x :=
    hasDerivAt_expNegInvGlue x
  have h2 : HasDerivAt (fun t : ℝ => expNegInvGlue (1 - t))
      (((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x)) * (-1)) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      rwa [zero_sub] at h
    exact (hasDerivAt_expNegInvGlue (1 - x)).comp x hsub
  have hd : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
    (Real.smoothTransition.pos_denom x).ne'
  have hq : HasDerivAt Real.smoothTransition
      (((x⁻¹ ^ 2 * expNegInvGlue x) *
          (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x *
          (x⁻¹ ^ 2 * expNegInvGlue x +
            (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
    exact h1.div (h1.add h2) hd
  rw [hq.deriv]
  have hnum : (x⁻¹ ^ 2 * expNegInvGlue x) *
        (expNegInvGlue x + expNegInvGlue (1 - x)) -
      expNegInvGlue x *
        (x⁻¹ ^ 2 * expNegInvGlue x +
          (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) =
      (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * expNegInvGlue x * expNegInvGlue (1 - x) := by ring
  rw [hnum]
  have hp1 : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx0
  have hp2 : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith)
  have hp3 : 0 < x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by positivity
  have hden : 0 < (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by
    exact sq_pos_of_pos (Real.smoothTransition.pos_denom x)
  exact div_pos (mul_pos (mul_pos hp3 hp1) hp2) hden

private lemma strictMonoOn_smoothTransition :
    StrictMonoOn Real.smoothTransition (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact Real.smoothTransition.continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact deriv_smoothTransition_pos hx.1 hx.2

private def evenBump (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * t ^ 2 - 1)

private lemma contDiff_evenBump : ContDiff ℝ ∞ evenBump := by
  unfold evenBump
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))

private lemma evenBump_neg (t : ℝ) : evenBump (-t) = evenBump t := by
  simp [evenBump]

private lemma evenBump_nonneg (t : ℝ) : 0 ≤ evenBump t := by
  unfold evenBump; linarith [Real.smoothTransition.le_one (4 * t ^ 2 - 1)]

private lemma evenBump_le_one (t : ℝ) : evenBump t ≤ 1 := by
  unfold evenBump; linarith [Real.smoothTransition.nonneg (4 * t ^ 2 - 1)]

private lemma evenBump_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : evenBump t = 1 := by
  unfold evenBump
  have hsq : 4 * t ^ 2 - 1 ≤ 0 := by
    have : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp ht]
    linarith
  rw [Real.smoothTransition.zero_of_nonpos hsq, sub_zero]

private lemma evenBump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : evenBump t = 0 := by
  unfold evenBump
  have hsq : 1 ≤ 4 * t ^ 2 - 1 := by
    have : 1 ≤ t ^ 2 := by
      rcases le_abs.mp ht with h | h <;> nlinarith
    linarith
  rw [Real.smoothTransition.one_of_one_le hsq, sub_self]

private def evenCutoff (ε₁ ε₂ x : ℝ) : ℝ :=
  Real.smoothTransition ((x ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))

private lemma contDiff_evenCutoff (ε₁ ε₂ : ℝ) : ContDiff ℝ ∞ (evenCutoff ε₁ ε₂) := by
  unfold evenCutoff
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)

private lemma evenCutoff_neg (ε₁ ε₂ x : ℝ) : evenCutoff ε₁ ε₂ (-x) = evenCutoff ε₁ ε₂ x := by
  simp [evenCutoff]

private lemma evenCutoff_nonneg (ε₁ ε₂ x : ℝ) : 0 ≤ evenCutoff ε₁ ε₂ x :=
  Real.smoothTransition.nonneg _

private lemma evenCutoff_le_one (ε₁ ε₂ x : ℝ) : evenCutoff ε₁ ε₂ x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma evenCutoff_eq_zero {ε₁ ε₂ x : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂) (hx : |x| ≤ ε₁) :
    evenCutoff ε₁ ε₂ x = 0 := by
  unfold evenCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hd : 0 < ε₂ ^ 2 - ε₁ ^ 2 := by nlinarith
  have hn : x ^ 2 - ε₁ ^ 2 ≤ 0 := by nlinarith [abs_le.mp hx]
  exact div_nonpos_of_nonpos_of_nonneg hn hd.le

private lemma evenCutoff_eq_one {ε₁ ε₂ x : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂) (hx : ε₂ ≤ |x|) :
    evenCutoff ε₁ ε₂ x = 1 := by
  unfold evenCutoff
  apply Real.smoothTransition.one_of_one_le
  have hd : 0 < ε₂ ^ 2 - ε₁ ^ 2 := by nlinarith
  rw [one_le_div hd]
  have hsq : ε₂ ^ 2 ≤ x ^ 2 := by
    rcases le_abs.mp hx with h | h <;> nlinarith
  linarith

private lemma exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M₀ 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (hM₀ t ht).trans (le_max_left _ _)
  · have hzero : deriv Real.smoothTransition t = 0 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [gt_mem_nhds hlt] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        simpa using heq.deriv_eq
      · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [lt_mem_nhds hgt] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        simpa using heq.deriv_eq
    rw [hzero, abs_zero]
    positivity

private lemma deriv_evenCutoff_bound {ε₁ ε₂ M : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂)
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) (x : ℝ) :
    |deriv (evenCutoff ε₁ ε₂) x| ≤ M * (2 * ε₂ / (ε₂ ^ 2 - ε₁ ^ 2)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hd : 0 < ε₂ ^ 2 - ε₁ ^ 2 := by nlinarith
  have hcomp : HasDerivAt (evenCutoff ε₁ ε₂)
      (deriv Real.smoothTransition ((x ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)) *
        (2 * x / (ε₂ ^ 2 - ε₁ ^ 2))) x := by
    have hg : HasDerivAt (fun t : ℝ => (t ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))
        (2 * x / (ε₂ ^ 2 - ε₁ ^ 2)) x := by
      simpa using (((hasDerivAt_pow 2 x).sub_const (ε₁ ^ 2)).div_const (ε₂ ^ 2 - ε₁ ^ 2))
    have hf : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((x ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)))
        ((x ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    exact hf.comp x hg
  rw [hcomp.deriv, abs_mul]
  by_cases hx : |x| ≤ ε₂
  · have h1 : |deriv Real.smoothTransition ((x ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))| ≤ M := hM _
    have h2 : |2 * x / (ε₂ ^ 2 - ε₁ ^ 2)| ≤ 2 * ε₂ / (ε₂ ^ 2 - ε₁ ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hd]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0
  · push Not at hx
    have hgt : 1 < (x ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2) := by
      rw [one_lt_div hd]
      have : ε₂ ^ 2 < x ^ 2 := by
        rcases lt_abs.mp hx with h | h <;> nlinarith
      linarith
    have heq : Real.smoothTransition =ᶠ[𝓝 ((x ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hgt] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    have hz : deriv Real.smoothTransition ((x ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)) = 0 := by
      simpa using heq.deriv_eq
    rw [hz, abs_zero, zero_mul]
    have hε₂ : 0 < ε₂ := lt_trans hε₁ hε
    exact mul_nonneg hM0 (div_nonneg (by positivity) hd.le)

/- Neck curve `β(τ)` in polar coordinates -/

private def neckRad (L δ₀ τ : ℝ) : ℝ :=
  L * Real.sqrt (τ ^ 2 + (δ₀ / 6) ^ 2 * evenBump (3 * τ / δ₀))

private def neckAng (δ₀ φ τ : ℝ) : ℝ :=
  φ * Real.smoothTransition (τ / δ₀ + 1 / 2)

private def neckCurve (L δ₀ φ τ : ℝ) : ℂ :=
  -((neckRad L δ₀ τ : ℂ) * Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ)))

private lemma neckRad_inner_pos {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (τ : ℝ) :
    0 < τ ^ 2 + (δ₀ / 6) ^ 2 * evenBump (3 * τ / δ₀) := by
  by_cases h : |τ| ≤ δ₀ / 6
  · have hb : |3 * τ / δ₀| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hδ₀,
        div_le_iff₀ hδ₀]
      linarith
    rw [evenBump_eq_one hb, mul_one]
    positivity
  · push Not at h
    have h1 : 0 < τ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp (lt_of_le_of_lt (by positivity) h))
    have h2 : 0 ≤ (δ₀ / 6) ^ 2 * evenBump (3 * τ / δ₀) :=
      mul_nonneg (sq_nonneg _) (evenBump_nonneg _)
    linarith

private lemma neckRad_pos {L δ₀ : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀) (τ : ℝ) :
    0 < neckRad L δ₀ τ :=
  mul_pos hL (Real.sqrt_pos.mpr (neckRad_inner_pos hδ₀ τ))

private lemma neckRad_le {L δ₀ τ : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀) (hτ : |τ| ≤ δ₀) :
    neckRad L δ₀ τ ≤ L * δ₀ := by
  unfold neckRad
  have h1 : τ ^ 2 + (δ₀ / 6) ^ 2 * evenBump (3 * τ / δ₀) ≤ δ₀ ^ 2 := by
    by_cases h : |τ| ≤ δ₀ / 3
    · have hsq : τ ^ 2 ≤ (δ₀ / 3) ^ 2 := by nlinarith [abs_le.mp h]
      have hb : evenBump (3 * τ / δ₀) ≤ 1 := evenBump_le_one _
      nlinarith
    · push Not at h
      have hb : 1 ≤ |3 * τ / δ₀| := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hδ₀,
          one_le_div hδ₀]
        linarith
      rw [evenBump_eq_zero hb, mul_zero, add_zero]
      nlinarith [abs_le.mp hτ]
  have h2 : Real.sqrt (τ ^ 2 + (δ₀ / 6) ^ 2 * evenBump (3 * τ / δ₀)) ≤ δ₀ :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hδ₀.le)
  nlinarith

private lemma neckRad_eq_mul_abs {L δ₀ τ : ℝ} (hδ₀ : 0 < δ₀) (hτ : δ₀ / 3 ≤ |τ|) :
    neckRad L δ₀ τ = L * |τ| := by
  unfold neckRad
  have hb : 1 ≤ |3 * τ / δ₀| := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hδ₀, one_le_div hδ₀]
    linarith
  rw [evenBump_eq_zero hb, mul_zero, add_zero, Real.sqrt_sq_eq_abs]

private lemma contDiff_neckRad {L δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ContDiff ℝ ∞ (neckRad L δ₀) := by
  unfold neckRad
  have hinner : ContDiff ℝ ∞ (fun τ : ℝ => τ ^ 2 + (δ₀ / 6) ^ 2 * evenBump (3 * τ / δ₀)) :=
    (contDiff_id.pow 2).add (contDiff_const.mul
      (contDiff_evenBump.comp ((contDiff_const.mul contDiff_id).div_const δ₀)))
  exact contDiff_const.mul (hinner.sqrt (fun τ => (neckRad_inner_pos hδ₀ τ).ne'))

private lemma contDiff_neckAng (δ₀ φ : ℝ) : ContDiff ℝ ∞ (neckAng δ₀ φ) := by
  unfold neckAng
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const δ₀).add contDiff_const))

private lemma contDiff_neckCurve {L δ₀ φ : ℝ} (hδ₀ : 0 < δ₀) :
    ContDiff ℝ ∞ (neckCurve L δ₀ φ) := by
  unfold neckCurve
  have hr : ContDiff ℝ ∞ (fun τ : ℝ => (neckRad L δ₀ τ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_neckRad hδ₀)
  have hθ : ContDiff ℝ ∞ (fun τ : ℝ => Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_neckAng δ₀ φ)))
  exact (hr.mul hθ).neg

private lemma neckCurve_ne_zero {L δ₀ φ : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀) (τ : ℝ) :
    neckCurve L δ₀ φ τ ≠ 0 := by
  unfold neckCurve
  rw [neg_ne_zero]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (neckRad_pos hL hδ₀ τ).ne')
    (Complex.exp_ne_zero _)

private lemma norm_neckCurve {L δ₀ φ : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀) (τ : ℝ) :
    ‖neckCurve L δ₀ φ τ‖ = neckRad L δ₀ τ := by
  unfold neckCurve
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (neckRad_pos hL hδ₀ τ), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma neckCurve_left {L δ₀ φ τ : ℝ} (hδ₀ : 0 < δ₀) (hτ : τ ≤ -δ₀ / 2) :
    neckCurve L δ₀ φ τ = ((L * τ : ℝ) : ℂ) := by
  have habs : δ₀ / 3 ≤ |τ| := by rw [abs_of_neg (by linarith)]; linarith
  have hr : neckRad L δ₀ τ = -L * τ := by
    rw [neckRad_eq_mul_abs hδ₀ habs, abs_of_neg (by linarith)]; ring
  have hθ : neckAng δ₀ φ τ = 0 := by
    unfold neckAng
    have hle : τ / δ₀ + 1 / 2 ≤ 0 := by
      have : τ / δ₀ ≤ -1 / 2 := by rw [div_le_iff₀ hδ₀]; linarith
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]
  simp only [neckCurve, hr, hθ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast; ring

private lemma neckCurve_right {L δ₀ φ τ : ℝ} (hδ₀ : 0 < δ₀) (hτ : δ₀ / 2 ≤ τ) :
    neckCurve L δ₀ φ τ = -((L * τ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  have habs : δ₀ / 3 ≤ |τ| := by rw [abs_of_pos (by linarith)]; linarith
  have hr : neckRad L δ₀ τ = L * τ := by
    rw [neckRad_eq_mul_abs hδ₀ habs, abs_of_pos (by linarith)]
  have hθ : neckAng δ₀ φ τ = φ := by
    unfold neckAng
    have hge : 1 ≤ τ / δ₀ + 1 / 2 := by
      have : 1 / 2 ≤ τ / δ₀ := by rw [le_div_iff₀ hδ₀]; linarith
      linarith
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]
  simp only [neckCurve, hr, hθ]
  ring

private lemma deriv_neckCurve_ne_zero {L δ₀ φ : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀) (hφ : 0 < φ)
    (τ : ℝ) : deriv (neckCurve L δ₀ φ) τ ≠ 0 := by
  have hdr : HasDerivAt (neckRad L δ₀) (deriv (neckRad L δ₀) τ) τ :=
    ((contDiff_neckRad (L := L) hδ₀).differentiable (by simp) τ).hasDerivAt
  have hdθ : HasDerivAt (neckAng δ₀ φ) (deriv (neckAng δ₀ φ) τ) τ :=
    ((contDiff_neckAng δ₀ φ).differentiable (by simp) τ).hasDerivAt
  have hrC : HasDerivAt (fun t : ℝ => (neckRad L δ₀ t : ℂ))
      ((deriv (neckRad L δ₀) τ : ℝ) : ℂ) τ := hdr.ofReal_comp
  have hθC : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (neckAng δ₀ φ t : ℂ)))
      (Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ)) *
        (Complex.I * ((deriv (neckAng δ₀ φ) τ : ℝ) : ℂ))) τ := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (neckAng δ₀ φ t : ℂ))
        (Complex.I * ((deriv (neckAng δ₀ φ) τ : ℝ) : ℂ)) τ :=
      hdθ.ofReal_comp.const_mul Complex.I
    exact h1.cexp
  have htot : HasDerivAt (neckCurve L δ₀ φ)
      (-(Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ)) *
        (((deriv (neckRad L δ₀) τ : ℝ) : ℂ) +
          Complex.I * ((neckRad L δ₀ τ * deriv (neckAng δ₀ φ) τ : ℝ) : ℂ)))) τ := by
    have hm := (hrC.mul hθC).neg
    have heq_d :
        -(((deriv (neckRad L δ₀) τ : ℝ) : ℂ) * Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ)) +
          (neckRad L δ₀ τ : ℂ) * (Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ)) *
            (Complex.I * ((deriv (neckAng δ₀ φ) τ : ℝ) : ℂ)))) =
        -(Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ)) *
          (((deriv (neckRad L δ₀) τ : ℝ) : ℂ) +
            Complex.I * ((neckRad L δ₀ τ * deriv (neckAng δ₀ φ) τ : ℝ) : ℂ))) := by
      push_cast; ring
    rw [← heq_d]
    exact hm
  rw [htot.deriv]
  intro hzero
  have hz1 : ((deriv (neckRad L δ₀) τ : ℝ) : ℂ) +
      Complex.I * ((neckRad L δ₀ τ * deriv (neckAng δ₀ φ) τ : ℝ) : ℂ) = 0 := by
    have hne : -Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (Complex.exp_ne_zero _)
    have hmul : (-Complex.exp (Complex.I * (neckAng δ₀ φ τ : ℂ))) *
        (((deriv (neckRad L δ₀) τ : ℝ) : ℂ) +
          Complex.I * ((neckRad L δ₀ τ * deriv (neckAng δ₀ φ) τ : ℝ) : ℂ)) = 0 := by
      simpa [neg_mul] using hzero
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hre : deriv (neckRad L δ₀) τ = 0 := by
    have := congrArg Complex.re hz1; simpa using this
  have him : neckRad L δ₀ τ * deriv (neckAng δ₀ φ) τ = 0 := by
    have := congrArg Complex.im hz1; simpa using this
  by_cases hmid : |τ| < δ₀ / 2
  · have hθpos : 0 < deriv (neckAng δ₀ φ) τ := by
      have ha : HasDerivAt (fun t : ℝ => t / δ₀ + 1 / 2) (1 / δ₀) τ := by
        simpa using ((hasDerivAt_id' τ).div_const δ₀).add_const (1 / 2 : ℝ)
      have hs : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition (τ / δ₀ + 1 / 2)) (τ / δ₀ + 1 / 2) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hc : HasDerivAt (neckAng δ₀ φ)
          (φ * (deriv Real.smoothTransition (τ / δ₀ + 1 / 2) * (1 / δ₀))) τ := by
        unfold neckAng
        exact (hs.comp τ ha).const_mul φ
      rw [hc.deriv]
      have h0 : 0 < τ / δ₀ + 1 / 2 := by
        have := (abs_lt.mp hmid).1
        have : -1 / 2 < τ / δ₀ := by rw [lt_div_iff₀ hδ₀]; linarith
        linarith
      have h1 : τ / δ₀ + 1 / 2 < 1 := by
        have := (abs_lt.mp hmid).2
        have : τ / δ₀ < 1 / 2 := by rw [div_lt_iff₀ hδ₀]; linarith
        linarith
      exact mul_pos hφ (mul_pos (deriv_smoothTransition_pos h0 h1) (div_pos one_pos hδ₀))
    exact (mul_pos (neckRad_pos hL hδ₀ τ) hθpos).ne' him
  · push Not at hmid
    rcases le_or_gt 0 τ with hpos | hneg
    · have hgt : δ₀ / 3 < τ := by
        have : δ₀ / 2 ≤ τ := by rwa [abs_of_nonneg hpos] at hmid
        linarith
      have heq : neckRad L δ₀ =ᶠ[𝓝 τ] fun t => L * t := by
        filter_upwards [lt_mem_nhds hgt] with t ht
        rw [neckRad_eq_mul_abs hδ₀ (by rw [abs_of_pos (by linarith)]; linarith),
          abs_of_pos (by linarith)]
      have hd : deriv (neckRad L δ₀) τ = L := by
        rw [heq.deriv_eq]; simp
      linarith
    · have hlt : τ < -(δ₀ / 3) := by
        have : δ₀ / 2 ≤ -τ := by rwa [abs_of_neg hneg] at hmid
        linarith
      have heq : neckRad L δ₀ =ᶠ[𝓝 τ] fun t => -(L * t) := by
        filter_upwards [gt_mem_nhds hlt] with t ht
        rw [neckRad_eq_mul_abs hδ₀ (by rw [abs_of_neg (by linarith)]; linarith),
          abs_of_neg (by linarith)]
        ring
      have hd : deriv (neckRad L δ₀) τ = -L := by
        rw [heq.deriv_eq]; simp
      linarith

private lemma neckCurve_open_sector {L δ₀ φ τ : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀)
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi) (hτ1 : -(δ₀ / 2) < τ) (hτ2 : τ < δ₀ / 2) :
    (neckCurve L δ₀ φ τ).im < 0 ∧
      0 < (starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) * neckCurve L δ₀ φ τ).im := by
  have hs0 : 0 < τ / δ₀ + 1 / 2 := by
    have : -1 / 2 < τ / δ₀ := by rw [lt_div_iff₀ hδ₀]; linarith
    linarith
  have hs1 : τ / δ₀ + 1 / 2 < 1 := by
    have : τ / δ₀ < 1 / 2 := by rw [div_lt_iff₀ hδ₀]; linarith
    linarith
  have hst0 : 0 < Real.smoothTransition (τ / δ₀ + 1 / 2) :=
    Real.smoothTransition.pos_of_pos hs0
  have hst1 : Real.smoothTransition (τ / δ₀ + 1 / 2) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one hs1
  have hθ0 : 0 < neckAng δ₀ φ τ := mul_pos hφ0 hst0
  have hθφ : neckAng δ₀ φ τ < φ := by
    unfold neckAng; nlinarith
  have hr : 0 < neckRad L δ₀ τ := neckRad_pos hL hδ₀ τ
  constructor
  · unfold neckCurve
    rw [Complex.neg_im, Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    have hsin : 0 < Real.sin (neckAng δ₀ φ τ) := Real.sin_pos_of_pos_of_lt_pi hθ0 (hθφ.trans hφpi)
    nlinarith
  · unfold neckCurve
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
        Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj]
      simp [map_mul]
    rw [hconj, mul_neg, mul_left_comm, ← Complex.exp_add]
    have harg : Complex.I * ((-φ : ℝ) : ℂ) + Complex.I * (neckAng δ₀ φ τ : ℂ) =
        ((neckAng δ₀ φ τ - φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.neg_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hsin : Real.sin (neckAng δ₀ φ τ - φ) < 0 := by
      have hpos : 0 < Real.sin (φ - neckAng δ₀ φ τ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hneg : Real.sin (neckAng δ₀ φ τ - φ) = -Real.sin (φ - neckAng δ₀ φ τ) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    nlinarith

private lemma neckCurve_injective {L δ₀ φ : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀)
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi) :
    Function.Injective (neckCurve L δ₀ φ) := by
  intro τ₁ τ₂ heq
  have hr_eq : neckRad L δ₀ τ₁ = neckRad L δ₀ τ₂ := by
    have := congrArg norm heq
    rwa [norm_neckCurve hL hδ₀, norm_neckCurve hL hδ₀] at this
  have hexp : Complex.exp (Complex.I * (neckAng δ₀ φ τ₁ : ℂ)) =
      Complex.exp (Complex.I * (neckAng δ₀ φ τ₂ : ℂ)) := by
    have h1 := neg_inj.mp heq
    rw [hr_eq] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (neckRad_pos hL hδ₀ τ₂).ne') h1
  have hθ_eq : neckAng δ₀ φ τ₁ = neckAng δ₀ φ τ₂ := by
    have h1 := Complex.exp_eq_exp_iff_exists_int.mp hexp
    obtain ⟨k, hk⟩ := h1
    have him : neckAng δ₀ φ τ₁ = neckAng δ₀ φ τ₂ + k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa [mul_comm Complex.I] using this
    have hb1 : 0 ≤ neckAng δ₀ φ τ₁ ∧ neckAng δ₀ φ τ₁ ≤ φ := by
      unfold neckAng
      exact ⟨mul_nonneg hφ0.le (Real.smoothTransition.nonneg _),
        by nlinarith [Real.smoothTransition.le_one (τ₁ / δ₀ + 1 / 2)]⟩
    have hb2 : 0 ≤ neckAng δ₀ φ τ₂ ∧ neckAng δ₀ φ τ₂ ≤ φ := by
      unfold neckAng
      exact ⟨mul_nonneg hφ0.le (Real.smoothTransition.nonneg _),
        by nlinarith [Real.smoothTransition.le_one (τ₂ / δ₀ + 1 / 2)]⟩
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [Real.pi_pos]
    rw [hk0] at him; simp at him; exact him
  have hst_eq : Real.smoothTransition (τ₁ / δ₀ + 1 / 2) =
      Real.smoothTransition (τ₂ / δ₀ + 1 / 2) :=
    mul_left_cancel₀ hφ0.ne' hθ_eq
  by_cases h1 : τ₁ / δ₀ + 1 / 2 ≤ 0
  · have h2 : τ₂ / δ₀ + 1 / 2 ≤ 0 := by
      rw [← Real.smoothTransition.zero_iff_nonpos, ← hst_eq, Real.smoothTransition.zero_of_nonpos h1]
    have ht1 : τ₁ ≤ -(δ₀ / 2) := by
      have : τ₁ / δ₀ ≤ -1 / 2 := by linarith
      rw [div_le_iff₀ hδ₀] at this; linarith
    have ht2 : τ₂ ≤ -(δ₀ / 2) := by
      have : τ₂ / δ₀ ≤ -1 / 2 := by linarith
      rw [div_le_iff₀ hδ₀] at this; linarith
    have ha1 : δ₀ / 3 ≤ |τ₁| := by rw [abs_of_neg (by linarith)]; linarith
    have ha2 : δ₀ / 3 ≤ |τ₂| := by rw [abs_of_neg (by linarith)]; linarith
    rw [neckRad_eq_mul_abs hδ₀ ha1, neckRad_eq_mul_abs hδ₀ ha2,
      abs_of_neg (by linarith), abs_of_neg (by linarith)] at hr_eq
    nlinarith
  · push Not at h1
    by_cases h1' : 1 ≤ τ₁ / δ₀ + 1 / 2
    · have h2' : 1 ≤ τ₂ / δ₀ + 1 / 2 := by
        rw [← Real.smoothTransition.eq_one_iff_one_le, ← hst_eq,
          Real.smoothTransition.one_of_one_le h1']
      have ht1 : δ₀ / 2 ≤ τ₁ := by
        have : 1 / 2 ≤ τ₁ / δ₀ := by linarith
        rw [le_div_iff₀ hδ₀] at this; linarith
      have ht2 : δ₀ / 2 ≤ τ₂ := by
        have : 1 / 2 ≤ τ₂ / δ₀ := by linarith
        rw [le_div_iff₀ hδ₀] at this; linarith
      have ha1 : δ₀ / 3 ≤ |τ₁| := by rw [abs_of_pos (by linarith)]; linarith
      have ha2 : δ₀ / 3 ≤ |τ₂| := by rw [abs_of_pos (by linarith)]; linarith
      rw [neckRad_eq_mul_abs hδ₀ ha1, neckRad_eq_mul_abs hδ₀ ha2,
        abs_of_pos (by linarith), abs_of_pos (by linarith)] at hr_eq
      nlinarith
    · push Not at h1'
      have h2_0 : 0 < τ₂ / δ₀ + 1 / 2 := by
        by_contra hle; push Not at hle
        have := Real.smoothTransition.zero_of_nonpos hle
        rw [← hst_eq] at this
        exact (Real.smoothTransition.pos_of_pos h1).ne' this
      have h2_1 : τ₂ / δ₀ + 1 / 2 < 1 := by
        by_contra hge; push Not at hge
        have := Real.smoothTransition.one_of_one_le hge
        rw [← hst_eq] at this
        exact (Real.smoothTransition.lt_one_of_lt_one h1').ne this
      have hinj := strictMonoOn_smoothTransition.injOn
        (show τ₁ / δ₀ + 1 / 2 ∈ Set.Icc 0 1 from ⟨h1.le, h1'.le⟩)
        (show τ₂ / δ₀ + 1 / 2 ∈ Set.Icc 0 1 from ⟨h2_0.le, h2_1.le⟩) hst_eq
      have : τ₁ / δ₀ = τ₂ / δ₀ := by linarith
      exact (div_left_inj' hδ₀.ne').mp this

private lemma cone_disjoint_rot {ζ : ℂ} (hζ : ‖ζ‖ = 1) (_hζim : 0 < ζ.im)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hc2 : 4 * c < ζ.im)
    {x₁ y₁ x₂ y₂ : ℝ} (_hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hy₁ : |y₁| ≤ c * |x₁|) (hy₂ : |y₂| ≤ c * |x₂|) :
    (x₁ : ℂ) + Complex.I * (y₁ : ℂ) ≠ ζ * ((x₂ : ℂ) + Complex.I * (y₂ : ℂ)) := by
  intro heq
  set w₁ : ℂ := (x₁ : ℂ) + Complex.I * (y₁ : ℂ)
  set w₂ : ℂ := (x₂ : ℂ) + Complex.I * (y₂ : ℂ)
  have hnorm_eq : ‖w₁‖ = ‖w₂‖ := by
    rw [heq, norm_mul, hζ, one_mul]
  have hsq_eq : x₁ ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2 := by
    have h1 : Complex.normSq w₁ = Complex.normSq w₂ := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm_eq]
    simpa [w₁, w₂, Complex.normSq_apply, sq] using h1
  have hx1_le : |x₁| ≤ 2 * |x₂| := by
    have h2 : y₂ ^ 2 ≤ c ^ 2 * x₂ ^ 2 := by
      have h2' : y₂ ^ 2 ≤ (c * |x₂|) ^ 2 := by nlinarith [abs_le.mp hy₂, abs_nonneg x₂, hc0]
      rwa [mul_pow, sq_abs] at h2'
    have hc2' : c ^ 2 ≤ 1 / 4 := by nlinarith
    have hc2x : c ^ 2 * x₂ ^ 2 ≤ (1 / 4) * x₂ ^ 2 := mul_le_mul_of_nonneg_right hc2' (sq_nonneg x₂)
    have h1 : x₁ ^ 2 ≤ 4 * x₂ ^ 2 := by linarith [sq_nonneg y₁, sq_nonneg x₂]
    have : |x₁| ^ 2 ≤ (2 * |x₂|) ^ 2 := by nlinarith [sq_abs x₁, sq_abs x₂]
    nlinarith [abs_nonneg x₁, abs_nonneg x₂]
  have hw2_ne : w₂ ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [w₂] at this
    exact hx₂ this
  have hζeq : ζ = w₁ * starRingEnd ℂ w₂ / ((x₂ ^ 2 + y₂ ^ 2 : ℝ) : ℂ) := by
    have hns : (w₂ * starRingEnd ℂ w₂ : ℂ) = ((x₂ ^ 2 + y₂ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj]
      simp [w₂, Complex.normSq_apply, sq]
    have hden : ((x₂ ^ 2 + y₂ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; positivity
    rw [eq_div_iff hden, heq, mul_assoc, hns]
  have him_eq : ζ.im = (y₁ * x₂ - x₁ * y₂) / (x₂ ^ 2 + y₂ ^ 2) := by
    have h := congrArg Complex.im hζeq
    rw [Complex.div_ofReal_im] at h
    have hnum : (w₁ * starRingEnd ℂ w₂).im = y₁ * x₂ - x₁ * y₂ := by
      simp [w₁, w₂, Complex.mul_im]; ring
    rwa [hnum] at h
  have hnum_le : |y₁ * x₂ - x₁ * y₂| ≤ 4 * c * x₂ ^ 2 := by
    have htri : |y₁ * x₂ - x₁ * y₂| ≤ |y₁| * |x₂| + |x₁| * |y₂| := by
      calc |y₁ * x₂ - x₁ * y₂| ≤ |y₁ * x₂| + |x₁ * y₂| := abs_sub _ _
        _ = |y₁| * |x₂| + |x₁| * |y₂| := by rw [abs_mul, abs_mul]
    have ht1 : |y₁| * |x₂| ≤ 2 * c * x₂ ^ 2 := by
      calc |y₁| * |x₂| ≤ (c * |x₁|) * |x₂| := mul_le_mul_of_nonneg_right hy₁ (abs_nonneg _)
        _ ≤ (c * (2 * |x₂|)) * |x₂| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1_le hc0) (abs_nonneg x₂)
        _ = 2 * c * (|x₂| * |x₂|) := by ring
        _ = 2 * c * x₂ ^ 2 := by rw [← sq, sq_abs]
    have ht2 : |x₁| * |y₂| ≤ 2 * c * x₂ ^ 2 := by
      calc |x₁| * |y₂| ≤ (2 * |x₂|) * (c * |x₂|) :=
            mul_le_mul hx1_le hy₂ (abs_nonneg _) (by positivity)
        _ = 2 * c * (|x₂| * |x₂|) := by ring
        _ = 2 * c * x₂ ^ 2 := by rw [← sq, sq_abs]
    linarith
  have hden_ge : x₂ ^ 2 ≤ x₂ ^ 2 + y₂ ^ 2 := by linarith [sq_nonneg y₂]
  have hpos : 0 < x₂ ^ 2 := sq_pos_of_ne_zero hx₂
  have hle : ζ.im ≤ 4 * c := by
    rw [him_eq]
    calc (y₁ * x₂ - x₁ * y₂) / (x₂ ^ 2 + y₂ ^ 2)
        ≤ |y₁ * x₂ - x₁ * y₂| / (x₂ ^ 2 + y₂ ^ 2) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ (4 * c * x₂ ^ 2) / (x₂ ^ 2 + y₂ ^ 2) :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg x₂, mul_nonneg hc0 (sq_nonneg x₂)]) (by linarith)
      _ ≤ (4 * c * x₂ ^ 2) / x₂ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hpos hden_ge
      _ = 4 * c := by field_simp [hpos.ne']
  linarith

private lemma linearIndependent_two_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (v w : E) :
    LinearIndependent ℝ ![v, w] ↔ ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have h0 := h ![a, b] (by simpa [Fin.sum_univ_two] using hab)
    exact ⟨by simpa using h0 0, by simpa using h0 1⟩
  · intro h g hg
    have hab := h (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
    intro i; fin_cases i <;> [exact hab.1; exact hab.2]

private lemma linearIndependent_of_symp_ne_zero {v w : ℂ × ℂ}
    (h : (starRingEnd ℂ v.1 * w.1 + starRingEnd ℂ v.2 * w.2).im ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  rw [linearIndependent_two_iff]
  intro a b hab
  have h1 : a • v.1 + b • w.1 = 0 := congrArg Prod.fst hab
  have h2 : a • v.2 + b • w.2 = 0 := congrArg Prod.snd hab
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    subst ha
    simp only [zero_smul, zero_add] at h1 h2
    by_contra hb
    have hw1 : w.1 = 0 := (smul_eq_zero.mp h1).resolve_left hb
    have hw2 : w.2 = 0 := (smul_eq_zero.mp h2).resolve_left hb
    simp [hw1, hw2] at h
  · exfalso
    have hv1 : v.1 = (-(b / a) : ℝ) • w.1 := by
      have : a • v.1 = (-b) • w.1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
      calc v.1 = a⁻¹ • (a • v.1) := by rw [inv_smul_smul₀ ha]
        _ = a⁻¹ • ((-b) • w.1) := by rw [this]
        _ = (-(b / a) : ℝ) • w.1 := by rw [smul_smul]; congr 1; ring
    have hv2 : v.2 = (-(b / a) : ℝ) • w.2 := by
      have : a • v.2 = (-b) • w.2 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
      calc v.2 = a⁻¹ • (a • v.2) := by rw [inv_smul_smul₀ ha]
        _ = a⁻¹ • ((-b) • w.2) := by rw [this]
        _ = (-(b / a) : ℝ) • w.2 := by rw [smul_smul]; congr 1; ring
    apply h
    rw [hv1, hv2]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    have hre : ((starRingEnd ℂ w.1 * w.1).im = 0) ∧ ((starRingEnd ℂ w.2 * w.2).im = 0) := by
      constructor <;> [rw [mul_comm, Complex.mul_conj]; rw [mul_comm, Complex.mul_conj]] <;> simp
    have : (((-(b / a) : ℝ) : ℂ) * starRingEnd ℂ w.1 * w.1 +
        ((-(b / a) : ℝ) : ℂ) * starRingEnd ℂ w.2 * w.2) =
        ((-(b / a) : ℝ) : ℂ) * (starRingEnd ℂ w.1 * w.1 + starRingEnd ℂ w.2 * w.2) := by ring
    rw [this, Complex.im_ofReal_mul, Complex.add_im, hre.1, hre.2, add_zero, mul_zero]

/- ## Section 2: Constant-speed 1-periodic smooth curve `α`, tangent `T`, curvature `κ` -/

private structure CurveData (γ : Circle → ℝ²) where
  α : ℝ → ℂ
  τ : ℝ → ℝ
  L : ℝ
  hL : 0 < L
  hα_smooth : ContDiff ℝ ∞ α
  hα_per : ∀ s, α (s + 1) = α s
  hα_eq_eγ : ∀ s, α s = Complex.orthonormalBasisOneI.repr.symm (γ (Circle.exp (2 * Real.pi * τ s)))
  hα_inj : ∀ s t, α s = α t ↔ ∃ k : ℤ, s = t + k
  hα_speed : ∀ s, ‖deriv α s‖ = L

private lemma circle_embed_deriv_ne_zero (γ : Circle → ℝ²)
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) (t : ℝ) :
    deriv (fun s : ℝ => Complex.orthonormalBasisOneI.repr.symm (γ (Circle.exp (2 * Real.pi * s)))) t ≠ 0 := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let c0 : ℝ → ℝ² := fun s => γ (Circle.exp (2 * Real.pi * s))
  have hc0_smooth : ContDiff ℝ ∞ c0 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 1) ∞ (fun s : ℝ => Circle.exp (2 * Real.pi * s)) :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
    have h2 : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 2) ∞ c0 := hγ.contMDiff.comp h1
    exact contMDiff_iff_contDiff.mp h2
  have hc0_diff : DifferentiableAt ℝ c0 t := (hc0_smooth.differentiable (by simp) t)
  have hderiv_e : deriv (fun s => e (c0 s)) t = e (deriv c0 t) := by
    have hd : HasDerivAt (fun s => e (c0 s)) (e (deriv c0 t)) t :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        hc0_diff.hasDerivAt
    exact hd.deriv
  rw [hderiv_e]
  intro h0
  have hc0_zero : deriv c0 t = 0 := e.injective (by simpa using h0)
  obtain ⟨F, _, _, hImm⟩ := hγ.isImmersion
  set x : Circle := Circle.exp (2 * Real.pi * t)
  have hx := hImm.isImmersionAt x
  let φ := hx.domChart
  let ψc := hx.codChart
  let eqv := hx.equiv
  have hφ_mem : φ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := hx.domChart_mem_maximalAtlas
  have hψ_mem : ψc ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ℝ² := hx.codChart_mem_maximalAtlas
  have hx_src : x ∈ φ.source := hx.mem_domChart_source
  have hγx_src : γ x ∈ ψc.source := hx.mem_codChart_source
  let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun s => φ (Circle.exp (2 * Real.pi * s))
  have hcont_exp : Continuous (fun s : ℝ => Circle.exp (2 * Real.pi * s)) :=
    (contMDiff_circleExp (m := ∞)).continuous.comp (continuous_const.mul continuous_id)
  have hnhds_φ : ∀ᶠ s in 𝓝 t, Circle.exp (2 * Real.pi * s) ∈ φ.source :=
    hcont_exp.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hx_src)
  have hg_diff : DifferentiableAt ℝ g t := by
    have hφ_cmd : ContMDiffAt (𝓡 1) (𝓡 1) ∞ φ x :=
      contMDiffAt_of_mem_maximalAtlas hφ_mem hx_src
    have hexp_cmd : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞
        (fun s : ℝ => Circle.exp (2 * Real.pi * s)) t :=
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).contMDiffAt
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g t := hφ_cmd.comp t hexp_cmd
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
  have hg_ne : deriv g t ≠ 0 := by
    intro hgz
    let coe_φ : EuclideanSpace ℝ (Fin 1) → ℂ := fun y => ((φ.symm y : Circle) : ℂ)
    have hcoe_diff : DifferentiableAt ℝ coe_φ (g t) := by
      have hsymm_cmd : ContMDiffAt (𝓡 1) (𝓡 1) ∞ φ.symm (g t) :=
        contMDiffAt_symm_of_mem_maximalAtlas hφ_mem (φ.map_source hx_src)
      let coe_c : Circle → ℂ := (↑)
      have hsph : ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ coe_c := by
        have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
        exact contMDiff_coe_sphere
      have hsph_cmd : ContMDiffAt (𝓡 1) (𝓘(ℝ, ℂ)) ∞ coe_c (φ.symm (g t)) := hsph.contMDiffAt
      have hcomp : ContMDiffAt (𝓡 1) (𝓘(ℝ, ℂ)) ∞ coe_φ (g t) := hsph_cmd.comp (g t) hsymm_cmd
      exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
    have hu_eq : (fun s : ℝ => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)) =ᶠ[𝓝 t]
        (fun s => coe_φ (g s)) := by
      filter_upwards [hnhds_φ] with s hs
      simp only [coe_φ, g, φ.left_inv hs]
      rfl
    have hu_deriv1 : HasDerivAt (fun s => coe_φ (g s))
        (fderiv ℝ coe_φ (g t) (deriv g t)) t :=
      hcoe_diff.hasFDerivAt.comp_hasDerivAt t hg_diff.hasDerivAt
    have hu_deriv2 : HasDerivAt
        (fun s : ℝ => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
        have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        exact hlin.ofReal_comp.mul_const Complex.I
      exact h1.cexp
    have heq_d := (hu_deriv2.congr_of_eventuallyEq hu_eq.symm).unique hu_deriv1
    rw [hgz, map_zero] at heq_d
    have hne : Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ?_ Complex.I_ne_zero)
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact hne heq_d
  have hψ_diff : DifferentiableAt ℝ ψc (γ x) := by
    have hcmd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ ψc (γ x) :=
      contMDiffAt_of_mem_maximalAtlas hψ_mem hγx_src
    exact (contMDiffAt_iff_contDiffAt.mp hcmd).differentiableAt (by simp)
  have hloc_eq : (fun s => ψc (c0 s)) =ᶠ[𝓝 t] (fun s => eqv (g s, (0 : F))) := by
    filter_upwards [hnhds_φ] with s hs
    have hmem : g s ∈ (φ.extend (𝓡 1)).target := by
      simpa [OpenPartialHomeomorph.extend] using φ.map_source hs
    have hw := hx.writtenInCharts hmem
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hw
    have hsym : φ.symm (g s) = Circle.exp (2 * Real.pi * s) := φ.left_inv hs
    simpa [c0, hsym, φ, ψc, eqv] using hw
  have hd_lhs : HasDerivAt (fun s => ψc (c0 s)) (fderiv ℝ ψc (γ x) (deriv c0 t)) t :=
    hψ_diff.hasFDerivAt.comp_hasDerivAt t hc0_diff.hasDerivAt
  have hd_rhs : HasDerivAt (fun s => eqv (g s, (0 : F))) (eqv (deriv g t, (0 : F))) t := by
    have hp : HasDerivAt (fun s => (g s, (0 : F))) (deriv g t, (0 : F)) t :=
      hg_diff.hasDerivAt.prodMk (hasDerivAt_const t (0 : F))
    exact eqv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp
  have heq_d := (hd_lhs.congr_of_eventuallyEq hloc_eq.symm).unique hd_rhs
  rw [hc0_zero, map_zero] at heq_d
  have hpair : (deriv g t, (0 : F)) = (0 : EuclideanSpace ℝ (Fin 1) × F) :=
    eqv.injective (by simpa using heq_d.symm)
  exact hg_ne (congrArg Prod.fst hpair)

private lemma exists_curveData (γ : Circle → ℝ²) (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) :
    Nonempty (CurveData γ) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let c : ℝ → ℂ := fun t => e (γ (Circle.exp (2 * Real.pi * t)))
  have hc_smooth : ContDiff ℝ ∞ c := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 1) ∞ (fun s : ℝ => Circle.exp (2 * Real.pi * s)) :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
    have h2 : ContDiff ℝ ∞ (fun s : ℝ => γ (Circle.exp (2 * Real.pi * s))) :=
      contMDiff_iff_contDiff.mp (hγ.contMDiff.comp h1)
    exact e.toContinuousLinearEquiv.contDiff.comp h2
  have hc_per : ∀ t, c (t + 1) = c t := fun t => by
    simp only [c, mul_add, mul_one, Circle.exp_add_two_pi]
  have hc_inj : ∀ s t, c s = c t ↔ ∃ k : ℤ, s = t + k := fun s t => by
    simp only [c]
    constructor
    · intro h
      have h1 := Circle.exp_eq_exp.mp (hγ.isEmbedding.injective (e.injective h))
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have : 2 * Real.pi * s = 2 * Real.pi * (t + k) := by linarith
      exact mul_left_cancel₀ hpi this
    · rintro ⟨k, rfl⟩
      congr 2
      rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ)]
      exact Circle.exp_eq_exp.mpr ⟨k, rfl⟩
  have hcd_ne : ∀ t, deriv c t ≠ 0 := circle_embed_deriv_ne_zero γ hγ
  have hcd_smooth : ContDiff ℝ ∞ (deriv c) := by
    rw [contDiff_infty_iff_deriv] at hc_smooth
    exact hc_smooth.2
  have hcd_per : ∀ t, deriv c (t + 1) = deriv c t := fun t => by
    have h1 : (fun s => c (s + 1)) = c := funext hc_per
    have hd : HasDerivAt (fun s => c (s + 1)) (deriv c (t + 1)) t := by
      have h := ((hc_smooth.differentiable (by simp) (t + 1)).hasDerivAt).scomp t
        ((hasDerivAt_id' t).add_const 1)
      rwa [one_smul] at h
    rw [h1] at hd
    exact hd.deriv.symm
  let speed : ℝ → ℝ := fun t => ‖deriv c t‖
  have hspeed_pos : ∀ t, 0 < speed t := fun t => norm_pos_iff.mpr (hcd_ne t)
  have hspeed_per : ∀ t, speed (t + 1) = speed t := fun t => by simp [speed, hcd_per]
  have hspeed_smooth : ContDiff ℝ ∞ speed := by
    have hsq : ContDiff ℝ ∞ (fun t => (deriv c t).re ^ 2 + (deriv c t).im ^ 2) :=
      ((Complex.reCLM.contDiff.comp hcd_smooth).pow 2).add
        ((Complex.imCLM.contDiff.comp hcd_smooth).pow 2)
    have hpos : ∀ t, (deriv c t).re ^ 2 + (deriv c t).im ^ 2 ≠ 0 := fun t => by
      have : 0 < ‖deriv c t‖ ^ 2 := sq_pos_of_pos (hspeed_pos t)
      have hns : (deriv c t).re ^ 2 + (deriv c t).im ^ 2 = ‖deriv c t‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linarith
    have heq : speed = fun t => Real.sqrt ((deriv c t).re ^ 2 + (deriv c t).im ^ 2) := by
      funext t
      have hns : (deriv c t).re ^ 2 + (deriv c t).im ^ 2 = ‖deriv c t‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hns, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact hsq.sqrt hpos
  let L : ℝ := ∫ u in (0 : ℝ)..1, speed u
  have hL : 0 < L :=
    intervalIntegral.integral_pos zero_lt_one hspeed_smooth.continuous.continuousOn
      (fun u _ => (hspeed_pos u).le) ⟨0, Set.left_mem_Icc.mpr zero_le_one, hspeed_pos 0⟩
  let σ : ℝ → ℝ := fun t => (1 / L) * ∫ u in (0 : ℝ)..t, speed u
  have hσ_deriv : ∀ t, HasDerivAt σ (speed t / L) t := fun t => by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hspeed_smooth.continuous.intervalIntegrable 0 t)
      (hspeed_smooth.continuous.stronglyMeasurableAtFilter _ _)
      hspeed_smooth.continuous.continuousAt
    have h := hi.const_mul (1 / L)
    rwa [show (1 / L) * speed t = speed t / L by ring] at h
  have hσ_smooth : ContDiff ℝ ∞ σ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hσ_deriv t).differentiableAt, ?_⟩
    have heq : deriv σ = fun t => speed t / L := funext fun t => (hσ_deriv t).deriv
    rw [heq]
    exact hspeed_smooth.div_const L
  have hσ_mono : StrictMono σ :=
    strictMono_of_deriv_pos fun t => by
      rw [(hσ_deriv t).deriv]; exact div_pos (hspeed_pos t) hL
  have hσ_per : ∀ t, σ (t + 1) = σ t + 1 := fun t => by
    simp only [σ]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hspeed_smooth.continuous.intervalIntegrable 0 t)
      (hspeed_smooth.continuous.intervalIntegrable t (t + 1))
    have hshift : (∫ u in t..(t + 1), speed u) = L := by
      have hper : Function.Periodic speed 1 := hspeed_per
      simpa [L, zero_add] using hper.intervalIntegral_add_eq t 0
    rw [← h1, hshift, mul_add, one_div_mul_cancel hL.ne']
  have hσ_shift_int : ∀ (k : ℤ) (t : ℝ), σ (t + k) = σ t + k :=
    fun k t => quasiperiodic_int_shift hσ_per k t
  have hσ_surj : Function.Surjective σ := by
    intro y
    have h0 : σ 0 = 0 := by simp [σ]
    have hlo : ∃ a : ℝ, σ a ≤ y := ⟨(⌊y⌋ : ℝ), by
      have := hσ_shift_int ⌊y⌋ 0
      rw [zero_add, h0, zero_add] at this
      rw [this]; exact Int.floor_le y⟩
    have hhi : ∃ b : ℝ, y ≤ σ b := ⟨(⌈y⌉ : ℝ), by
      have := hσ_shift_int ⌈y⌉ 0
      rw [zero_add, h0, zero_add] at this
      rw [this]; exact Int.le_ceil y⟩
    obtain ⟨a, ha⟩ := hlo
    obtain ⟨b, hb⟩ := hhi
    have hab : a ≤ b := by
      by_contra hlt; push Not at hlt
      linarith [hσ_mono hlt]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hσ_smooth.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨t, ht⟩
  let τ : ℝ → ℝ := Function.surjInv hσ_surj
  have hστ : ∀ s, σ (τ s) = s := Function.surjInv_eq hσ_surj
  have hτσ : ∀ t, τ (σ t) = t := fun t => hσ_mono.injective (hστ (σ t))
  have hτ_per : ∀ s, τ (s + 1) = τ s + 1 := fun s => by
    apply hσ_mono.injective
    rw [hστ, hσ_per, hστ]
  have hτ_shift : ∀ (k : ℤ) (s : ℝ), τ (s + k) = τ s + k := fun k s => by
    apply hσ_mono.injective
    rw [hστ, hσ_shift_int, hστ]
  have hτ_smooth : ContDiff ℝ ∞ τ := by
    rw [contDiff_iff_contDiffAt]
    intro s
    set a := τ s
    have hd_pos : speed a / L ≠ 0 := (div_pos (hspeed_pos a) hL).ne'
    let eqv : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (speed a / L) hd_pos)
    have hf' : HasFDerivAt σ (eqv : ℝ →L[ℝ] ℝ) a := by
      have hd := (hσ_deriv a).hasFDerivAt
      have heqv : (eqv : ℝ →L[ℝ] ℝ) = (1 : ℝ →L[ℝ] ℝ).smulRight (speed a / L) := by
        apply ContinuousLinearMap.ext; intro v
        simp [eqv, ContinuousLinearEquiv.unitsEquivAut]
      rwa [heqv]
    have hloc := hσ_smooth.contDiffAt.to_localInverse hf' (by simp)
    have heq : τ =ᶠ[𝓝 (σ a)] (hσ_smooth.contDiffAt.localInverse hf' (by simp)) := by
      apply (hσ_smooth.contDiffAt.hasStrictFDerivAt' hf' (by simp)).localInverse_unique
      exact Filter.Eventually.of_forall hτσ
    rw [hστ s] at hloc heq
    exact hloc.congr_of_eventuallyEq heq
  have hτ_deriv : ∀ s, HasDerivAt τ (L / speed (τ s)) s := fun s => by
    have h1 := (hσ_deriv (τ s)).comp s ((hτ_smooth.differentiable (by simp) s).hasDerivAt)
    have h2 : HasDerivAt (fun x => σ (τ x)) 1 s := by
      have heq : (fun x => σ (τ x)) = id := funext hστ
      rw [heq]; exact hasDerivAt_id s
    have hmul : speed (τ s) / L * deriv τ s = 1 := h1.unique h2
    have hval : deriv τ s = L / speed (τ s) := by
      have hs := (hspeed_pos (τ s)).ne'
      field_simp [hs, hL.ne'] at hmul ⊢
      linarith
    rw [← hval]
    exact (hτ_smooth.differentiable (by simp) s).hasDerivAt
  let α : ℝ → ℂ := fun s => c (τ s)
  refine ⟨⟨α, τ, L, hL, hc_smooth.comp hτ_smooth, ?_, ?_, ?_, ?_⟩⟩
  · intro s; simp only [α, hτ_per, hc_per]
  · intro s; rfl
  · intro s t
    simp only [α, hc_inj]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg σ hk
      rw [hστ, hσ_shift_int, hστ] at this
      exact this
    · rintro ⟨k, rfl⟩
      exact ⟨k, hτ_shift k t⟩
  · intro s
    have hd : HasDerivAt α ((L / speed (τ s)) • deriv c (τ s)) s :=
      ((hc_smooth.differentiable (by simp) (τ s)).hasDerivAt).scomp s (hτ_deriv s)
    rw [hd.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hL (hspeed_pos (τ s)))]
    have hs : speed (τ s) ≠ 0 := (hspeed_pos (τ s)).ne'
    change L / speed (τ s) * speed (τ s) = L
    field_simp [hs]

namespace CurveData

variable {γ : Circle → ℝ²} (C : CurveData γ)

private def T (s : ℝ) : ℂ := deriv C.α s / (C.L : ℂ)

private lemma T_smooth : ContDiff ℝ ∞ C.T :=
  ((contDiff_infty_iff_deriv.mp C.hα_smooth).2).div_const (C.L : ℂ)

private lemma T_per (s : ℝ) : C.T (s + 1) = C.T s := by
  simp only [T]
  congr 1
  have h1 : (fun u => C.α (u + 1)) = C.α := funext C.hα_per
  have hd : HasDerivAt (fun u => C.α (u + 1)) (deriv C.α (s + 1)) s := by
    have h := ((C.hα_smooth.differentiable (by simp) (s + 1)).hasDerivAt).scomp s
      ((hasDerivAt_id' s).add_const 1)
    rwa [one_smul] at h
  rw [h1] at hd
  exact hd.deriv.symm

private lemma norm_T (s : ℝ) : ‖C.T s‖ = 1 := by
  simp only [T, norm_div, C.hα_speed, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos C.hL, div_self C.hL.ne']

private lemma conj_T_mul_T (s : ℝ) : starRingEnd ℂ (C.T s) * C.T s = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, C.norm_T]
  norm_num

private lemma deriv_α_eq (s : ℝ) : deriv C.α s = (C.L : ℂ) * C.T s := by
  simp only [T]
  have hL : (C.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr C.hL.ne'
  field_simp [hL]

private def κ (s : ℝ) : ℝ := ((starRingEnd ℂ (C.T s)) * deriv C.T s).im / C.L

private lemma κ_smooth : ContDiff ℝ ∞ C.κ := by
  have hTd : ContDiff ℝ ∞ (deriv C.T) := (contDiff_infty_iff_deriv.mp C.T_smooth).2
  have hconj : ContDiff ℝ ∞ (fun s => starRingEnd ℂ (C.T s)) :=
    Complex.conjCLE.contDiff.comp C.T_smooth
  exact (Complex.imCLM.contDiff.comp (hconj.mul hTd)).div_const C.L

private lemma κ_per (s : ℝ) : C.κ (s + 1) = C.κ s := by
  simp only [κ, C.T_per]
  congr 3
  have h1 : (fun u => C.T (u + 1)) = C.T := funext C.T_per
  have hd : HasDerivAt (fun u => C.T (u + 1)) (deriv C.T (s + 1)) s := by
    have h := ((C.T_smooth.differentiable (by simp) (s + 1)).hasDerivAt).scomp s
      ((hasDerivAt_id' s).add_const 1)
    rwa [one_smul] at h
  rw [h1] at hd
  exact hd.deriv.symm

private lemma deriv_T_eq (s : ℝ) : deriv C.T s = Complex.I * ((C.κ s * C.L : ℝ) : ℂ) * C.T s := by
  have hsq : ∀ u, (C.T u).re ^ 2 + (C.T u).im ^ 2 = 1 := fun u => by
    have := C.norm_T u
    have hns : (C.T u).re ^ 2 + (C.T u).im ^ 2 = ‖C.T u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns, this, one_pow]
  have hd_re : HasDerivAt (fun u => (C.T u).re) (deriv C.T s).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((C.T_smooth.differentiable (by simp) s).hasDerivAt)
  have hd_im : HasDerivAt (fun u => (C.T u).im) (deriv C.T s).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      ((C.T_smooth.differentiable (by simp) s).hasDerivAt)
  have hd_sum : HasDerivAt (fun u => (C.T u).re ^ 2 + (C.T u).im ^ 2)
      (2 * (C.T s).re * (deriv C.T s).re + 2 * (C.T s).im * (deriv C.T s).im) s := by
    have h1 : HasDerivAt (fun u => (C.T u).re ^ 2) (2 * (C.T s).re * (deriv C.T s).re) s := by
      have h := (hasDerivAt_pow 2 (C.T s).re).comp s hd_re
      rwa [show ((2 : ℕ) : ℝ) * (C.T s).re ^ (2 - 1) * (deriv C.T s).re =
        2 * (C.T s).re * (deriv C.T s).re by norm_num] at h
    have h2 : HasDerivAt (fun u => (C.T u).im ^ 2) (2 * (C.T s).im * (deriv C.T s).im) s := by
      have h := (hasDerivAt_pow 2 (C.T s).im).comp s hd_im
      rwa [show ((2 : ℕ) : ℝ) * (C.T s).im ^ (2 - 1) * (deriv C.T s).im =
        2 * (C.T s).im * (deriv C.T s).im by norm_num] at h
    exact h1.add h2
  have hd_zero : HasDerivAt (fun u => (C.T u).re ^ 2 + (C.T u).im ^ 2) 0 s := by
    have heq : (fun u => (C.T u).re ^ 2 + (C.T u).im ^ 2) = fun _ => (1 : ℝ) := funext hsq
    rw [heq]; exact hasDerivAt_const s (1 : ℝ)
  have hre0 : ((starRingEnd ℂ (C.T s)) * deriv C.T s).re = 0 := by
    have h0 := hd_sum.unique hd_zero
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  have hprod : starRingEnd ℂ (C.T s) * deriv C.T s = Complex.I * ((C.κ s * C.L : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hre0]
    · simp only [κ, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, one_mul, mul_zero, zero_add]
      exact (div_mul_cancel₀ _ C.hL.ne').symm
  calc deriv C.T s = (C.T s * starRingEnd ℂ (C.T s)) * deriv C.T s := by
        rw [mul_comm (C.T s), C.conj_T_mul_T, one_mul]
    _ = C.T s * (starRingEnd ℂ (C.T s) * deriv C.T s) := by ring
    _ = C.T s * (Complex.I * ((C.κ s * C.L : ℝ) : ℂ)) := by rw [hprod]
    _ = Complex.I * ((C.κ s * C.L : ℝ) : ℂ) * C.T s := by ring

private lemma exists_periodic_bound {f : ℝ → ℝ} (hf : Continuous f) (hper : ∀ u, f (u + 1) = f u) :
    ∃ M : ℝ, 0 < M ∧ ∀ u, |f u| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M₀ 1, by positivity, fun u => ?_⟩
  have hshift : ∀ (k : ℤ) (x : ℝ), f (x + k) = f x :=
    fun k x => periodic_int_shift hper k x
  have hfrac : Int.fract u ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have heq : f u = f (Int.fract u) := by
    have : u = Int.fract u + (⌊u⌋ : ℤ) := by unfold Int.fract; ring
    conv_lhs => rw [this]
    exact hshift ⌊u⌋ (Int.fract u)
  rw [heq]
  exact (hM₀ _ hfrac).trans (le_max_left _ _)

private lemma exists_chord_arc_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℝ, |v| ≤ 1 / 2 → c * |v| ≤ ‖C.α (u + v) - C.α u‖ := by
  have hα2_cont : Continuous (fun u => ‖deriv (deriv C.α) u‖) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp C.hα_smooth).2).2.continuous).norm
  have hα2_per : ∀ u, ‖deriv (deriv C.α) (u + 1)‖ = ‖deriv (deriv C.α) u‖ := fun u => by
    have h1 : ∀ x, deriv C.α (x + 1) = deriv C.α x := fun x => by
      have : C.T (x + 1) = C.T x := C.T_per x
      rw [C.deriv_α_eq, C.deriv_α_eq, this]
    have hd : HasDerivAt (fun x => deriv C.α (x + 1)) (deriv (deriv C.α) (u + 1)) u := by
      have h := (((contDiff_infty_iff_deriv.mp C.hα_smooth).2.differentiable (by simp)
        (u + 1)).hasDerivAt).scomp u ((hasDerivAt_id' u).add_const 1)
      rwa [one_smul] at h
    rw [show (fun x => deriv C.α (x + 1)) = deriv C.α from funext h1] at hd
    rw [hd.deriv]
  obtain ⟨M₂, hM₂, hM₂_le⟩ := exists_periodic_bound hα2_cont hα2_per
  set δ := min (1 / 4 : ℝ) (C.L / (2 * M₂))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos C.hL (by positivity))
  -- On the compact set [0, 1] × ([-1/2, -δ] ∪ [δ, 1/2]), ‖α(u+v) - α(u)‖ > 0
  let K : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ (Set.Icc (-(1 / 2)) (-δ) ∪ Set.Icc δ (1 / 2))
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
  have hK_ne : K.Nonempty := ⟨(0, 1 / 2), ⟨left_mem_Icc.mpr zero_le_one,
    Or.inr ⟨(min_le_left _ _).trans (by norm_num), le_rfl⟩⟩⟩
  have hf_cont : Continuous (fun p : ℝ × ℝ => ‖C.α (p.1 + p.2) - C.α p.1‖) :=
    ((C.hα_smooth.continuous.comp (continuous_fst.add continuous_snd)).sub
      (C.hα_smooth.continuous.comp continuous_fst)).norm
  obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont.continuousOn
  have hm_pos : 0 < ‖C.α (p₀.1 + p₀.2) - C.α p₀.1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    obtain ⟨k, hk⟩ := (C.hα_inj _ _).mp heq
    have hv : p₀.2 = (k : ℝ) := by linarith
    rcases hp₀K.2 with hneg | hpos
    · have hk_lt : (k : ℝ) < 0 := by linarith [hneg.2]
      have hk_ge : -(1 / 2 : ℝ) ≤ (k : ℝ) := by linarith [hneg.1]
      have : k ≤ -1 := Int.le_sub_one_of_lt (by exact_mod_cast hk_lt)
      have : (k : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    · have hk_gt : (0 : ℝ) < (k : ℝ) := by linarith [hpos.1]
      have hk_le : (k : ℝ) ≤ 1 / 2 := by linarith [hpos.2]
      have : 1 ≤ k := Int.add_one_le_of_lt (by exact_mod_cast hk_gt)
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
  set m := ‖C.α (p₀.1 + p₀.2) - C.α p₀.1‖
  refine ⟨min (C.L / 2) (2 * m), lt_min (by have := C.hL; positivity) (by positivity), fun u v hv => ?_⟩
  by_cases hsmall : |v| ≤ δ
  · -- Taylor bound: ‖α(u+v) - α(u) - v • α'(u)‖ ≤ M₂ * v^2
    let g : ℝ → ℂ := fun t => C.α (u + t) - C.α u - (t : ℂ) * deriv C.α u
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ t, HasDerivAt g (deriv C.α (u + t) - deriv C.α u) t := fun t => by
      have h1 : HasDerivAt (fun s => C.α (u + s)) (deriv C.α (u + t)) t := by
        have h := ((C.hα_smooth.differentiable (by simp) (u + t)).hasDerivAt).scomp t
          ((hasDerivAt_id' t).const_add u)
        rwa [one_smul] at h
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * deriv C.α u) (deriv C.α u) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const (deriv C.α u)
      exact (h1.sub_const (C.α u)).sub h2
    have hbound_d : ∀ t, ‖deriv C.α (u + t) - deriv C.α u‖ ≤ M₂ * |t| := fun t => by
      have hlip : ∀ x ∈ convexHull ℝ ({u, u + t} : Set ℝ), ‖deriv (deriv C.α) x‖ ≤ M₂ := fun x _ => by
        simpa [abs_of_nonneg (norm_nonneg _)] using hM₂_le x
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ => ((contDiff_infty_iff_deriv.mp C.hα_smooth).2.differentiable (by simp) x))
        (fun x _ => by simpa [abs_of_nonneg (norm_nonneg _)] using hM₂_le x)
        convex_univ (mem_univ u) (mem_univ (u + t))
      simpa [add_sub_cancel_left] using hmv
    have hgb : ‖g v‖ ≤ (M₂ * |v|) * |v| := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := g) (s := Set.Icc (-|v|) |v|) (C := M₂ * |v|)
        (fun t _ => (hg_deriv t).differentiableAt)
        (fun t ht => by
          rw [(hg_deriv t).deriv]
          exact (hbound_d t).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM₂.le))
        (convex_Icc _ _)
        ⟨by linarith [abs_nonneg v], abs_nonneg v⟩
        ⟨neg_abs_le v, le_abs_self v⟩
      simpa [hg0] using hmv
    have htri : ‖(v : ℂ) * deriv C.α u‖ - ‖g v‖ ≤ ‖C.α (u + v) - C.α u‖ := by
      have : (v : ℂ) * deriv C.α u = (C.α (u + v) - C.α u) - g v := by simp [g]
      have h1 := norm_sub_le (C.α (u + v) - C.α u) (g v)
      rw [← this] at h1
      linarith
    have hv_norm : ‖(v : ℂ) * deriv C.α u‖ = C.L * |v| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, C.hα_speed]; ring
    have hM2v : M₂ * |v| ≤ C.L / 2 := by
      have h1 : |v| ≤ C.L / (2 * M₂) := hsmall.trans (min_le_right _ _)
      have h2 : M₂ * |v| ≤ M₂ * (C.L / (2 * M₂)) := mul_le_mul_of_nonneg_left h1 hM₂.le
      have h3 : M₂ * (C.L / (2 * M₂)) = C.L / 2 := by field_simp [hM₂.ne']
      linarith
    calc min (C.L / 2) (2 * m) * |v|
        ≤ (C.L / 2) * |v| := mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      _ ≤ C.L * |v| - (M₂ * |v|) * |v| := by nlinarith [abs_nonneg v]
      _ ≤ ‖(v : ℂ) * deriv C.α u‖ - ‖g v‖ := by linarith
      _ ≤ ‖C.α (u + v) - C.α u‖ := htri
  · push Not at hsmall
    have hshift : ∀ (k : ℤ) (x : ℝ), C.α (x + k) = C.α x :=
      fun k x => periodic_int_shift C.hα_per k x
    have hu_eq : C.α (u + v) - C.α u = C.α (Int.fract u + v) - C.α (Int.fract u) := by
      have h1 : C.α u = C.α (Int.fract u) := by
        conv_lhs => rw [show u = Int.fract u + (⌊u⌋ : ℤ) by unfold Int.fract; ring]
        exact hshift ⌊u⌋ (Int.fract u)
      have h2 : C.α (u + v) = C.α (Int.fract u + v) := by
        conv_lhs => rw [show u + v = (Int.fract u + v) + (⌊u⌋ : ℤ) by unfold Int.fract; ring]
        exact hshift ⌊u⌋ (Int.fract u + v)
      rw [h1, h2]
    rw [hu_eq]
    have hmem : (Int.fract u, v) ∈ K := by
      refine ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩
      rcases le_or_gt 0 v with hv0 | hv0
      · exact Or.inr ⟨by rw [abs_of_nonneg hv0] at hsmall; exact hsmall.le, (abs_le.mp hv).2⟩
      · exact Or.inl ⟨(abs_le.mp hv).1, by rw [abs_of_neg hv0] at hsmall; linarith⟩
    have hm_le : m ≤ ‖C.α (Int.fract u + v) - C.α (Int.fract u)‖ := hp₀min hmem
    calc min (C.L / 2) (2 * m) * |v|
        ≤ (2 * m) * (1 / 2) := mul_le_mul (min_le_right _ _) hv (abs_nonneg _) (by positivity)
      _ = m := by ring
      _ ≤ ‖C.α (Int.fract u + v) - C.α (Int.fract u)‖ := hm_le

/- ## Section 3: Exact symplectic tubular coordinates `ψ` and `Ψ` -/

private def tubeH (u q : ℝ) : ℝ :=
  (2 * q / C.L) / (1 + Real.sqrt (1 - 2 * C.κ u * q / C.L))

private def tubePsi (u q : ℝ) : ℂ :=
  C.α u + Complex.I * ((C.tubeH u q : ℝ) : ℂ) * C.T u

private def tubeMap (u p x y : ℝ) : ℂ × ℂ :=
  (C.tubePsi u (p + (1 / 2) * C.κ u * C.L * (x ^ 2 + y ^ 2)),
    C.T u * ((x : ℂ) + Complex.I * (y : ℂ)))

private lemma tubeH_identity {u q : ℝ} (hq : 0 ≤ 1 - 2 * C.κ u * q / C.L) :
    C.L * (C.tubeH u q - (1 / 2) * C.κ u * (C.tubeH u q) ^ 2) = q := by
  set s := Real.sqrt (1 - 2 * C.κ u * q / C.L)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 + s ≠ 0 := by linarith
  have hsq : s ^ 2 = 1 - 2 * C.κ u * q / C.L := Real.sq_sqrt hq
  have hkq : 2 * C.κ u * q / C.L = 1 - s ^ 2 := by linarith
  have hH : C.tubeH u q = (2 * q / C.L) / (1 + s) := rfl
  rw [hH]
  have hL : C.L ≠ 0 := C.hL.ne'
  have hfac : C.κ u * ((2 * q / C.L) / (1 + s)) = (1 - s) := by
    have : C.κ u * (2 * q / C.L) = 1 - s ^ 2 := by
      rw [show C.κ u * (2 * q / C.L) = 2 * C.κ u * q / C.L by ring, hkq]
    calc C.κ u * ((2 * q / C.L) / (1 + s))
        = (C.κ u * (2 * q / C.L)) / (1 + s) := by ring
      _ = (1 - s ^ 2) / (1 + s) := by rw [this]
      _ = (1 - s) * (1 + s) / (1 + s) := by ring
      _ = 1 - s := mul_div_cancel_right₀ _ hs1
  calc C.L * ((2 * q / C.L) / (1 + s) - (1 / 2) * C.κ u * ((2 * q / C.L) / (1 + s)) ^ 2)
      = C.L * (((2 * q / C.L) / (1 + s)) * (1 - (1 / 2) * (C.κ u * ((2 * q / C.L) / (1 + s))))) := by ring
    _ = C.L * (((2 * q / C.L) / (1 + s)) * (1 - (1 / 2) * (1 - s))) := by rw [hfac]
    _ = C.L * ((2 * q / C.L) / (1 + s) * ((1 + s) / 2)) := by ring
    _ = C.L * (q / C.L) := by field_simp [hs1, hL]
    _ = q := mul_div_cancel₀ q hL

private lemma tubeH_zero (u : ℝ) : C.tubeH u 0 = 0 := by
  simp [tubeH]

private lemma tubeH_per (u q : ℝ) : C.tubeH (u + 1) q = C.tubeH u q := by
  simp [tubeH, C.κ_per]

private lemma tubePsi_zero (u : ℝ) : C.tubePsi u 0 = C.α u := by
  simp [tubePsi, C.tubeH_zero]

private lemma tubePsi_per (u q : ℝ) : C.tubePsi (u + 1) q = C.tubePsi u q := by
  simp [tubePsi, C.hα_per, C.tubeH_per, C.T_per]

private lemma tubeMap_per (u p x y : ℝ) : C.tubeMap (u + 1) p x y = C.tubeMap u p x y := by
  simp [tubeMap, C.tubePsi_per, C.κ_per, C.T_per]

private lemma tubeMap_rot {ζ : ℂ} (hζ : ‖ζ‖ = 1) (u p x y : ℝ) :
    C.tubeMap u p (ζ * ((x : ℂ) + Complex.I * (y : ℂ))).re
      (ζ * ((x : ℂ) + Complex.I * (y : ℂ))).im =
      ((C.tubeMap u p x y).1, ζ * (C.tubeMap u p x y).2) := by
  set w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  have hre_im : ((ζ * w).re : ℂ) + Complex.I * ((ζ * w).im : ℂ) = ζ * w := by
    rw [mul_comm Complex.I]; exact Complex.re_add_im (ζ * w)
  have hsq : (ζ * w).re ^ 2 + (ζ * w).im ^ 2 = x ^ 2 + y ^ 2 := by
    have h1 : Complex.normSq (ζ * w) = Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, hζ, one_mul]
    simpa [w, Complex.normSq_apply, sq] using h1
  simp only [tubeMap, hsq, hre_im]
  exact Prod.ext rfl (by ring)

private lemma tubeMap_neg (u p x y : ℝ) :
    C.tubeMap u p (-x) (-y) = ((C.tubeMap u p x y).1, -(C.tubeMap u p x y).2) := by
  simp only [tubeMap, neg_sq]
  exact Prod.ext rfl (by push_cast; ring)

private lemma tubeH_contDiffAt {u q : ℝ} (hq : 0 < 1 - 2 * C.κ u * q / C.L) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) := by
  have hnum : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 2 * p.2 / C.L) (u, q) :=
    ((contDiffAt_const.mul contDiffAt_snd).div_const C.L)
  have hrad : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 - 2 * C.κ p.1 * p.2 / C.L) (u, q) :=
    contDiffAt_const.sub
      (((contDiffAt_const.mul (C.κ_smooth.contDiffAt.comp (u, q) contDiffAt_fst)).mul
        contDiffAt_snd).div_const C.L)
  have hden : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 + Real.sqrt (1 - 2 * C.κ p.1 * p.2 / C.L)) (u, q) :=
    contDiffAt_const.add (hrad.sqrt hq.ne')
  have hden_ne : 1 + Real.sqrt (1 - 2 * C.κ u * q / C.L) ≠ 0 := by
    linarith [Real.sqrt_nonneg (1 - 2 * C.κ u * q / C.L)]
  exact hnum.div hden hden_ne

private lemma tubePsi_contDiffAt {u q : ℝ} (hq : 0 < 1 - 2 * C.κ u * q / C.L) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => C.α p.1) (u, q) :=
    C.hα_smooth.contDiffAt.comp (u, q) contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((C.tubeH p.1 p.2 : ℝ) : ℂ)) (u, q) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (u, q) (C.tubeH_contDiffAt hq)
  have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => C.T p.1) (u, q) :=
    C.T_smooth.contDiffAt.comp (u, q) contDiffAt_fst
  exact h1.add ((contDiffAt_const.mul h2).mul h3)

private lemma tubePsi_area_form {u q : ℝ} (hq : 0 < 1 - 2 * C.κ u * q / C.L) :
    let du := fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (1, 0)
    let dq := fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (0, 1)
    (starRingEnd ℂ du * dq).im = 1 := by
  have hH_cd := C.tubeH_contDiffAt hq
  have hH_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) :=
    hH_cd.differentiableAt (by simp)
  have hHu : HasDerivAt (fun s => C.tubeH s q) (fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (1, 0)) u := by
    have hline : HasDerivAt (fun s : ℝ => (s, q)) (1, 0) u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u q)
    exact hH_diff.hasFDerivAt.comp_hasDerivAt u hline
  have hHq : HasDerivAt (fun s => C.tubeH u s) (fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1)) q := by
    have hline : HasDerivAt (fun s : ℝ => (u, s)) (0, 1) q :=
      (hasDerivAt_const q u).prodMk (hasDerivAt_id' q)
    exact hH_diff.hasFDerivAt.comp_hasDerivAt q hline
  -- Differentiate L * (H(u, s) - (1/2) * κ u * H(u, s)^2) = s at s = q!
  have hHq_rel : C.L * (1 - C.κ u * C.tubeH u q) *
      fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1) = 1 := by
    have hev : (fun s => C.L * (C.tubeH u s - (1 / 2) * C.κ u * (C.tubeH u s) ^ 2)) =ᶠ[𝓝 q] id := by
      have hcont : ContinuousAt (fun s => 1 - 2 * C.κ u * s / C.L) q := by fun_prop
      filter_upwards [hcont.preimage_mem_nhds (Ioi_mem_nhds hq)] with s hs
      exact C.tubeH_identity hs.le
    have hd1 : HasDerivAt (fun s => C.L * (C.tubeH u s - (1 / 2) * C.κ u * (C.tubeH u s) ^ 2))
        (C.L * (1 - C.κ u * C.tubeH u q) *
          fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1)) q := by
      have hsq : HasDerivAt (fun s => (C.tubeH u s) ^ 2)
          (2 * C.tubeH u q * fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1)) q := by
        have h := (hasDerivAt_pow 2 (C.tubeH u q)).comp q hHq
        rwa [show ((2 : ℕ) : ℝ) * (C.tubeH u q) ^ (2 - 1) *
          fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1) =
          2 * C.tubeH u q * fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1) by norm_num] at h
      have hsub := (hHq.sub (hsq.const_mul ((1 / 2) * C.κ u))).const_mul C.L
      rwa [show C.L * (fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1) -
          (1 / 2) * C.κ u * (2 * C.tubeH u q * fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1))) =
          C.L * (1 - C.κ u * C.tubeH u q) *
            fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1) by ring] at hsub
    exact hd1.unique ((hasDerivAt_id q).congr_of_eventuallyEq hev)
  have hPsi_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) :=
    (C.tubePsi_contDiffAt hq).differentiableAt (by simp)
  set hu := fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (1, 0)
  set hq' := fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, q) (0, 1)
  have hdu : fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (1, 0) =
      (((C.L * (1 - C.κ u * C.tubeH u q) : ℝ) : ℂ) + Complex.I * (hu : ℂ)) * C.T u := by
    have hline : HasDerivAt (fun s => C.tubePsi s q)
        (fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (1, 0)) u :=
      hasDerivAt_fst_line hPsi_diff
    have hdirect : HasDerivAt (fun s => C.tubePsi s q)
        (deriv C.α u + ((Complex.I * (hu : ℂ)) * C.T u +
          (Complex.I * (C.tubeH u q : ℂ)) * deriv C.T u)) u := by
      have hαd := (C.hα_smooth.differentiable (by simp) u).hasDerivAt
      have hTd := (C.T_smooth.differentiable (by simp) u).hasDerivAt
      exact hαd.add ((hHu.ofReal_comp.const_mul Complex.I).mul hTd)
    rw [hline.unique hdirect, C.deriv_α_eq, C.deriv_T_eq]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination (C.tubeH u q : ℂ) * (C.κ u : ℂ) * (C.L : ℂ) * C.T u * hI2
  have hdq : fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (0, 1) =
      (Complex.I * (hq' : ℂ)) * C.T u := by
    have hline : HasDerivAt (fun s => C.tubePsi u s)
        (fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (0, 1)) q :=
      hasDerivAt_snd_line hPsi_diff
    have hdirect : HasDerivAt (fun s => C.tubePsi u s) ((Complex.I * (hq' : ℂ)) * C.T u) q := by
      have h := (hasDerivAt_const q (C.α u)).add
        ((hHq.ofReal_comp.const_mul Complex.I).mul_const (C.T u))
      rwa [zero_add] at h
    exact hline.unique hdirect
  dsimp only
  rw [hdu, hdq]
  have hmul : starRingEnd ℂ ((((C.L * (1 - C.κ u * C.tubeH u q) : ℝ) : ℂ) +
      Complex.I * (hu : ℂ)) * C.T u) * ((Complex.I * (hq' : ℂ)) * C.T u) =
      (((C.L * (1 - C.κ u * C.tubeH u q) : ℝ) : ℂ) - Complex.I * (hu : ℂ)) *
        (Complex.I * (hq' : ℂ)) := by
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    calc ((((C.L * (1 - C.κ u * C.tubeH u q) : ℝ) : ℂ) + -Complex.I * (hu : ℂ)) *
          starRingEnd ℂ (C.T u)) * ((Complex.I * (hq' : ℂ)) * C.T u)
        = ((((C.L * (1 - C.κ u * C.tubeH u q) : ℝ) : ℂ) - Complex.I * (hu : ℂ)) *
          (Complex.I * (hq' : ℂ))) * (starRingEnd ℂ (C.T u) * C.T u) := by ring
      _ = _ := by rw [C.conj_T_mul_T, mul_one]
  rw [hmul]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, zero_add,
    add_zero, mul_zero]
  linarith

private lemma tubeMap_symp_pullback
    {u p x y : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u a) (hp : DifferentiableAt ℝ p a)
    (hx : DifferentiableAt ℝ x a) (hy : DifferentiableAt ℝ y a)
    (hq : 0 < 1 - 2 * C.κ (u a) * (p a + (1 / 2) * C.κ (u a) * C.L * (x a ^ 2 + y a ^ 2)) / C.L) :
    let F : ℝ × ℝ → ℂ × ℂ := fun z => C.tubeMap (u z) (p z) (x z) (y z)
    let da := fderiv ℝ F a (1, 0)
    let db := fderiv ℝ F a (0, 1)
    let ua := fderiv ℝ u a (1, 0); let ub := fderiv ℝ u a (0, 1)
    let pa := fderiv ℝ p a (1, 0); let pb := fderiv ℝ p a (0, 1)
    let xa := fderiv ℝ x a (1, 0); let xb := fderiv ℝ x a (0, 1)
    let ya := fderiv ℝ y a (1, 0); let yb := fderiv ℝ y a (0, 1)
    (starRingEnd ℂ da.1 * db.1 + starRingEnd ℂ da.2 * db.2).im =
      (ua * pb - pa * ub) + (xa * yb - ya * xb) := by
  let Q : ℝ × ℝ → ℝ := fun z => p z + (1 / 2) * C.κ (u z) * C.L * (x z ^ 2 + y z ^ 2)
  have hκu : DifferentiableAt ℝ (fun z => C.κ (u z)) a :=
    (C.κ_smooth.differentiable (by simp) (u a)).comp a hu
  have hQ_diff : DifferentiableAt ℝ Q a :=
    hp.add (((hκu.const_mul (1 / 2)).mul_const C.L).mul ((hx.pow 2).add (hy.pow 2)))
  have hPsi_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => C.tubePsi q.1 q.2) (u a, Q a) :=
    (C.tubePsi_contDiffAt hq).differentiableAt (by simp)
  have hF1_diff : DifferentiableAt ℝ (fun z => C.tubePsi (u z) (Q z)) a :=
    DifferentiableAt.comp (g := fun q : ℝ × ℝ => C.tubePsi q.1 q.2) (f := fun z => (u z, Q z)) a
      hPsi_diff (hu.prodMk hQ_diff)
  have hTu_diff : DifferentiableAt ℝ (fun z => C.T (u z)) a :=
    (C.T_smooth.differentiable (by simp) (u a)).comp a hu
  let W : ℝ × ℝ → ℂ := fun z => (x z : ℂ) + Complex.I * (y z : ℂ)
  have hW_diff : DifferentiableAt ℝ W a :=
    (Complex.ofRealCLM.differentiableAt.comp a hx).add
      ((Complex.ofRealCLM.differentiableAt.comp a hy).const_mul Complex.I)
  have hF2_diff : DifferentiableAt ℝ (fun z => C.T (u z) * W z) a := hTu_diff.mul hW_diff
  have hF_fderiv : ∀ v : ℝ × ℝ,
      fderiv ℝ (fun z => C.tubeMap (u z) (p z) (x z) (y z)) a v =
        (fderiv ℝ (fun z => C.tubePsi (u z) (Q z)) a v,
          fderiv ℝ (fun z => C.T (u z) * W z) a v) := fun v => by
    have h := (hF1_diff.hasFDerivAt.prodMk hF2_diff.hasFDerivAt).fderiv
    change (fderiv ℝ (fun z => (C.tubePsi (u z) (Q z), C.T (u z) * W z)) a) v = _
    rw [h]; rfl
  -- First factor: use tubePsi_area_form
  set Ψu := fderiv ℝ (fun q : ℝ × ℝ => C.tubePsi q.1 q.2) (u a, Q a) (1, 0)
  set Ψq := fderiv ℝ (fun q : ℝ × ℝ => C.tubePsi q.1 q.2) (u a, Q a) (0, 1)
  have hF1_v : ∀ v : ℝ × ℝ, fderiv ℝ (fun z => C.tubePsi (u z) (Q z)) a v =
      (fderiv ℝ u a v) • Ψu + (fderiv ℝ Q a v) • Ψq := fun v => by
    have hcomp := (hasFDerivAt_congr_fun
      (hPsi_diff.hasFDerivAt.comp a (hu.hasFDerivAt.prodMk hQ_diff.hasFDerivAt))
      (g := fun z => C.tubePsi (u z) (Q z)) fun _ => rfl).fderiv
    rw [hcomp]
    change fderiv ℝ (fun q : ℝ × ℝ => C.tubePsi q.1 q.2) (u a, Q a)
      (fderiv ℝ u a v, fderiv ℝ Q a v) = _
    have hsplit : (fderiv ℝ u a v, fderiv ℝ Q a v) =
        (fderiv ℝ u a v) • ((1, 0) : ℝ × ℝ) + (fderiv ℝ Q a v) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul]
  have hterm1 :
      (starRingEnd ℂ (fderiv ℝ (fun z => C.tubePsi (u z) (Q z)) a (1, 0)) *
        fderiv ℝ (fun z => C.tubePsi (u z) (Q z)) a (0, 1)).im =
      fderiv ℝ u a (1, 0) * fderiv ℝ Q a (0, 1) - fderiv ℝ Q a (1, 0) * fderiv ℝ u a (0, 1) := by
    rw [hF1_v (1, 0), hF1_v (0, 1)]
    set u1 := fderiv ℝ u a (1, 0); set u2 := fderiv ℝ u a (0, 1)
    set q1 := fderiv ℝ Q a (1, 0); set q2 := fderiv ℝ Q a (0, 1)
    have harea : (starRingEnd ℂ Ψu * Ψq).im = 1 := C.tubePsi_area_form hq
    have harea' : (starRingEnd ℂ Ψq * Ψu).im = -1 := by
      have : starRingEnd ℂ Ψq * Ψu = starRingEnd ℂ (starRingEnd ℂ Ψu * Ψq) := by
        simp only [map_mul, starRingEnd_self_apply]; ring
      rw [this, Complex.conj_im, harea]
    have hdiag1 : (starRingEnd ℂ Ψu * Ψu).im = 0 := by
      rw [mul_comm, Complex.mul_conj]; simp
    have hdiag2 : (starRingEnd ℂ Ψq * Ψq).im = 0 := by
      rw [mul_comm, Complex.mul_conj]; simp
    simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]
    have hexp : ((u1 : ℂ) * starRingEnd ℂ Ψu + (q1 : ℂ) * starRingEnd ℂ Ψq) *
        ((u2 : ℂ) * Ψu + (q2 : ℂ) * Ψq) =
        ((u1 * u2 : ℝ) : ℂ) * (starRingEnd ℂ Ψu * Ψu) +
        ((u1 * q2 : ℝ) : ℂ) * (starRingEnd ℂ Ψu * Ψq) +
        ((q1 * u2 : ℝ) : ℂ) * (starRingEnd ℂ Ψq * Ψu) +
        ((q1 * q2 : ℝ) : ℂ) * (starRingEnd ℂ Ψq * Ψq) := by push_cast; ring
    rw [hexp]
    simp only [Complex.add_im, Complex.im_ofReal_mul, hdiag1, hdiag2, harea, harea']
    ring
  -- Derivative of Q
  have hQ_v : ∀ v : ℝ × ℝ, fderiv ℝ Q a v =
      fderiv ℝ p a v + (1 / 2) * deriv C.κ (u a) * (fderiv ℝ u a v) * C.L * (x a ^ 2 + y a ^ 2) +
        C.κ (u a) * C.L * (x a * fderiv ℝ x a v + y a * fderiv ℝ y a v) := fun v => by
    have hdκ : HasFDerivAt (fun z => C.κ (u z))
        ((deriv C.κ (u a)) • fderiv ℝ u a) a :=
      hasFDerivAt_congr_clm
        (((C.κ_smooth.differentiable (by simp) (u a)).hasDerivAt.hasFDerivAt).comp a hu.hasFDerivAt)
        fun w => by simp [smul_eq_mul]; ring
    have hdxy : HasFDerivAt (fun z => x z ^ 2 + y z ^ 2)
        ((2 * x a) • fderiv ℝ x a + (2 * y a) • fderiv ℝ y a) a := by
      have hx2 : HasFDerivAt (fun z => x z ^ 2) ((2 * x a) • fderiv ℝ x a) a :=
        hasFDerivAt_congr_clm
          (((hasDerivAt_pow 2 (x a)).hasFDerivAt).comp a hx.hasFDerivAt)
          fun w => by simp [smul_eq_mul]; ring
      have hy2 : HasFDerivAt (fun z => y z ^ 2) ((2 * y a) • fderiv ℝ y a) a :=
        hasFDerivAt_congr_clm
          (((hasDerivAt_pow 2 (y a)).hasFDerivAt).comp a hy.hasFDerivAt)
          fun w => by simp [smul_eq_mul]; ring
      exact hx2.add hy2
    have hmul := ((hdκ.const_mul (1 / 2)).mul_const C.L).mul hdxy
    have htot := hasFDerivAt_congr_fun (hp.hasFDerivAt.add hmul) (g := Q) fun _ => rfl
    rw [htot.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- Second factor: T(u z) * W z
  have hF2_v : ∀ v : ℝ × ℝ, fderiv ℝ (fun z => C.T (u z) * W z) a v =
      C.T (u a) * (((fderiv ℝ x a v : ℝ) : ℂ) + Complex.I * ((fderiv ℝ y a v : ℝ) : ℂ) +
        Complex.I * ((C.κ (u a) * C.L * fderiv ℝ u a v : ℝ) : ℂ) * W a) := fun v => by
    have hdT : HasFDerivAt (fun z => C.T (u z))
        ((fderiv ℝ u a).smulRight (deriv C.T (u a))) a :=
      hasFDerivAt_congr_clm
        (((C.T_smooth.differentiable (by simp) (u a)).hasDerivAt.hasFDerivAt).comp a hu.hasFDerivAt)
        fun w => by simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    have hdW : HasFDerivAt W
        (Complex.ofRealCLM.comp (fderiv ℝ x a) +
          Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ y a))) a :=
      hasFDerivAt_congr_fun
        ((Complex.ofRealCLM.hasFDerivAt.comp a hx.hasFDerivAt).add
          ((Complex.ofRealCLM.hasFDerivAt.comp a hy.hasFDerivAt).const_mul Complex.I))
        (g := W) fun _ => rfl
    have hmul := hasFDerivAt_congr_fun (hdT.mul hdW) (g := fun z => C.T (u z) * W z) fun _ => rfl
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul]
    rw [C.deriv_T_eq (u a)]
    push_cast; ring
  have hterm2 :
      (starRingEnd ℂ (fderiv ℝ (fun z => C.T (u z) * W z) a (1, 0)) *
        fderiv ℝ (fun z => C.T (u z) * W z) a (0, 1)).im =
      (fderiv ℝ x a (1, 0) * fderiv ℝ y a (0, 1) - fderiv ℝ y a (1, 0) * fderiv ℝ x a (0, 1)) +
      C.κ (u a) * C.L *
        (fderiv ℝ u a (0, 1) * (x a * fderiv ℝ x a (1, 0) + y a * fderiv ℝ y a (1, 0)) -
         fderiv ℝ u a (1, 0) * (x a * fderiv ℝ x a (0, 1) + y a * fderiv ℝ y a (0, 1))) := by
    rw [hF2_v (1, 0), hF2_v (0, 1)]
    set c := C.κ (u a) * C.L
    set u1 := fderiv ℝ u a (1, 0); set u2 := fderiv ℝ u a (0, 1)
    set x1 := fderiv ℝ x a (1, 0); set x2 := fderiv ℝ x a (0, 1)
    set y1 := fderiv ℝ y a (1, 0); set y2 := fderiv ℝ y a (0, 1)
    set z1 : ℂ := (x1 : ℂ) + Complex.I * (y1 : ℂ) + Complex.I * ((c * u1 : ℝ) : ℂ) * W a
    set z2 : ℂ := (x2 : ℂ) + Complex.I * (y2 : ℂ) + Complex.I * ((c * u2 : ℝ) : ℂ) * W a
    have hTcancel : starRingEnd ℂ (C.T (u a) * z1) * (C.T (u a) * z2) = starRingEnd ℂ z1 * z2 := by
      rw [map_mul]
      calc starRingEnd ℂ (C.T (u a)) * starRingEnd ℂ z1 * (C.T (u a) * z2)
          = (starRingEnd ℂ (C.T (u a)) * C.T (u a)) * (starRingEnd ℂ z1 * z2) := by ring
        _ = starRingEnd ℂ z1 * z2 := by rw [C.conj_T_mul_T, one_mul]
    rw [hTcancel]
    simp only [z1, z2, W, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  dsimp only
  rw [hF_fderiv (1, 0), hF_fderiv (0, 1), Complex.add_im, hterm1, hterm2, hQ_v (1, 0), hQ_v (0, 1)]
  ring

/- ## Section 4: Tubular injectivity, pullback `(U, P, X, Y)`, and generating function `S` -/

private def cleOfTwoByTwo {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let det := a * d - b * c
  { toFun := fun p => (a * p.1 + b * p.2, c * p.1 + d * p.2)
    invFun := fun q => ((d * q.1 - b * q.2) / det, (-c * q.1 + a * q.2) / det)
    map_add' := fun p q => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    map_smul' := fun r p => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
    left_inv := fun ⟨x, y⟩ => Prod.ext
      (by dsimp only [det]; rw [div_eq_iff hdet]; ring)
      (by dsimp only [det]; rw [div_eq_iff hdet]; ring)
    right_inv := fun ⟨x, y⟩ => Prod.ext
      (by dsimp only [det]; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring)
      (by dsimp only [det]; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private def cleProdToComplex {v w : ℂ} (hdet : (starRingEnd ℂ v * w).im ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] ℂ :=
  let M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    cleOfTwoByTwo (a := v.re) (b := w.re) (c := v.im) (d := w.im) (by
      have : (starRingEnd ℂ v * w).im = v.re * w.im - w.re * v.im := by
        simp [Complex.mul_im]; ring
      rwa [← this])
  M.trans Complex.equivRealProdCLM.symm

private lemma cleProdToComplex_apply {v w : ℂ} (hdet : (starRingEnd ℂ v * w).im ≠ 0) (p : ℝ × ℝ) :
    cleProdToComplex hdet p = (p.1 : ℂ) * v + (p.2 : ℂ) * w := by
  apply Complex.ext <;> simp [cleProdToComplex, cleOfTwoByTwo, Complex.equivRealProdCLM_symm_apply] <;> ring

private lemma tubePsi_fderiv_equiv {u q : ℝ} (hq : 0 < 1 - 2 * C.κ u * q / C.L) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (e : (ℝ × ℝ) →L[ℝ] ℂ) (u, q) := by
  have hdiff := (C.tubePsi_contDiffAt hq).differentiableAt (by simp)
  set du := fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (1, 0)
  set dq := fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (0, 1)
  have hdet : (starRingEnd ℂ du * dq).im ≠ 0 := by
    rw [C.tubePsi_area_form hq]; norm_num
  refine ⟨cleProdToComplex hdet, hasFDerivAt_congr_clm hdiff.hasFDerivAt ?_⟩
  rintro ⟨a, b⟩
  change fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, q) (a, b) = cleProdToComplex hdet (a, b)
  rw [cleProdToComplex_apply]
  have hsp : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  conv_lhs => rw [hsp]
  rw [map_add, map_smul, map_smul]
  simp [du, dq, Complex.real_smul]

private lemma exists_periodic_strip_bound {f : ℝ × ℝ → ℝ} {R : ℝ} (_hR : 0 < R)
    (hcont : ContinuousOn f (Set.univ ×ˢ Set.Icc (-R) R))
    (hper : ∀ u q, |q| ≤ R → f (u + 1, q) = f (u, q)) :
    ∃ M : ℝ, 0 < M ∧ ∀ u q, |q| ≤ R → |f (u, q)| ≤ M := by
  let K : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ Set.univ ×ˢ Set.Icc (-R) R := Set.prod_mono (Set.subset_univ _) Subset.rfl
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hcont.mono hsub)
  have hshift : ∀ (k : ℤ) (u q : ℝ), |q| ≤ R → f (u + k, q) = f (u, q) :=
    fun k u q hq => periodic_int_shift (f := fun s => f (s, q)) (fun s => hper s q hq) k u
  refine ⟨max M₀ 1, by positivity, fun u q hq => ?_⟩
  have hmem : (Int.fract u, q) ∈ K := ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, abs_le.mp hq⟩
  have heq : f (u, q) = f (Int.fract u, q) := by
    have : u = Int.fract u + (⌊u⌋ : ℤ) := by unfold Int.fract; ring
    conv_lhs => rw [this]
    exact hshift ⌊u⌋ (Int.fract u) q hq
  rw [heq]
  exact (hM₀ _ hmem).trans (le_max_left _ _)

private lemma tubePsi_fderiv_at_zero (u : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => C.tubePsi p.1 p.2)
      (cleProdToComplex (v := (C.L : ℂ) * C.T u) (w := Complex.I * ((1 / C.L : ℝ) : ℂ) * C.T u) (by
        have hmul : starRingEnd ℂ ((C.L : ℂ) * C.T u) * (Complex.I * ((1 / C.L : ℝ) : ℂ) * C.T u) =
            Complex.I := by
          simp only [map_mul, Complex.conj_ofReal]
          have hL : (C.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr C.hL.ne'
          calc (C.L : ℂ) * starRingEnd ℂ (C.T u) * (Complex.I * ((1 / C.L : ℝ) : ℂ) * C.T u)
              = Complex.I * ((C.L : ℂ) * ((1 / C.L : ℝ) : ℂ)) * (starRingEnd ℂ (C.T u) * C.T u) := by ring
            _ = Complex.I := by rw [C.conj_T_mul_T, mul_one]; push_cast; field_simp [hL]
        rw [hmul]; simp) : (ℝ × ℝ) →L[ℝ] ℂ) (u, 0) := by
  have hq0 : 0 < 1 - 2 * C.κ u * 0 / C.L := by norm_num
  have hdiff := (C.tubePsi_contDiffAt hq0).differentiableAt (by simp)
  have hdu : fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, 0) (1, 0) = (C.L : ℂ) * C.T u := by
    have h1 : HasDerivAt (fun s => C.tubePsi s 0)
        (fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, 0) (1, 0)) u :=
      hasDerivAt_fst_line hdiff
    have h2 : HasDerivAt (fun s => C.tubePsi s 0) (deriv C.α u) u := by
      have heq : (fun s => C.tubePsi s 0) = C.α := funext C.tubePsi_zero
      rw [heq]
      exact (C.hα_smooth.differentiable (by simp) u).hasDerivAt
    rw [h1.unique h2, C.deriv_α_eq]
  have hdq : fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, 0) (0, 1) =
      Complex.I * ((1 / C.L : ℝ) : ℂ) * C.T u := by
    have hH_diff := (C.tubeH_contDiffAt hq0).differentiableAt (by simp)
    have hHq : HasDerivAt (fun s => C.tubeH u s)
        (fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, 0) (0, 1)) 0 :=
      hasDerivAt_snd_line hH_diff
    have hval : fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, 0) (0, 1) = 1 / C.L := by
      have hev : (fun s => C.L * (C.tubeH u s - (1 / 2) * C.κ u * (C.tubeH u s) ^ 2)) =ᶠ[𝓝 0] id := by
        have hcont : ContinuousAt (fun s => 1 - 2 * C.κ u * s / C.L) 0 := by fun_prop
        filter_upwards [hcont.preimage_mem_nhds (Ioi_mem_nhds hq0)] with s hs
        exact C.tubeH_identity hs.le
      have hd1 : HasDerivAt (fun s => C.L * (C.tubeH u s - (1 / 2) * C.κ u * (C.tubeH u s) ^ 2))
          (C.L * fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, 0) (0, 1)) 0 := by
        have hsq : HasDerivAt (fun s => (C.tubeH u s) ^ 2) 0 0 := by
          have h := (hasDerivAt_pow 2 (C.tubeH u 0)).comp 0 hHq
          rwa [C.tubeH_zero, show ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) *
            fderiv ℝ (fun p : ℝ × ℝ => C.tubeH p.1 p.2) (u, 0) (0, 1) = 0 by norm_num] at h
        have hsub := (hHq.sub (hsq.const_mul ((1 / 2) * C.κ u))).const_mul C.L
        rwa [mul_zero, sub_zero] at hsub
      have h1 := hd1.unique ((hasDerivAt_id 0).congr_of_eventuallyEq hev)
      field_simp [C.hL.ne'] at h1 ⊢; linarith
    have h1 : HasDerivAt (fun s => C.tubePsi u s)
        (fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u, 0) (0, 1)) 0 :=
      hasDerivAt_snd_line hdiff
    have h2 : HasDerivAt (fun s => C.tubePsi u s) (Complex.I * ((1 / C.L : ℝ) : ℂ) * C.T u) 0 := by
      rw [hval] at hHq
      have h := (hasDerivAt_const (0 : ℝ) (C.α u)).add
        ((hHq.ofReal_comp.const_mul Complex.I).mul_const (C.T u))
      rwa [zero_add] at h
    exact h1.unique h2
  refine hasFDerivAt_congr_clm hdiff.hasFDerivAt ?_
  rintro ⟨a, b⟩
  dsimp only [ContinuousLinearEquiv.coe_coe]
  rw [cleProdToComplex_apply, ← hdu, ← hdq]
  have hsp : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  conv_lhs => rw [hsp]
  rw [map_add, map_smul, map_smul]
  simp [Complex.real_smul]

private lemma exists_tubePsi_injective_and_surj :
    ∃ Q₀ r_tub : ℝ, 0 < Q₀ ∧ 0 < r_tub ∧
      (∀ u q, |q| ≤ Q₀ → 1 / 2 ≤ 1 - 2 * C.κ u * q / C.L) ∧
      (∀ u₁ q₁ u₂ q₂, |q₁| ≤ Q₀ → |q₂| ≤ Q₀ → C.tubePsi u₁ q₁ = C.tubePsi u₂ q₂ →
        (∃ k : ℤ, u₁ = u₂ + k) ∧ q₁ = q₂) ∧
      (∀ u₀ : ℝ, ∀ z : ℂ, ‖z - C.α u₀‖ < r_tub →
        ∃ u' q' : ℝ, |u' - u₀| < 1 / 4 ∧ |q'| < Q₀ / 2 ∧ C.tubePsi u' q' = z) := by
  obtain ⟨M_κ, hM_κ, hκ_le⟩ := exists_periodic_bound C.κ_smooth.continuous C.κ_per
  set P₀ := C.L / (4 * M_κ)
  have hP₀ : 0 < P₀ := div_pos C.hL (by positivity)
  have hrad_ge : ∀ u q, |q| ≤ P₀ → 1 / 2 ≤ 1 - 2 * C.κ u * q / C.L := fun u q hq => by
    have h1 : |2 * C.κ u * q / C.L| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos C.hL]
      have h2 : 2 * |C.κ u| * |q| ≤ 2 * M_κ * P₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hκ_le u) (by norm_num)) hq (abs_nonneg _) (by positivity)
      have h3 : 2 * M_κ * P₀ / C.L = 1 / 2 := by simp only [P₀]; field_simp [hM_κ.ne', C.hL.ne']; ring
      exact (div_le_div_of_nonneg_right h2 C.hL.le).trans h3.le
    linarith [(abs_le.mp h1).2]
  have hrad_pos : ∀ p : ℝ × ℝ, |p.2| ≤ P₀ → 0 < 1 - 2 * C.κ p.1 * p.2 / C.L := fun p hp =>
    lt_of_lt_of_le (by norm_num) (hrad_ge p.1 p.2 hp)
  -- Uniform C^2 bound on tubePsi on ℝ × [-P₀/2, P₀/2]
  set P₁ := P₀ / 2
  have hP₁ : 0 < P₁ := by positivity
  have hP₁_lt : P₁ < P₀ := half_lt_self hP₀
  let S_open : Set (ℝ × ℝ) := {p | |p.2| < P₀}
  have hS_open : IsOpen S_open := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hPsi_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) S_open := fun p hp =>
    (C.tubePsi_contDiffAt (hrad_pos p hp.le)).contDiffWithinAt
  have hDF_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2)) S_open :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hS_open).mp hPsi_cd).2
  have hD2_cont : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ (fun x : ℝ × ℝ => C.tubePsi x.1 x.2)) p‖)
      (Set.univ ×ˢ Set.Icc (-P₁) P₁) := by
    have hsub : Set.univ ×ˢ Set.Icc (-P₁) P₁ ⊆ S_open := fun p hp => by
      have : |p.2| ≤ P₁ := abs_le.mpr hp.2
      change |p.2| < P₀; linarith
    exact (((contDiffOn_infty_iff_fderiv_of_isOpen hS_open).mp hDF_cd).2.continuousOn.mono hsub).norm
  have hD2_per : ∀ u q, |q| ≤ P₁ →
      ‖fderiv ℝ (fderiv ℝ (fun x : ℝ × ℝ => C.tubePsi x.1 x.2)) (u + 1, q)‖ =
      ‖fderiv ℝ (fderiv ℝ (fun x : ℝ × ℝ => C.tubePsi x.1 x.2)) (u, q)‖ := fun u q hq => by
    have hshift : (fun p : ℝ × ℝ => C.tubePsi (p + (1, 0)).1 (p + (1, 0)).2) = fun p => C.tubePsi p.1 p.2 :=
      funext fun p => by simpa [Prod.add_def] using C.tubePsi_per p.1 p.2
    have hDF_per : ∀ x : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (x + (1, 0)) =
        fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) x := fun x => by
      have hc := fderiv_comp_add_right (𝕜 := ℝ) (f := fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (1, 0) (x := x)
      rw [hshift] at hc
      exact hc.symm
    have hDF_shift : (fun x : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (x + (1, 0))) =
        fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) := funext hDF_per
    have hc2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2)) (1, 0) (x := (u, q))
    rw [hDF_shift] at hc2
    simpa [Prod.add_def] using congrArg norm hc2.symm
  obtain ⟨M₂, hM₂, hM₂_le⟩ := exists_periodic_strip_bound hP₁ hD2_cont hD2_per
  obtain ⟨c_ch, hc_ch, hch⟩ := C.exists_chord_arc_bound
  set c_lin := min C.L (1 / C.L)
  have hc_lin : 0 < c_lin := lt_min C.hL (div_pos one_pos C.hL)
  set K_u := 4 / (C.L * c_ch)
  have hKu : 0 < K_u := div_pos (by norm_num) (mul_pos C.hL hc_ch)
  set Q₀ := min (P₁ / 2) (min (C.L * c_ch / 16) (c_lin / (8 * M₂ * (K_u + 1))))
  have hQ₀ : 0 < Q₀ := lt_min (by positivity) (lt_min (by have := C.hL; positivity) (by positivity))
  have hQ₀_le_P₁ : Q₀ ≤ P₁ := (min_le_left _ _).trans (by linarith)
  have hQ₀_le_P₀ : Q₀ ≤ P₀ := hQ₀_le_P₁.trans hP₁_lt.le
  have hinj : ∀ u₁ q₁ u₂ q₂, |q₁| ≤ Q₀ → |q₂| ≤ Q₀ → C.tubePsi u₁ q₁ = C.tubePsi u₂ q₂ →
      (∃ k : ℤ, u₁ = u₂ + k) ∧ q₁ = q₂ := by
    intro u₁ q₁ u₂ q₂ hq₁ hq₂ heq
    have hH_le : ∀ u q, |q| ≤ Q₀ → |C.tubeH u q| ≤ (2 / C.L) * |q| := fun u q hq => by
      unfold tubeH
      have hs0 : 0 ≤ Real.sqrt (1 - 2 * C.κ u * q / C.L) := Real.sqrt_nonneg _
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + Real.sqrt _)]
      have h1 : |2 * q / C.L| = (2 / C.L) * |q| := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos C.hL]; ring
      rw [h1]
      exact div_le_self (by have := C.hL; positivity) (by linarith)
    have hα_dist : ‖C.α u₁ - C.α u₂‖ ≤ (4 / C.L) * Q₀ := by
      have hdiff : C.α u₁ - C.α u₂ =
          Complex.I * ((C.tubeH u₂ q₂ : ℝ) : ℂ) * C.T u₂ -
          Complex.I * ((C.tubeH u₁ q₁ : ℝ) : ℂ) * C.T u₁ := by
        unfold tubePsi at heq
        linear_combination heq
      rw [hdiff]
      calc ‖Complex.I * ((C.tubeH u₂ q₂ : ℝ) : ℂ) * C.T u₂ -
              Complex.I * ((C.tubeH u₁ q₁ : ℝ) : ℂ) * C.T u₁‖
          ≤ ‖Complex.I * ((C.tubeH u₂ q₂ : ℝ) : ℂ) * C.T u₂‖ +
            ‖Complex.I * ((C.tubeH u₁ q₁ : ℝ) : ℂ) * C.T u₁‖ := norm_sub_le _ _
        _ = |C.tubeH u₂ q₂| + |C.tubeH u₁ q₁| := by
            simp [C.norm_T]
        _ ≤ (2 / C.L) * |q₂| + (2 / C.L) * |q₁| := add_le_add (hH_le u₂ q₂ hq₂) (hH_le u₁ q₁ hq₁)
        _ ≤ (2 / C.L) * Q₀ + (2 / C.L) * Q₀ := by
            have := C.hL; gcongr
        _ = (4 / C.L) * Q₀ := by ring
    set k : ℤ := round (u₁ - u₂)
    set u₂' : ℝ := u₂ + (k : ℝ)
    have hdu_half : |u₁ - u₂'| ≤ 1 / 2 := by
      have := abs_sub_round (u₁ - u₂)
      simpa [k, u₂', sub_add_eq_sub_sub] using this
    have hshift_psi : ∀ (m : ℤ) (u q : ℝ), C.tubePsi (u + m) q = C.tubePsi u q :=
      fun m u q => periodic_int_shift (f := fun s => C.tubePsi s q) (fun s => C.tubePsi_per s q) m u
    have hα_u2' : C.α u₂' = C.α u₂ := by
      have := hshift_psi k u₂ 0
      simpa [C.tubePsi_zero, u₂'] using this
    have hdu_le : |u₁ - u₂'| ≤ K_u * Q₀ := by
      have h1 := hch u₂' (u₁ - u₂') hdu_half
      rw [add_sub_cancel, hα_u2'] at h1
      have h2 : c_ch * |u₁ - u₂'| ≤ (4 / C.L) * Q₀ := h1.trans hα_dist
      rw [show K_u * Q₀ = ((4 / C.L) * Q₀) / c_ch by simp only [K_u]; ring]
      exact (le_div_iff₀ hc_ch).mpr (by linarith)
    have heq' : C.tubePsi u₁ q₁ = C.tubePsi u₂' q₂ := heq.trans (hshift_psi k u₂ q₂).symm
    -- Compare with linear map L0 = D(tubePsi)(u₁, 0)
    let L0 : (ℝ × ℝ) →L[ℝ] ℂ := fderiv ℝ (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) (u₁, 0)
    let g : ℝ × ℝ → ℂ := fun p => C.tubePsi p.1 p.2 - L0 p
    let B : Set (ℝ × ℝ) := Set.Icc (u₁ - K_u * Q₀) (u₁ + K_u * Q₀) ×ˢ Set.Icc (-Q₀) Q₀
    have hB_conv : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
    have hp1_B : (u₁, q₁) ∈ B := ⟨⟨by linarith [mul_pos hKu hQ₀], by linarith [mul_pos hKu hQ₀]⟩, abs_le.mp hq₁⟩
    have hp2_B : (u₂', q₂) ∈ B := ⟨by
      have := abs_le.mp hdu_le
      constructor <;> linarith, abs_le.mp hq₂⟩
    have hg_diff : ∀ p ∈ B, DifferentiableAt ℝ g p := fun p hp => by
      have hqp : |p.2| ≤ P₀ := (abs_le.mpr hp.2).trans hQ₀_le_P₀
      exact ((C.tubePsi_contDiffAt (hrad_pos p hqp)).differentiableAt (by simp)).sub L0.differentiableAt
    have hg_bound : ∀ p ∈ B, ‖fderiv ℝ g p‖ ≤ c_lin / 2 := fun p hp => by
      have hqp : |p.2| ≤ P₁ := (abs_le.mpr hp.2).trans hQ₀_le_P₁
      have hfg : fderiv ℝ g p = fderiv ℝ (fun x : ℝ × ℝ => C.tubePsi x.1 x.2) p - L0 := by
        have h1 := hasFDerivAt_congr_fun
          (((C.tubePsi_contDiffAt (hrad_pos p (hqp.trans hP₁_lt.le))).differentiableAt
            (by simp)).hasFDerivAt.sub L0.hasFDerivAt) (g := g) fun _ => rfl
        exact h1.fderiv
      rw [hfg]
      -- MVT for fderiv tubePsi between (u₁, 0) and p inside ℝ × [-P₁, P₁]
      have hseg : Convex ℝ ((Set.univ : Set ℝ) ×ˢ Set.Icc (-P₁) P₁) := convex_univ.prod (convex_Icc _ _)
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fderiv ℝ (fun x : ℝ × ℝ => C.tubePsi x.1 x.2))
        (s := Set.univ ×ˢ Set.Icc (-P₁) P₁) (C := M₂)
        (x := (u₁, (0 : ℝ))) (y := p)
        (fun x hx => (hDF_cd.differentiableOn (by simp)).differentiableAt
          (hS_open.mem_nhds (show |x.2| < P₀ by have := abs_le.mpr hx.2; linarith)))
        (fun x hx => (le_abs_self _).trans (hM₂_le x.1 x.2 (abs_le.mpr hx.2)))
        hseg ⟨trivial, by linarith, by linarith⟩ ⟨trivial, abs_le.mp hqp⟩
      have hdist : ‖p - (u₁, (0 : ℝ))‖ ≤ (K_u + 1) * Q₀ := by
        rw [Prod.norm_def]
        have h1 : |p.1 - u₁| ≤ K_u * Q₀ := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        have h2 : |p.2 - 0| ≤ Q₀ := by simpa using abs_le.mpr hp.2
        exact max_le (h1.trans (by nlinarith [hQ₀])) (h2.trans (by nlinarith [hKu, hQ₀]))
      have hQ_small : Q₀ ≤ c_lin / (8 * M₂ * (K_u + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hprod : M₂ * ((K_u + 1) * Q₀) ≤ c_lin / 8 := by
        have h1 : M₂ * (K_u + 1) * Q₀ ≤ M₂ * (K_u + 1) * (c_lin / (8 * M₂ * (K_u + 1))) :=
          mul_le_mul_of_nonneg_left hQ_small (by positivity)
        have h2 : M₂ * (K_u + 1) * (c_lin / (8 * M₂ * (K_u + 1))) = c_lin / 8 := by
          field_simp [hM₂.ne', (show K_u + 1 ≠ 0 by positivity)]
        linarith
      calc ‖fderiv ℝ (fun x : ℝ × ℝ => C.tubePsi x.1 x.2) p - L0‖
          ≤ M₂ * ‖p - (u₁, (0 : ℝ))‖ := hmv
        _ ≤ M₂ * ((K_u + 1) * Q₀) := mul_le_mul_of_nonneg_left hdist hM₂.le
        _ ≤ c_lin / 8 := hprod
        _ ≤ c_lin / 2 := by linarith
    have hmv_g := hB_conv.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound hp2_B hp1_B
    have hg_diff_eq : g (u₁, q₁) - g (u₂', q₂) = -L0 ((u₁, q₁) - (u₂', q₂)) := by
      simp only [g, heq', map_sub]; ring
    rw [hg_diff_eq, norm_neg] at hmv_g
    -- Lower bound on ‖L0 (Δu, Δq)‖ ≥ c_lin * ‖(Δu, Δq)‖
    have hL0_lb : c_lin * ‖(u₁, q₁) - (u₂', q₂)‖ ≤ ‖L0 ((u₁, q₁) - (u₂', q₂))‖ := by
      have hL0_eq := (C.tubePsi_fderiv_at_zero u₁).fderiv
      set du := u₁ - u₂'; set dq := q₁ - q₂
      have hval : L0 ((u₁, q₁) - (u₂', q₂)) =
          (((C.L * du : ℝ) : ℂ) + Complex.I * ((dq / C.L : ℝ) : ℂ)) * C.T u₁ := by
        change L0 (du, dq) = _
        dsimp only [L0]; rw [hL0_eq, ContinuousLinearEquiv.coe_coe, cleProdToComplex_apply]; push_cast; ring
      rw [hval, norm_mul, C.norm_T, mul_one]
      have hsq : ‖((C.L * du : ℝ) : ℂ) + Complex.I * ((dq / C.L : ℝ) : ℂ)‖ ^ 2 =
          (C.L * du) ^ 2 + (dq / C.L) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hmax : (c_lin * max |du| |dq|) ^ 2 ≤ (C.L * du) ^ 2 + (dq / C.L) ^ 2 := by
        rcases le_total |du| |dq| with hle | hle
        · rw [max_eq_right hle]
          have h1 : c_lin ≤ 1 / C.L := min_le_right _ _
          have h2 : c_lin * |dq| ≤ |dq| / C.L := by
            have := mul_le_mul_of_nonneg_right h1 (abs_nonneg dq); rwa [one_div_mul_eq_div] at this
          have h3 : (c_lin * |dq|) ^ 2 ≤ (dq / C.L) ^ 2 := by
            have : (|dq| / C.L) ^ 2 = (dq / C.L) ^ 2 := by rw [div_pow, div_pow, sq_abs]
            rw [← this]; nlinarith [mul_nonneg hc_lin.le (abs_nonneg dq)]
          linarith [sq_nonneg (C.L * du)]
        · rw [max_eq_left hle]
          have h1 : c_lin ≤ C.L := min_le_left _ _
          have h2 : c_lin * |du| ≤ C.L * |du| := mul_le_mul_of_nonneg_right h1 (abs_nonneg du)
          have h3 : (c_lin * |du|) ^ 2 ≤ (C.L * du) ^ 2 := by
            have : (C.L * |du|) ^ 2 = (C.L * du) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
            rw [← this]; nlinarith [mul_nonneg hc_lin.le (abs_nonneg du)]
          linarith [sq_nonneg (dq / C.L)]
      have hnorm_eq : ‖(u₁, q₁) - (u₂', q₂)‖ = max |du| |dq| := by
        rw [Prod.norm_def]; rfl
      rw [hnorm_eq]
      nlinarith [norm_nonneg (((C.L * du : ℝ) : ℂ) + Complex.I * ((dq / C.L : ℝ) : ℂ)),
        mul_nonneg hc_lin.le (le_max_of_le_left (c := |dq|) (abs_nonneg du))]
    have hzero : ‖(u₁, q₁) - (u₂', q₂)‖ = 0 := by
      have : c_lin * ‖(u₁, q₁) - (u₂', q₂)‖ ≤ (c_lin / 2) * ‖(u₁, q₁) - (u₂', q₂)‖ :=
        hL0_lb.trans hmv_g
      nlinarith [norm_nonneg ((u₁, q₁) - (u₂', q₂))]
    have hpeq : (u₁, q₁) = (u₂', q₂) := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    exact ⟨⟨k, (Prod.mk.inj hpeq).1⟩, (Prod.mk.inj hpeq).2⟩
  -- Surjectivity on a uniform neighborhood of α via compactness of [0, 1]
  have hloc : ∀ u₀ : ℝ, ∃ δ > 0, ∃ r > 0, δ < 1 / 8 ∧
      (∀ u, |u - u₀| < δ → ‖C.α u - C.α u₀‖ < r) ∧
      (∀ z : ℂ, ‖z - C.α u₀‖ < 2 * r →
        ∃ u' q' : ℝ, |u' - u₀| < 1 / 8 ∧ |q'| < Q₀ / 2 ∧ C.tubePsi u' q' = z) := by
    intro u₀
    have hq0 : 0 < 1 - 2 * C.κ u₀ * 0 / C.L := by norm_num
    obtain ⟨e, he⟩ := C.tubePsi_fderiv_equiv hq0
    have hcd := C.tubePsi_contDiffAt hq0
    let ph := hcd.toOpenPartialHomeomorph (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) he (by simp)
    have hmem_src : (u₀, 0) ∈ ph.source := hcd.mem_toOpenPartialHomeomorph_source he (by simp)
    have hmem_tgt : C.α u₀ ∈ ph.target := by
      simpa [ph, C.tubePsi_zero] using hcd.image_mem_toOpenPartialHomeomorph_target he (by simp)
    have hcont_symm : ContinuousAt ph.symm (C.α u₀) := ph.continuousAt_symm hmem_tgt
    have hsymm_val : ph.symm (C.α u₀) = (u₀, 0) := by
      have := ph.left_inv hmem_src
      simpa [ph, C.tubePsi_zero] using this
    let U_small : Set (ℝ × ℝ) := {p | |p.1 - u₀| < 1 / 8 ∧ |p.2| < Q₀ / 2}
    have hU_open : IsOpen U_small :=
      (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hU_mem : (u₀, 0) ∈ U_small := ⟨by norm_num, by simp; positivity⟩
    have hpre : ph.target ∩ ph.symm ⁻¹' U_small ∈ 𝓝 (C.α u₀) :=
      Filter.inter_mem (ph.open_target.mem_nhds hmem_tgt)
        (hcont_symm.preimage_mem_nhds (by rw [hsymm_val]; exact hU_open.mem_nhds hU_mem))
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hpre
    set r := ρ / 2
    have hr : 0 < r := by positivity
    obtain ⟨δ₀, hδ₀, hα_cont⟩ := Metric.continuousAt_iff.mp C.hα_smooth.continuous.continuousAt r hr
    refine ⟨min δ₀ (1 / 16), lt_min hδ₀ (by norm_num), r, hr,
      (min_le_right _ _).trans_lt (by norm_num), ?_, ?_⟩
    · intro u hu
      rw [← dist_eq_norm]
      exact hα_cont (by simpa [Real.dist_eq] using lt_of_lt_of_le hu (min_le_left _ _))
    · intro z hz
      have h2r : 2 * r = ρ := by simp only [r]; ring
      have hz_ball : z ∈ Metric.ball (C.α u₀) ρ := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hz_mem := hball hz_ball
      refine ⟨(ph.symm z).1, (ph.symm z).2, hz_mem.2.1, hz_mem.2.2, ?_⟩
      exact ph.right_inv hz_mem.1
  choose δ_fn hδ_pos r_fn hr_pos hδ_lt hα_ball hsurj using hloc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ u₀ ∈ Set.Icc (0 : ℝ) 1, Metric.ball u₀ (δ_fn u₀) :=
    fun u hu => Set.mem_biUnion hu (Metric.mem_ball_self (hδ_pos u))
  obtain ⟨t_cov, _, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun u₀ _ => Metric.isOpen_ball) hcov
  let F_cov : Finset ℝ := ht_fin.toFinset
  have hF_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ u₀ ∈ F_cov, Metric.ball u₀ (δ_fn u₀) := fun u hu => by
    obtain ⟨u_i, hu_i, hball⟩ := Set.mem_iUnion₂.mp (ht_cov hu)
    exact Set.mem_iUnion₂.mpr ⟨u_i, ht_fin.mem_toFinset.mpr hu_i, hball⟩
  have hF_ne : F_cov.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have := hF_cov h0
    simp [hemp] at this
  let r_tub := F_cov.inf' hF_ne r_fn
  have hr_tub : 0 < r_tub := (Finset.lt_inf'_iff hF_ne).mpr fun u₀ _ => hr_pos u₀
  refine ⟨Q₀, r_tub, hQ₀, hr_tub, fun u q hq => hrad_ge u q (hq.trans hQ₀_le_P₀), hinj, ?_⟩
  intro u₀ z hz
  set uf := Int.fract u₀
  have huf_mem : uf ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u₀, (Int.fract_lt_one u₀).le⟩
  obtain ⟨u_i, hu_iF, hu_ball⟩ := Set.mem_iUnion₂.mp (hF_cov huf_mem)
  have hdu_i : |uf - u_i| < δ_fn u_i := by simpa [Real.dist_eq] using hu_ball
  have hα_shift : C.α u₀ = C.α uf := by
    have h1 := (C.hα_inj u₀ uf).mpr ⟨⌊u₀⌋, by unfold uf Int.fract; ring⟩
    exact h1
  have hz_i : ‖z - C.α u_i‖ < 2 * r_fn u_i := by
    have h1 : ‖z - C.α u_i‖ ≤ ‖z - C.α uf‖ + ‖C.α uf - C.α u_i‖ :=
      norm_sub_le_norm_sub_add_norm_sub z (C.α uf) (C.α u_i)
    have h1' : ‖z - C.α uf‖ = ‖z - C.α u₀‖ := by rw [hα_shift]
    have h2 : ‖C.α uf - C.α u_i‖ < r_fn u_i := hα_ball u_i uf hdu_i
    have h3 : r_tub ≤ r_fn u_i := Finset.inf'_le r_fn hu_iF
    linarith
  obtain ⟨u', q', hu'lt, hq'lt, hpsi⟩ := hsurj u_i z hz_i
  have hshift_psi : ∀ (m : ℤ) (u q : ℝ), C.tubePsi (u + m) q = C.tubePsi u q :=
    fun m u q => periodic_int_shift (f := fun s => C.tubePsi s q) (fun s => C.tubePsi_per s q) m u
  refine ⟨u' + (⌊u₀⌋ : ℝ), q', ?_, hq'lt, ?_⟩
  · have hsub : (u' + (⌊u₀⌋ : ℝ)) - u₀ = (u' - u_i) - (uf - u_i) := by unfold uf Int.fract; ring
    rw [hsub]
    have h1 : |(u' - u_i) - (uf - u_i)| ≤ |u' - u_i| + |uf - u_i| := abs_sub _ _
    have h2 := hδ_lt u_i
    linarith
  · rw [hshift_psi ⌊u₀⌋ u' q', hpsi]

/- ### Section 4A: Pullback `(U, P, X, Y)` of the chord map `Φ₁(u + v, u - v)` -/

private lemma chord_map_lagrangian (u v : ℝ) :
    let F : ℝ × ℝ → ℂ × ℂ := fun p =>
      ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2, (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2)
    let du := fderiv ℝ F (u, v) (1, 0)
    let dv := fderiv ℝ F (u, v) (0, 1)
    (starRingEnd ℂ du.1 * dv.1 + starRingEnd ℂ du.2 * dv.2).im = 0 := by
  let s : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  let t : ℝ × ℝ → ℝ := fun p => p.1 - p.2
  have hs : HasFDerivAt (fun p : ℝ × ℝ => C.α (p.1 + p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (u + v))) (u, v) :=
    hasFDerivAt_congr_clm
      (((C.hα_smooth.differentiable (by simp) (u + v)).hasDerivAt.hasFDerivAt).comp (u, v)
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
      fun ⟨a, b⟩ => by simp [Complex.real_smul]; ring
  have ht : HasFDerivAt (fun p : ℝ × ℝ => C.α (p.1 - p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (u - v))) (u, v) :=
    hasFDerivAt_congr_clm
      (((C.hα_smooth.differentiable (by simp) (u - v)).hasDerivAt.hasFDerivAt).comp (u, v)
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
      fun ⟨a, b⟩ => by simp [Complex.real_smul]; ring
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (C.α (p.1 + p.2) + C.α (p.1 - p.2)) / (2 : ℂ))
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (u + v)) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (u - v)))) (u, v) :=
    hasFDerivAt_congr_fun ((hs.add ht).const_smul (1 / 2 : ℝ)) fun p => by
      simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul]; push_cast; ring
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / (2 : ℂ))
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (u + v)) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (u - v)))) (u, v) :=
    hasFDerivAt_congr_fun ((hs.sub ht).const_smul (1 / 2 : ℝ)) fun p => by
      simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul]; push_cast; ring
  have hF := (hasFDerivAt_congr_fun (h1.prodMk h2)
    (g := fun p : ℝ × ℝ => ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2, (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2))
    fun _ => rfl).fderiv
  dsimp only
  set a := deriv C.α (u + v)
  set b := deriv C.α (u - v)
  have hdu1 : (fderiv ℝ (fun p : ℝ × ℝ =>
      ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2, (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2))
      (u, v) (1, 0)).1 = (a + b) / 2 := by
    rw [hF]; simp [a, b, Complex.real_smul]; ring
  have hdu2 : (fderiv ℝ (fun p : ℝ × ℝ =>
      ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2, (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2))
      (u, v) (1, 0)).2 = (a - b) / 2 := by
    rw [hF]; simp [a, b, Complex.real_smul]; ring
  have hdv1 : (fderiv ℝ (fun p : ℝ × ℝ =>
      ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2, (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2))
      (u, v) (0, 1)).1 = (a - b) / 2 := by
    rw [hF]; simp [a, b, Complex.real_smul]; ring
  have hdv2 : (fderiv ℝ (fun p : ℝ × ℝ =>
      ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2, (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2))
      (u, v) (0, 1)).2 = (a + b) / 2 := by
    rw [hF]; simp [a, b, Complex.real_smul]; ring
  rw [hdu1, hdu2, hdv1, hdv2]
  have hconj : starRingEnd ℂ ((a - b) / 2) * ((a + b) / 2) =
      starRingEnd ℂ (starRingEnd ℂ ((a + b) / 2) * ((a - b) / 2)) := by
    simp only [map_mul, starRingEnd_self_apply]; ring
  rw [hconj, Complex.add_im, Complex.conj_im]; ring

private structure PullbackData {γ : Circle → ℝ²} (C : CurveData γ) where
  Q₀ : ℝ
  hQ₀ : 0 < Q₀
  hrad_ge : ∀ u q, |q| ≤ Q₀ → 1 / 2 ≤ 1 - 2 * C.κ u * q / C.L
  hPsi_inj : ∀ u₁ q₁ u₂ q₂, |q₁| ≤ Q₀ → |q₂| ≤ Q₀ → C.tubePsi u₁ q₁ = C.tubePsi u₂ q₂ →
    (∃ k : ℤ, u₁ = u₂ + k) ∧ q₁ = q₂
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  hδ₀_lt : δ₀ < 1 / 8
  U : ℝ → ℝ → ℝ
  Q : ℝ → ℝ → ℝ
  P : ℝ → ℝ → ℝ
  X : ℝ → ℝ → ℝ
  Y : ℝ → ℝ → ℝ
  hU_near : ∀ u v, |v| < δ₀ → |U u v - u| < 1 / 4
  hQ_lt : ∀ u v, |v| < δ₀ → |Q u v| < Q₀ / 2
  hQ_eq : ∀ u v, P u v + (1 / 2) * C.κ (U u v) * C.L * (X u v ^ 2 + Y u v ^ 2) = Q u v
  hPsi_eq : ∀ u v, |v| < δ₀ → C.tubePsi (U u v) (Q u v) = (C.α (u + v) + C.α (u - v)) / 2
  hMap_eq : ∀ u v, |v| < δ₀ →
    C.tubeMap (U u v) (P u v) (X u v) (Y u v) =
      ((C.α (u + v) + C.α (u - v)) / 2, (C.α (u + v) - C.α (u - v)) / 2)
  hU_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2) (u, v)
  hQ_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Q p.1 p.2) (u, v)
  hP_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2) (u, v)
  hX_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => X p.1 p.2) (u, v)
  hY_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Y p.1 p.2) (u, v)
  hper : ∀ u v, |v| < δ₀ →
    U (u + 1) v = U u v + 1 ∧ Q (u + 1) v = Q u v ∧ P (u + 1) v = P u v ∧
    X (u + 1) v = X u v ∧ Y (u + 1) v = Y u v
  hsym : ∀ u v, |v| < δ₀ →
    U u (-v) = U u v ∧ Q u (-v) = Q u v ∧ P u (-v) = P u v ∧
    X u (-v) = -X u v ∧ Y u (-v) = -Y u v
  hzero : ∀ u, U u 0 = u ∧ Q u 0 = 0 ∧ P u 0 = 0 ∧ X u 0 = 0 ∧ Y u 0 = 0
  hUX_fderiv0 : ∀ u,
    HasFDerivAt (fun p : ℝ × ℝ => (U p.1 p.2, X p.1 p.2))
      (cleOfTwoByTwo (a := 1) (b := 0) (c := 0) (d := C.L) (by linarith [C.hL]) :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u, 0)
  hY_fderiv0 : ∀ u, HasFDerivAt (fun p : ℝ × ℝ => Y p.1 p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (u, 0)

private lemma exists_pullbackData : Nonempty (PullbackData C) := by
  obtain ⟨Q₀, r_tub, hQ₀, hr_tub, hrad_ge, hPsi_inj, hPsi_surj⟩ :=
    C.exists_tubePsi_injective_and_surj
  set δ₀ := min (1 / 16 : ℝ) (r_tub / (2 * C.L))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (div_pos hr_tub (by have := C.hL; positivity))
  have hδ₀_lt : δ₀ < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hmid_close : ∀ u v, |v| < δ₀ → ‖(C.α (u + v) + C.α (u - v)) / 2 - C.α u‖ < r_tub := by
    intro u v hv
    have hlip : ∀ s t : ℝ, ‖C.α s - C.α t‖ ≤ C.L * |s - t| := fun s t => by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ => C.hα_smooth.differentiable (by simp) x)
        (fun x _ => (C.hα_speed x).le) convex_univ (mem_univ t) (mem_univ s)
      simpa [Real.norm_eq_abs] using hmv
    have h1 : (C.α (u + v) + C.α (u - v)) / 2 - C.α u =
        ((C.α (u + v) - C.α u) + (C.α (u - v) - C.α u)) / 2 := by ring
    rw [h1, norm_div, Complex.norm_ofNat]
    have h2 : ‖(C.α (u + v) - C.α u) + (C.α (u - v) - C.α u)‖ ≤
        ‖C.α (u + v) - C.α u‖ + ‖C.α (u - v) - C.α u‖ := norm_add_le _ _
    have h3 : ‖C.α (u + v) - C.α u‖ ≤ C.L * |v| := by simpa using hlip (u + v) u
    have h4 : ‖C.α (u - v) - C.α u‖ ≤ C.L * |v| := by simpa [abs_neg] using hlip (u - v) u
    have h5 : C.L * |v| < r_tub / 2 := by
      have hv' : |v| < r_tub / (2 * C.L) := lt_of_lt_of_le hv (min_le_right _ _)
      have hmul : C.L * |v| < C.L * (r_tub / (2 * C.L)) := mul_lt_mul_of_pos_left hv' C.hL
      have hcancel : C.L * (r_tub / (2 * C.L)) = r_tub / 2 := by field_simp [C.hL.ne']
      linarith
    linarith
  have hex : ∀ p : ℝ × ℝ, |p.2| < δ₀ → ∃ uq : ℝ × ℝ,
      |uq.1 - p.1| < 1 / 4 ∧ |uq.2| < Q₀ / 2 ∧
        C.tubePsi uq.1 uq.2 = (C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2 := by
    intro p hv
    obtain ⟨u', q', hu', hq', heq⟩ := hPsi_surj p.1 _ (hmid_close p.1 p.2 hv)
    exact ⟨(u', q'), hu', hq', heq⟩
  let UQ : ℝ × ℝ → ℝ × ℝ := fun p => if hv : |p.2| < δ₀ then Classical.choose (hex p hv) else (0, 0)
  have hUQ : ∀ p : ℝ × ℝ, |p.2| < δ₀ →
      |(UQ p).1 - p.1| < 1 / 4 ∧ |(UQ p).2| < Q₀ / 2 ∧
        C.tubePsi (UQ p).1 (UQ p).2 = (C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2 := fun p hv => by
    simp only [UQ, dif_pos hv]; exact Classical.choose_spec (hex p hv)
  let U : ℝ → ℝ → ℝ := fun u v => (UQ (u, v)).1
  let Q : ℝ → ℝ → ℝ := fun u v => (UQ (u, v)).2
  let W : ℝ → ℝ → ℂ := fun u v => starRingEnd ℂ (C.T (U u v)) * ((C.α (u + v) - C.α (u - v)) / 2)
  let X : ℝ → ℝ → ℝ := fun u v => (W u v).re
  let Y : ℝ → ℝ → ℝ := fun u v => (W u v).im
  let P : ℝ → ℝ → ℝ := fun u v => Q u v - (1 / 2) * C.κ (U u v) * C.L * (X u v ^ 2 + Y u v ^ 2)
  have huniq : ∀ {u v u' q' : ℝ}, |v| < δ₀ → |u' - u| < 1 / 4 → |q'| < Q₀ / 2 →
      C.tubePsi u' q' = (C.α (u + v) + C.α (u - v)) / 2 → u' = U u v ∧ q' = Q u v := by
    intro u v u' q' hv hu' hq' hpsi
    have hsp := hUQ (u, v) hv
    have h1 := hPsi_inj u' q' (U u v) (Q u v) (hq'.le.trans (by linarith))
      (hsp.2.1.le.trans (by linarith)) (hpsi.trans hsp.2.2.symm)
    obtain ⟨⟨k, hk⟩, hqeq⟩ := h1
    have hk0 : k = 0 := by
      have hdiff : |(k : ℝ)| < 1 / 2 := by
        have : (k : ℝ) = (u' - u) - (U u v - u) := by linarith
        rw [this]
        have htri := abs_sub (u' - u) (U u v - u)
        linarith [hsp.1]
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        rw [abs_of_neg (by linarith)] at hdiff; linarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        rw [abs_of_pos (by linarith)] at hdiff; linarith
    rw [hk0] at hk; simp at hk
    exact ⟨hk, hqeq⟩
  have hQ_eq : ∀ u v, P u v + (1 / 2) * C.κ (U u v) * C.L * (X u v ^ 2 + Y u v ^ 2) = Q u v := by
    intro u v; simp [P]
  have hMap_eq : ∀ u v, |v| < δ₀ →
      C.tubeMap (U u v) (P u v) (X u v) (Y u v) =
        ((C.α (u + v) + C.α (u - v)) / 2, (C.α (u + v) - C.α (u - v)) / 2) := by
    intro u v hv
    have hsp := hUQ (u, v) hv
    simp only [tubeMap, hQ_eq]
    refine Prod.ext hsp.2.2 ?_
    have hW : ((X u v : ℂ) + Complex.I * (Y u v : ℂ)) = W u v := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im (W u v)
    rw [hW]
    simp only [W]
    calc C.T (U u v) * (starRingEnd ℂ (C.T (U u v)) * ((C.α (u + v) - C.α (u - v)) / 2))
        = (starRingEnd ℂ (C.T (U u v)) * C.T (U u v)) * ((C.α (u + v) - C.α (u - v)) / 2) := by ring
      _ = (C.α (u + v) - C.α (u - v)) / 2 := by rw [C.conj_T_mul_T, one_mul]
  have hUQ_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ UQ (u, v) := by
    intro u v hv
    have hsp := hUQ (u, v) hv
    have hrad : 0 < 1 - 2 * C.κ (U u v) * (Q u v) / C.L :=
      lt_of_lt_of_le (by norm_num) (hrad_ge _ _ (hsp.2.1.le.trans (by linarith)))
    obtain ⟨e, he⟩ := C.tubePsi_fderiv_equiv hrad
    have hpsi_cd := C.tubePsi_contDiffAt hrad
    let ph := hpsi_cd.toOpenPartialHomeomorph (fun p : ℝ × ℝ => C.tubePsi p.1 p.2) he (by simp)
    let mid : ℝ × ℝ → ℂ := fun p => (C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2
    have hmid_cd : ContDiff ℝ ∞ mid :=
      ((C.hα_smooth.comp (contDiff_fst.add contDiff_snd)).add
        (C.hα_smooth.comp (contDiff_fst.sub contDiff_snd))).div_const 2
    have hmid_eq : mid (u, v) = C.tubePsi (U u v) (Q u v) := hsp.2.2.symm
    have hmem_tgt : mid (u, v) ∈ ph.target := by
      rw [hmid_eq]
      exact hpsi_cd.image_mem_toOpenPartialHomeomorph_target he (by simp)
    have hloc_cd : ContDiffAt ℝ ∞ (ph.symm ∘ mid) (u, v) := by
      have hsymm_cd : ContDiffAt ℝ ∞ ph.symm (mid (u, v)) := by
        rw [hmid_eq]
        exact hpsi_cd.to_localInverse he (by simp)
      exact hsymm_cd.comp (u, v) hmid_cd.contDiffAt
    -- Show UQ agrees with ph.symm ∘ mid near (u, v)!
    have heq_nhds : UQ =ᶠ[𝓝 (u, v)] (ph.symm ∘ mid) := by
      have hcont_symm : ContinuousAt (ph.symm ∘ mid) (u, v) :=
        (ph.continuousAt_symm hmem_tgt).comp hmid_cd.continuous.continuousAt
      have hval0 : (ph.symm ∘ mid) (u, v) = (U u v, Q u v) := by
        simp only [Function.comp_apply, hmid_eq]
        exact ph.left_inv (hpsi_cd.mem_toOpenPartialHomeomorph_source he (by simp))
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, v), |p.2| < δ₀ :=
        (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds hv)
      have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, v), mid p ∈ ph.target :=
        hmid_cd.continuous.continuousAt.preimage_mem_nhds (ph.open_target.mem_nhds hmem_tgt)
      have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, v), |((ph.symm ∘ mid) p).1 - p.1| < 1 / 4 := by
        have hcont_d : ContinuousAt (fun p : ℝ × ℝ => |((ph.symm ∘ mid) p).1 - p.1|) (u, v) :=
          ((continuous_fst.continuousAt.comp hcont_symm).sub continuous_fst.continuousAt).abs
        exact hcont_d.preimage_mem_nhds (Iio_mem_nhds (by rw [hval0]; exact hsp.1))
      have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, v), |((ph.symm ∘ mid) p).2| < Q₀ / 2 := by
        have hcont_q : ContinuousAt (fun p : ℝ × ℝ => |((ph.symm ∘ mid) p).2|) (u, v) :=
          (continuous_snd.continuousAt.comp hcont_symm).abs
        exact hcont_q.preimage_mem_nhds (Iio_mem_nhds (by rw [hval0]; exact hsp.2.1))
      filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
      have hpsi_p : C.tubePsi ((ph.symm ∘ mid) p).1 ((ph.symm ∘ mid) p).2 = mid p :=
        ph.right_inv hp2
      have huq := huniq hp1 hp3 hp4 hpsi_p
      exact Prod.ext huq.1.symm huq.2.symm
    exact hloc_cd.congr_of_eventuallyEq heq_nhds
  have hU_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2) (u, v) :=
    fun u v hv => contDiffAt_fst.comp (u, v) (hUQ_cd u v hv)
  have hQ_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Q p.1 p.2) (u, v) :=
    fun u v hv => contDiffAt_snd.comp (u, v) (hUQ_cd u v hv)
  have hW_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => W p.1 p.2) (u, v) := fun u v hv => by
    have hT := (Complex.conjCLE.contDiff.comp C.T_smooth).contDiffAt.comp (u, v) (hU_cd u v hv)
    have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2) :=
      ((C.hα_smooth.comp (contDiff_fst.add contDiff_snd)).sub
        (C.hα_smooth.comp (contDiff_fst.sub contDiff_snd))).div_const 2
    exact hT.mul hd.contDiffAt
  have hX_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => X p.1 p.2) (u, v) :=
    fun u v hv => Complex.reCLM.contDiff.contDiffAt.comp (u, v) (hW_cd u v hv)
  have hY_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Y p.1 p.2) (u, v) :=
    fun u v hv => Complex.imCLM.contDiff.contDiffAt.comp (u, v) (hW_cd u v hv)
  have hP_cd : ∀ u v, |v| < δ₀ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2) (u, v) := fun u v hv => by
    have hκ := C.κ_smooth.contDiffAt.comp (u, v) (hU_cd u v hv)
    exact (hQ_cd u v hv).sub
      (((contDiffAt_const.mul hκ).mul contDiffAt_const).mul
        (((hX_cd u v hv).pow 2).add ((hY_cd u v hv).pow 2)))
  have hper : ∀ u v, |v| < δ₀ →
      U (u + 1) v = U u v + 1 ∧ Q (u + 1) v = Q u v ∧ P (u + 1) v = P u v ∧
      X (u + 1) v = X u v ∧ Y (u + 1) v = Y u v := by
    intro u v hv
    have hsp := hUQ (u, v) hv
    have huq : U u v + 1 = U (u + 1) v ∧ Q u v = Q (u + 1) v := by
      apply huniq hv
      · simpa using hsp.1
      · exact hsp.2.1
      · rw [C.tubePsi_per, hsp.2.2]
        have h1 : u + 1 + v = (u + v) + 1 := by ring
        have h2 : u + 1 - v = (u - v) + 1 := by ring
        rw [h1, h2, C.hα_per, C.hα_per]
    have hWper : W (u + 1) v = W u v := by
      simp only [W, ← huq.1, C.T_per]
      have h1 : u + 1 + v = (u + v) + 1 := by ring
      have h2 : u + 1 - v = (u - v) + 1 := by ring
      rw [h1, h2, C.hα_per, C.hα_per]
    have hXper : X (u + 1) v = X u v := congrArg Complex.re hWper
    have hYper : Y (u + 1) v = Y u v := congrArg Complex.im hWper
    have hPper : P (u + 1) v = P u v := by
      simp only [P, ← huq.1, ← huq.2, C.κ_per, hXper, hYper]
    exact ⟨huq.1.symm, huq.2.symm, hPper, hXper, hYper⟩
  have hsym : ∀ u v, |v| < δ₀ →
      U u (-v) = U u v ∧ Q u (-v) = Q u v ∧ P u (-v) = P u v ∧
      X u (-v) = -X u v ∧ Y u (-v) = -Y u v := by
    intro u v hv
    have hv' : |-v| < δ₀ := by simpa using hv
    have hsp := hUQ (u, v) hv
    have huq : U u v = U u (-v) ∧ Q u v = Q u (-v) := by
      apply huniq hv' hsp.1 hsp.2.1
      rw [hsp.2.2]; ring_nf
    have hWsym : W u (-v) = -W u v := by
      simp only [W, ← huq.1]
      ring_nf
    have hXsym : X u (-v) = -X u v := by simp [X, hWsym]
    have hYsym : Y u (-v) = -Y u v := by simp [Y, hWsym]
    have hPsym : P u (-v) = P u v := by
      simp only [P, ← huq.1, ← huq.2, hXsym, hYsym, neg_sq]
    exact ⟨huq.1.symm, huq.2.symm, hPsym, hXsym, hYsym⟩
  have hzero : ∀ u, U u 0 = u ∧ Q u 0 = 0 ∧ P u 0 = 0 ∧ X u 0 = 0 ∧ Y u 0 = 0 := by
    intro u
    have h0 : |(0 : ℝ)| < δ₀ := by simpa using hδ₀
    have huq : u = U u 0 ∧ 0 = Q u 0 :=
      huniq h0 (by simp) (by simp; positivity) (by simp [C.tubePsi_zero])
    have hW0 : W u 0 = 0 := by simp [W]
    have hX0 : X u 0 = 0 := by simp [X, hW0]
    have hY0 : Y u 0 = 0 := by simp [Y, hW0]
    have hP0 : P u 0 = 0 := by simp [P, ← huq.2, hX0, hY0]
    exact ⟨huq.1.symm, huq.2.symm, hP0, hX0, hY0⟩
  -- Derivatives at (u, 0):
  have hW_fderiv0 : ∀ u, HasFDerivAt (fun p : ℝ × ℝ => W p.1 p.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (C.L : ℂ)) (u, 0) := by
    intro u
    have h0 : |(0 : ℝ)| < δ₀ := by simpa using hδ₀
    have hWdiff := (hW_cd u 0 h0).differentiableAt (by simp)
    have hWu : fderiv ℝ (fun p : ℝ × ℝ => W p.1 p.2) (u, 0) (1, 0) = 0 := by
      have h1 : HasDerivAt (fun s => W s 0) (fderiv ℝ (fun p : ℝ × ℝ => W p.1 p.2) (u, 0) (1, 0)) u :=
        hasDerivAt_fst_line hWdiff
      have h2 : HasDerivAt (fun s => W s 0) 0 u := by
        have heq : (fun s => W s 0) = fun _ => (0 : ℂ) := funext fun s => by simp [W]
        rw [heq]; exact hasDerivAt_const u (0 : ℂ)
      exact h1.unique h2
    have hWv : fderiv ℝ (fun p : ℝ × ℝ => W p.1 p.2) (u, 0) (0, 1) = (C.L : ℂ) := by
      have h1 : HasDerivAt (fun s => W u s) (fderiv ℝ (fun p : ℝ × ℝ => W p.1 p.2) (u, 0) (0, 1)) 0 :=
        hasDerivAt_snd_line hWdiff
      have hTd : DifferentiableAt ℝ (fun s => starRingEnd ℂ (C.T (U u s))) 0 :=
        ((Complex.conjCLE.contDiff.comp C.T_smooth).contDiffAt.comp (u, 0)
          (hU_cd u 0 h0)).differentiableAt (by simp) |>.comp 0
          ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id' (0 : ℝ))).differentiableAt
      have hdiff_α : HasDerivAt (fun s => (C.α (u + s) - C.α (u - s)) / 2) (deriv C.α u) 0 := by
        have ha1 : HasDerivAt (fun s => C.α (u + s)) (deriv C.α u) 0 := by
          have hlin : HasDerivAt (fun s : ℝ => u + s) 1 (0 : ℝ) := (hasDerivAt_id' (0 : ℝ)).const_add u
          have h := ((C.hα_smooth.differentiable (by simp) (u + 0)).hasDerivAt).scomp (0 : ℝ) hlin
          rwa [add_zero, one_smul] at h
        have ha2 : HasDerivAt (fun s => C.α (u - s)) (-deriv C.α u) 0 := by
          have hsub : HasDerivAt (fun s : ℝ => u - s) (-1 : ℝ) (0 : ℝ) := by
            have h := (hasDerivAt_const (0 : ℝ) u).sub (hasDerivAt_id' (0 : ℝ))
            rwa [zero_sub] at h
          have h := ((C.hα_smooth.differentiable (by simp) (u - 0)).hasDerivAt).scomp (0 : ℝ) hsub
          rwa [sub_zero, neg_one_smul] at h
        have h3 := (ha1.sub ha2).div_const (2 : ℂ)
        rwa [show (deriv C.α u - -deriv C.α u) / (2 : ℂ) = deriv C.α u by ring] at h3
      have h2 : HasDerivAt (fun s => W u s) (starRingEnd ℂ (C.T u) * deriv C.α u) 0 := by
        have hm := hTd.hasDerivAt.mul hdiff_α
        rwa [(hzero u).1, show (C.α (u + 0) - C.α (u - 0)) / 2 = 0 by simp, mul_zero, zero_add] at hm
      rw [h1.unique h2, C.deriv_α_eq]
      calc starRingEnd ℂ (C.T u) * ((C.L : ℂ) * C.T u)
          = (C.L : ℂ) * (starRingEnd ℂ (C.T u) * C.T u) := by ring
        _ = (C.L : ℂ) := by rw [C.conj_T_mul_T, mul_one]
    refine hasFDerivAt_congr_clm hWdiff.hasFDerivAt ?_
    rintro ⟨a, b⟩
    have hsp : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    conv_lhs => rw [hsp]
    rw [map_add, map_smul, map_smul, hWu, hWv]
    simp [Complex.real_smul]
  have hU_fderiv0 : ∀ u, HasFDerivAt (fun p : ℝ × ℝ => U p.1 p.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, 0) := by
    intro u
    have h0 : |(0 : ℝ)| < δ₀ := by simpa using hδ₀
    have hUdiff := (hU_cd u 0 h0).differentiableAt (by simp)
    have hUu : fderiv ℝ (fun p : ℝ × ℝ => U p.1 p.2) (u, 0) (1, 0) = 1 := by
      have h1 : HasDerivAt (fun s => U s 0) (fderiv ℝ (fun p : ℝ × ℝ => U p.1 p.2) (u, 0) (1, 0)) u :=
        hasDerivAt_fst_line hUdiff
      have h2 : HasDerivAt (fun s => U s 0) 1 u := by
        have heq : (fun s => U s 0) = id := funext fun s => (hzero s).1
        rw [heq]; exact hasDerivAt_id u
      exact h1.unique h2
    have hUv : fderiv ℝ (fun p : ℝ × ℝ => U p.1 p.2) (u, 0) (0, 1) = 0 := by
      have h1 : HasDerivAt (fun s => U u s) (fderiv ℝ (fun p : ℝ × ℝ => U p.1 p.2) (u, 0) (0, 1)) 0 :=
        hasDerivAt_snd_line hUdiff
      have h2 : HasDerivAt (fun s => U u (-s))
          (-(fderiv ℝ (fun p : ℝ × ℝ => U p.1 p.2) (u, 0) (0, 1))) 0 := by
        have h1' : HasDerivAt (fun s => U u s) (fderiv ℝ (fun p : ℝ × ℝ => U p.1 p.2) (u, 0) (0, 1)) (-(0 : ℝ)) := by
          rwa [neg_zero]
        have h := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        rwa [mul_neg_one] at h
      have hev : (fun s => U u (-s)) =ᶠ[𝓝 0] (fun s => U u s) := by
        filter_upwards [Metric.ball_mem_nhds 0 hδ₀] with s hs
        exact (hsym u s (by simpa [Real.dist_eq] using hs)).1
      have h3 := (h2.congr_of_eventuallyEq hev.symm).unique h1
      linarith
    refine hasFDerivAt_congr_clm hUdiff.hasFDerivAt ?_
    rintro ⟨a, b⟩
    have hsp : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    conv_lhs => rw [hsp]
    rw [map_add, map_smul, map_smul, hUu, hUv]
    simp
  refine ⟨⟨Q₀, hQ₀, hrad_ge, hPsi_inj, δ₀, hδ₀, hδ₀_lt, U, Q, P, X, Y,
    fun u v hv => (hUQ (u, v) hv).1,
    fun u v hv => (hUQ (u, v) hv).2.1,
    hQ_eq,
    fun u v hv => (hUQ (u, v) hv).2.2,
    hMap_eq, hU_cd, hQ_cd, hP_cd, hX_cd, hY_cd, hper, hsym, hzero, ?_, ?_⟩⟩
  · intro u
    have hX0 : HasFDerivAt (fun p : ℝ × ℝ => X p.1 p.2)
        (C.L • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, 0) :=
      hasFDerivAt_congr_clm (Complex.reCLM.hasFDerivAt.comp (u, 0) (hW_fderiv0 u)) fun ⟨a, b⟩ => by
        simp [Complex.real_smul]; ring
    exact hasFDerivAt_congr_clm ((hU_fderiv0 u).prodMk hX0) fun ⟨a, b⟩ => by simp [cleOfTwoByTwo]
  · intro u
    exact hasFDerivAt_congr_clm (Complex.imCLM.hasFDerivAt.comp (u, 0) (hW_fderiv0 u)) fun ⟨a, b⟩ => by
      simp [Complex.real_smul]

/- ### Section 4B: Strip inversion of `(U, X)` and generating function `S` -/

private structure SmoothTubeData {γ : Circle → ℝ²} (C : CurveData γ) where
  PB : PullbackData C
  δ_F : ℝ
  ε_F : ℝ
  hδ_F : 0 < δ_F
  hδ_F_le : δ_F ≤ PB.δ₀ / 2
  hε_F : 0 < ε_F
  hUX_inj : ∀ u₁ v₁ u₂ v₂, |v₁| ≤ δ_F → |v₂| ≤ δ_F →
    PB.U u₁ v₁ = PB.U u₂ v₂ → PB.X u₁ v₁ = PB.X u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂
  hUX_det_pos : ∀ u v, |v| ≤ δ_F →
    let ux := fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (1, 0)
    let uy := fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (0, 1)
    let xx := fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (1, 0)
    let xy := fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (0, 1)
    C.L / 2 < ux * xy - uy * xx
  hUX_bounds : ∃ K_UX > 0, K_UX * δ_F ≤ min 1 C.L / 4 ∧ ∀ u v, |v| ≤ δ_F →
    |PB.U u v - u| ≤ K_UX * v ^ 2 ∧ |PB.X u v - C.L * v| ≤ K_UX * v ^ 2 ∧
    ‖fderiv ℝ (fun p : ℝ × ℝ => (PB.U p.1 p.2 - p.1, PB.X p.1 p.2 - C.L * p.2)) (u, v)‖ ≤ K_UX * |v|
  hX_bounds : ∀ u v, |v| ≤ δ_F → (C.L / 2) * |v| ≤ |PB.X u v| ∧ |PB.X u v| ≤ (3 * C.L / 2) * |v|
  S : ℝ → ℝ → ℝ
  p₁ : ℝ → ℝ → ℝ
  y₁ : ℝ → ℝ → ℝ
  hS_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => S p.1 p.2) (u', x')
  hp₁_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p₁ p.1 p.2) (u', x')
  hy₁_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => y₁ p.1 p.2) (u', x')
  hS_per : ∀ u' x', |x'| < ε_F →
    S (u' + 1) x' = S u' x' ∧ p₁ (u' + 1) x' = p₁ u' x' ∧ y₁ (u' + 1) x' = y₁ u' x'
  hS_sym : ∀ u' x', |x'| < ε_F →
    S u' (-x') = S u' x' ∧ p₁ u' (-x') = p₁ u' x' ∧ y₁ u' (-x') = -y₁ u' x'
  hS_fderiv : ∀ u' x', |x'| < ε_F →
    HasFDerivAt (fun p : ℝ × ℝ => S p.1 p.2)
      ((p₁ u' x') • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (y₁ u' x') • ContinuousLinearMap.snd ℝ ℝ ℝ) (u', x')
  hS_match : ∀ u v, |v| ≤ δ_F → |PB.X u v| < ε_F →
    p₁ (PB.U u v) (PB.X u v) = PB.P u v ∧ y₁ (PB.U u v) (PB.X u v) = PB.Y u v
  hS_bounds : ∃ C_S > 0, ∀ u' x', |x'| ≤ ε_F / 2 →
    |y₁ u' x'| ≤ C_S * x' ^ 2 ∧ |S u' x'| ≤ C_S * |x'| ^ 3 ∧ |p₁ u' x'| ≤ C_S * |x'|

private structure SmoothTubeInvData {γ : Circle → ℝ²} (C : CurveData γ) where
  PB : PullbackData C
  δ_F : ℝ
  ε_F : ℝ
  hδ_F : 0 < δ_F
  hδ_F_le : δ_F ≤ PB.δ₀ / 2
  hε_F : 0 < ε_F
  hUX_inj : ∀ u₁ v₁ u₂ v₂, |v₁| ≤ δ_F → |v₂| ≤ δ_F →
    PB.U u₁ v₁ = PB.U u₂ v₂ → PB.X u₁ v₁ = PB.X u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂
  hUX_det_pos : ∀ u v, |v| ≤ δ_F →
    C.L / 2 < fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (1, 0) *
        fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (0, 1) -
      fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (0, 1) *
        fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (1, 0)
  hUX_bounds : ∃ K > 0, K * δ_F ≤ min (1 : ℝ) C.L / 4 ∧
    ∀ u v, |v| ≤ δ_F →
      |PB.U u v - u| ≤ K * v ^ 2 ∧ |PB.X u v - C.L * v| ≤ K * v ^ 2 ∧
      ‖fderiv ℝ (fun p : ℝ × ℝ => (PB.U p.1 p.2 - p.1, PB.X p.1 p.2 - C.L * p.2)) (u, v)‖ ≤ K * |v|
  hX_bounds : ∀ u v, |v| ≤ δ_F → (C.L / 2) * |v| ≤ |PB.X u v| ∧ |PB.X u v| ≤ (3 * C.L / 2) * |v|
  Finv : ℝ × ℝ → ℝ × ℝ
  hFinv : ∀ p : ℝ × ℝ, |p.2| < ε_F →
    |(Finv p).2| < δ_F ∧ (PB.U (Finv p).1 (Finv p).2, PB.X (Finv p).1 (Finv p).2) = p
  hFinv_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ Finv (u', x')
  hFinv_zero : ∀ u', Finv (u', 0) = (u', 0)
  p₁ : ℝ → ℝ → ℝ
  y₁ : ℝ → ℝ → ℝ
  hp₁_def : ∀ u' x', p₁ u' x' = PB.P (Finv (u', x')).1 (Finv (u', x')).2
  hy₁_def : ∀ u' x', y₁ u' x' = PB.Y (Finv (u', x')).1 (Finv (u', x')).2
  hp₁_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p₁ p.1 p.2) (u', x')
  hy₁_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => y₁ p.1 p.2) (u', x')
  hp₁_per : ∀ u' x', |x'| < ε_F → p₁ (u' + 1) x' = p₁ u' x'
  hy₁_per : ∀ u' x', |x'| < ε_F → y₁ (u' + 1) x' = y₁ u' x'
  hp₁_sym : ∀ u' x', |x'| < ε_F → p₁ u' (-x') = p₁ u' x'
  hy₁_sym : ∀ u' x', |x'| < ε_F → y₁ u' (-x') = -y₁ u' x'
  hclosed : ∀ u' x', |x'| < ε_F →
    fderiv ℝ (fun p : ℝ × ℝ => p₁ p.1 p.2) (u', x') (0, 1) =
      fderiv ℝ (fun p : ℝ × ℝ => y₁ p.1 p.2) (u', x') (1, 0)

private lemma exists_smoothTubeInvData : Nonempty (SmoothTubeInvData C) := by
  obtain ⟨PB⟩ := C.exists_pullbackData
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (PB.U p.1 p.2, PB.X p.1 p.2)
  let R_map : ℝ × ℝ → ℝ × ℝ := fun p => (PB.U p.1 p.2 - p.1, PB.X p.1 p.2 - C.L * p.2)
  let S_open : Set (ℝ × ℝ) := {p | |p.2| < PB.δ₀}
  have hS_open : IsOpen S_open := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hF_cd : ContDiffOn ℝ ∞ F S_open := fun p hp =>
    ((PB.hU_cd p.1 p.2 hp).prodMk (PB.hX_cd p.1 p.2 hp)).contDiffWithinAt
  have hR_cd : ContDiffOn ℝ ∞ R_map S_open := fun p hp =>
    (((PB.hU_cd p.1 p.2 hp).sub contDiffAt_fst).prodMk
      ((PB.hX_cd p.1 p.2 hp).sub (contDiffAt_const.mul contDiffAt_snd))).contDiffWithinAt
  have hR_per : ∀ u v, |v| < PB.δ₀ → R_map (u + 1, v) = R_map (u, v) := fun u v hv => by
    simp only [R_map, (PB.hper u v hv).1, (PB.hper u v hv).2.2.2.1]; ext <;> ring
  have hR_zero : ∀ u, R_map (u, 0) = 0 := fun u => by
    simp [R_map, (PB.hzero u).1, (PB.hzero u).2.2.2.1]
  have hDR_zero : ∀ u, fderiv ℝ R_map (u, 0) = 0 := fun u => by
    have h1 := hasFDerivAt_congr_fun ((PB.hUX_fderiv0 u).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul C.L))) (g := R_map) fun _ => rfl
    rw [h1.fderiv]
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp [cleOfTwoByTwo]
  -- Uniform C^2 bound on R_map on ℝ × [-PB.δ₀/2, PB.δ₀/2]
  set δ₁ := PB.δ₀ / 2
  have hδ₁ : 0 < δ₁ := by have := PB.hδ₀; positivity
  have hδ₁_lt : δ₁ < PB.δ₀ := half_lt_self PB.hδ₀
  have hDR_cd : ContDiffOn ℝ ∞ (fderiv ℝ R_map) S_open :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hS_open).mp hR_cd).2
  have hD2R_cont : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ R_map) p‖)
      (Set.univ ×ˢ Set.Icc (-δ₁) δ₁) := by
    have hsub : Set.univ ×ˢ Set.Icc (-δ₁) δ₁ ⊆ S_open := fun p hp => by
      change |p.2| < PB.δ₀; have := abs_le.mpr hp.2; linarith
    exact (((contDiffOn_infty_iff_fderiv_of_isOpen hS_open).mp hDR_cd).2.continuousOn.mono hsub).norm
  have hD2R_per : ∀ u v, |v| ≤ δ₁ →
      ‖fderiv ℝ (fderiv ℝ R_map) (u + 1, v)‖ = ‖fderiv ℝ (fderiv ℝ R_map) (u, v)‖ := fun u v hv => by
    have hDR_per : ∀ x : ℝ × ℝ, |x.2| < PB.δ₀ → fderiv ℝ R_map (x + (1, 0)) = fderiv ℝ R_map x := by
      intro x hx
      have hev : (fun p : ℝ × ℝ => R_map (p + (1, 0))) =ᶠ[𝓝 x] R_map := by
        filter_upwards [hS_open.mem_nhds hx] with p hp
        simpa [Prod.add_def] using hR_per p.1 p.2 hp
      have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := R_map) (1, 0) (x := x)
      rw [← h1]
      exact hev.fderiv_eq
    have hev2 : (fun x : ℝ × ℝ => fderiv ℝ R_map (x + (1, 0))) =ᶠ[𝓝 (u, v)] fderiv ℝ R_map := by
      filter_upwards [hS_open.mem_nhds (show |v| < PB.δ₀ by linarith)] with x hx
      exact hDR_per x hx
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ R_map) (1, 0) (x := (u, v))
    have h3 : fderiv ℝ (fderiv ℝ R_map) ((u, v) + (1, 0)) = fderiv ℝ (fderiv ℝ R_map) (u, v) := by
      rw [← h2]; exact hev2.fderiv_eq
    simpa [Prod.add_def] using congrArg norm h3
  obtain ⟨K_UX, hK_UX, hK_le⟩ := exists_periodic_strip_bound hδ₁ hD2R_cont hD2R_per
  have hDR_le : ∀ u v, |v| ≤ δ₁ → ‖fderiv ℝ R_map (u, v)‖ ≤ K_UX * |v| := by
    intro u v hv
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ R_map) (s := Set.univ ×ˢ Set.Icc (-δ₁) δ₁) (C := K_UX)
      (x := (u, (0 : ℝ))) (y := (u, v))
      (fun x hx => (hDR_cd.differentiableOn (by simp)).differentiableAt
        (hS_open.mem_nhds (show |x.2| < PB.δ₀ by have := abs_le.mpr hx.2; linarith)))
      (fun x hx => (le_abs_self _).trans (hK_le x.1 x.2 (abs_le.mpr hx.2)))
      (convex_univ.prod (convex_Icc _ _))
      ⟨trivial, by linarith, by linarith⟩ ⟨trivial, abs_le.mp hv⟩
    rw [hDR_zero u, sub_zero] at hmv
    have hdist : ‖((u, v) : ℝ × ℝ) - (u, 0)‖ = |v| := by
      rw [Prod.norm_def]; simp
    rwa [hdist] at hmv
  have hR_quad : ∀ u v, |v| ≤ δ₁ → ‖R_map (u, v)‖ ≤ K_UX * v ^ 2 := by
    intro u v hv
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := R_map) (s := Set.univ ×ˢ Set.Icc (-|v|) |v|) (C := K_UX * |v|)
      (x := (u, (0 : ℝ))) (y := (u, v))
      (fun x hx => (hR_cd.differentiableOn (by simp)).differentiableAt
        (hS_open.mem_nhds (show |x.2| < PB.δ₀ by have := abs_le.mpr hx.2; linarith)))
      (fun x hx => (hDR_le x.1 x.2 ((abs_le.mpr hx.2).trans hv)).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr hx.2) hK_UX.le))
      (convex_univ.prod (convex_Icc _ _))
      ⟨trivial, by linarith [abs_nonneg v], abs_nonneg v⟩
      ⟨trivial, neg_abs_le v, le_abs_self v⟩
    rw [hR_zero u, sub_zero] at hmv
    have hdist : ‖((u, v) : ℝ × ℝ) - (u, 0)‖ = |v| := by rw [Prod.norm_def]; simp
    rw [hdist] at hmv
    have hsq : |v| * |v| = v ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  set c_lin := min (1 : ℝ) C.L
  have hc_lin : 0 < c_lin := lt_min one_pos C.hL
  set δ_F := min δ₁ (min (c_lin / (4 * K_UX)) (C.L / (8 * K_UX * (1 + C.L))))
  have hδ_F : 0 < δ_F := lt_min hδ₁ (lt_min (by positivity) (by have := C.hL; positivity))
  have hδ_F_le : δ_F ≤ δ₁ := min_le_left _ _
  have hDR_small : ∀ u v, |v| ≤ δ_F → ‖fderiv ℝ R_map (u, v)‖ ≤ c_lin / 4 := by
    intro u v hv
    have h1 := hDR_le u v (hv.trans hδ_F_le)
    have h2 : |v| ≤ c_lin / (4 * K_UX) := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : K_UX * (c_lin / (4 * K_UX)) = c_lin / 4 := by field_simp [hK_UX.ne']
    nlinarith
  have hUX_inj : ∀ u₁ v₁ u₂ v₂, |v₁| ≤ δ_F → |v₂| ≤ δ_F →
      PB.U u₁ v₁ = PB.U u₂ v₂ → PB.X u₁ v₁ = PB.X u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ hv₁ hv₂ hUeq hXeq
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := R_map) (s := Set.univ ×ˢ Set.Icc (-δ_F) δ_F) (C := c_lin / 4)
      (x := (u₂, v₂)) (y := (u₁, v₁))
      (fun x hx => (hR_cd.differentiableOn (by simp)).differentiableAt
        (hS_open.mem_nhds (show |x.2| < PB.δ₀ by have := (abs_le.mpr hx.2).trans hδ_F_le; linarith)))
      (fun x hx => hDR_small x.1 x.2 (abs_le.mpr hx.2))
      (convex_univ.prod (convex_Icc _ _))
      ⟨trivial, abs_le.mp hv₂⟩ ⟨trivial, abs_le.mp hv₁⟩
    have hRdiff : R_map (u₁, v₁) - R_map (u₂, v₂) = (-(u₁ - u₂), -(C.L * (v₁ - v₂))) := by
      exact Prod.ext (by simp [R_map, hUeq]) (by simp [R_map, hXeq]; ring)
    rw [hRdiff] at hmv
    have hlb : c_lin * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ ≤ ‖(-(u₁ - u₂), -(C.L * (v₁ - v₂)))‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos C.hL]
      rw [mul_max_of_nonneg _ _ hc_lin.le]
      exact max_le_max
        (by nlinarith [min_le_left (1 : ℝ) C.L, abs_nonneg (u₁ - u₂)])
        (by nlinarith [min_le_right (1 : ℝ) C.L, abs_nonneg (v₁ - v₂)])
    have h0 : ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ = 0 := by
      have hle : c_lin * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ ≤ (c_lin / 4) * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ :=
        hlb.trans hmv
      have hnn := norm_nonneg (((u₁, v₁) : ℝ × ℝ) - (u₂, v₂))
      by_contra hne
      have hpos : 0 < ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ := lt_of_le_of_ne hnn (Ne.symm hne)
      have h1 : (c_lin / 4) * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ < c_lin * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ :=
        mul_lt_mul_of_pos_right (by linarith) hpos
      linarith
    have hpeq : (u₁, v₁) = (u₂, v₂) := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact ⟨(Prod.mk.inj hpeq).1, (Prod.mk.inj hpeq).2⟩
  have hUX_det_pos : ∀ u v, |v| ≤ δ_F →
      let ux := fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (1, 0)
      let uy := fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (0, 1)
      let xx := fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (1, 0)
      let xy := fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (0, 1)
      C.L / 2 < ux * xy - uy * xx := by
    intro u v hv
    have hv0 : |v| < PB.δ₀ := by linarith
    have hUdiff := (PB.hU_cd u v hv0).differentiableAt (by simp)
    have hXdiff := (PB.hX_cd u v hv0).differentiableAt (by simp)
    have hDR_eq : ∀ w : ℝ × ℝ, fderiv ℝ R_map (u, v) w =
        (fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) w - w.1,
         fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) w - C.L * w.2) := fun w => by
      have h1 := (hasFDerivAt_congr_fun
        ((hUdiff.hasFDerivAt.sub (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).prodMk
          (hXdiff.hasFDerivAt.sub ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul C.L)))
        (g := R_map) fun _ => rfl).fderiv
      rw [h1]; rfl
    set ε := K_UX * |v|
    have hε_le : ε ≤ C.L / (8 * (1 + C.L)) := by
      have h1 : |v| ≤ C.L / (8 * K_UX * (1 + C.L)) :=
        hv.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : K_UX * (C.L / (8 * K_UX * (1 + C.L))) = C.L / (8 * (1 + C.L)) := by
        field_simp [hK_UX.ne', (show (1 + C.L) ≠ 0 by have := C.hL; positivity)]
      nlinarith
    have hε_bound : ∀ w : ℝ × ℝ, ‖w‖ = 1 → ‖fderiv ℝ R_map (u, v) w‖ ≤ ε := fun w hw => by
      calc ‖fderiv ℝ R_map (u, v) w‖ ≤ ‖fderiv ℝ R_map (u, v)‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ R_map (u, v)‖ := by rw [hw, mul_one]
        _ ≤ ε := hDR_le u v (hv.trans hδ_F_le)
    have h10 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by rw [Prod.norm_def]; simp
    have h01 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by rw [Prod.norm_def]; simp
    have hb1 := hε_bound (1, 0) h10
    have hb2 := hε_bound (0, 1) h01
    rw [hDR_eq, Prod.norm_def] at hb1 hb2
    simp only [Real.norm_eq_abs, mul_zero, sub_zero, mul_one] at hb1 hb2
    set ux := fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (1, 0)
    set uy := fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (0, 1)
    set xx := fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (1, 0)
    set xy := fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (0, 1)
    have hux : |ux - 1| ≤ ε := le_trans (le_max_left _ _) hb1
    have hxx : |xx| ≤ ε := le_trans (le_max_right _ _) hb1
    have huy : |uy| ≤ ε := le_trans (le_max_left _ _) hb2
    have hxy : |xy - C.L| ≤ ε := le_trans (le_max_right _ _) hb2
    have hε1 : ε ≤ 1 / 8 := by
      have : C.L / (8 * (1 + C.L)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by have := C.hL; positivity) (by norm_num)]; linarith [C.hL]
      exact hε_le.trans this
    have hεL : ε * (1 + C.L) ≤ C.L / 8 := by
      have := (le_div_iff₀ (by have := C.hL; positivity : (0 : ℝ) < 8 * (1 + C.L))).mp hε_le
      linarith
    have hε0 : 0 ≤ ε := by positivity
    have h1 : 1 - ε ≤ ux := by linarith [(abs_le.mp hux).1]
    have h2 : C.L - ε ≤ xy := by linarith [(abs_le.mp hxy).1]
    have h3 : uy * xx ≤ ε ^ 2 := by
      have : |uy * xx| ≤ ε * ε := by
        rw [abs_mul]; exact mul_le_mul huy hxx (abs_nonneg _) hε0
      nlinarith [(abs_le.mp this).2]
    have hmul : (1 - ε) * (C.L - ε) ≤ ux * xy :=
      mul_le_mul h1 h2 (by nlinarith [C.hL]) (by linarith)
    nlinarith [C.hL]
  have hX_bounds : ∀ u v, |v| ≤ δ_F →
      (C.L / 2) * |v| ≤ |PB.X u v| ∧ |PB.X u v| ≤ (3 * C.L / 2) * |v| := by
    intro u v hv
    have hq := hR_quad u v (hv.trans hδ_F_le)
    have hX_err : |PB.X u v - C.L * v| ≤ K_UX * v ^ 2 := by
      have h1 : ‖R_map (u, v)‖ = max |PB.U u v - u| |PB.X u v - C.L * v| := by
        rw [Prod.norm_def]; rfl
      rw [h1] at hq
      exact (le_max_right _ _).trans hq
    have hKv : K_UX * |v| ≤ C.L / 2 := by
      have h1 : |v| ≤ c_lin / (4 * K_UX) := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : K_UX * (c_lin / (4 * K_UX)) = c_lin / 4 := by field_simp [hK_UX.ne']
      have h3 : c_lin ≤ C.L := min_le_right _ _
      nlinarith
    have htri1 : |C.L * v| - |PB.X u v - C.L * v| ≤ |PB.X u v| := by
      have := abs_sub_abs_le_abs_sub (C.L * v) (PB.X u v)
      rw [abs_sub_comm] at this; linarith
    have htri2 : |PB.X u v| ≤ |C.L * v| + |PB.X u v - C.L * v| := by
      have := abs_add_le (C.L * v) (PB.X u v - C.L * v)
      simpa using this
    rw [abs_mul, abs_of_pos C.hL] at htri1 htri2
    have hsq : v ^ 2 = |v| * |v| := by rw [← sq, sq_abs]
    rw [hsq] at hX_err
    constructor <;> nlinarith [abs_nonneg v]
  -- Surjectivity of F onto ℝ × (-ε_F, ε_F) via compactness of [0, 1]
  have hF_loc : ∀ u₀ : ℝ, ∃ ε > 0, ∀ u' x' : ℝ,
      |u' - u₀| < ε → |x'| < ε →
      ∃ u v : ℝ, |v| < δ_F ∧ F (u, v) = (u', x') := by
    intro u₀
    have h0 : |(0 : ℝ)| < PB.δ₀ := by simpa using PB.hδ₀
    have hcd : ContDiffAt ℝ ∞ F (u₀, 0) := (PB.hU_cd u₀ 0 h0).prodMk (PB.hX_cd u₀ 0 h0)
    let ph := hcd.toOpenPartialHomeomorph F (PB.hUX_fderiv0 u₀) (by simp)
    have hmem_src : (u₀, 0) ∈ ph.source :=
      hcd.mem_toOpenPartialHomeomorph_source (PB.hUX_fderiv0 u₀) (by simp)
    have hF0 : F (u₀, 0) = (u₀, 0) := Prod.ext (PB.hzero u₀).1 (PB.hzero u₀).2.2.2.1
    have hmem_tgt : (u₀, 0) ∈ ph.target := by
      simpa [ph, hF0] using hcd.image_mem_toOpenPartialHomeomorph_target (PB.hUX_fderiv0 u₀) (by simp)
    have hsymm0 : ph.symm (u₀, 0) = (u₀, 0) := by
      have := ph.left_inv hmem_src; simpa [ph, hF0] using this
    let V_small : Set (ℝ × ℝ) := {p | |p.2| < δ_F}
    have hV_open : IsOpen V_small := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hpre : ph.target ∩ ph.symm ⁻¹' V_small ∈ 𝓝 (u₀, (0 : ℝ)) :=
      Filter.inter_mem (ph.open_target.mem_nhds hmem_tgt)
        ((ph.continuousAt_symm hmem_tgt).preimage_mem_nhds
          (by rw [hsymm0]; exact hV_open.mem_nhds (by simpa [V_small] using hδ_F)))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨ε, hε, fun u' x' hu' hx' => ?_⟩
    have hmem : (u', x') ∈ Metric.ball (u₀, (0 : ℝ)) ε := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      simpa [Real.norm_eq_abs] using max_lt hu' hx'
    have hb := hball hmem
    exact ⟨(ph.symm (u', x')).1, (ph.symm (u', x')).2, hb.2, ph.right_inv hb.1⟩
  choose ε_fn hε_pos hF_surj_loc using hF_loc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ u₀ ∈ Set.Icc (0 : ℝ) 1, Metric.ball u₀ (ε_fn u₀) :=
    fun u hu => Set.mem_biUnion hu (Metric.mem_ball_self (hε_pos u))
  obtain ⟨t_cov, _, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun u₀ _ => Metric.isOpen_ball) hcov
  let F_cov : Finset ℝ := ht_fin.toFinset
  have hF_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ u₀ ∈ F_cov, Metric.ball u₀ (ε_fn u₀) := fun u hu => by
    obtain ⟨u_i, hu_i, hball⟩ := Set.mem_iUnion₂.mp (ht_cov hu)
    exact Set.mem_iUnion₂.mpr ⟨u_i, ht_fin.mem_toFinset.mpr hu_i, hball⟩
  have hF_ne : F_cov.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hF_cov (left_mem_Icc.mpr zero_le_one)
    simp [hemp] at this
  set ε_F := F_cov.inf' hF_ne ε_fn
  have hε_F : 0 < ε_F := (Finset.lt_inf'_iff hF_ne).mpr fun u₀ _ => hε_pos u₀
  have hF_shift : ∀ (k : ℤ) (u v : ℝ), |v| < PB.δ₀ → F (u + k, v) = ((F (u, v)).1 + k, (F (u, v)).2) := by
    intro k u v hv
    ext
    · exact quasiperiodic_int_shift (f := fun s => PB.U s v) (fun s => (PB.hper s v hv).1) k u
    · exact periodic_int_shift (f := fun s => PB.X s v) (fun s => (PB.hper s v hv).2.2.2.1) k u
  have hF_surj : ∀ p : ℝ × ℝ, |p.2| < ε_F → ∃ q : ℝ × ℝ, |q.2| < δ_F ∧ F q = p := by
    intro p hp
    set uf := Int.fract p.1
    obtain ⟨u_i, hu_iF, hu_ball⟩ := Set.mem_iUnion₂.mp
      (hF_cov ⟨Int.fract_nonneg p.1, (Int.fract_lt_one p.1).le⟩)
    have hdu : |uf - u_i| < ε_fn u_i := by simpa [Real.dist_eq] using hu_ball
    have hdx : |p.2| < ε_fn u_i := lt_of_lt_of_le hp (Finset.inf'_le ε_fn hu_iF)
    obtain ⟨u, v, hv, hFeq⟩ := hF_surj_loc u_i uf p.2 hdu hdx
    refine ⟨(u + (⌊p.1⌋ : ℝ), v), hv, ?_⟩
    rw [hF_shift ⌊p.1⌋ u v (hv.trans_le (hδ_F_le.trans (by linarith [PB.hδ₀]))), hFeq]
    exact Prod.ext (by unfold uf Int.fract; ring) rfl
  let Finv : ℝ × ℝ → ℝ × ℝ := fun p => if hp : |p.2| < ε_F then Classical.choose (hF_surj p hp) else (0, 0)
  have hFinv : ∀ p : ℝ × ℝ, |p.2| < ε_F → |(Finv p).2| < δ_F ∧ F (Finv p) = p := fun p hp => by
    simp only [Finv, dif_pos hp]; exact Classical.choose_spec (hF_surj p hp)
  -- Smoothness of Finv on |x'| < ε_F
  have hFinv_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ Finv (u', x') := by
    intro u' x' hx'
    obtain ⟨hv_lt, hFeq⟩ := hFinv (u', x') hx'
    set u := (Finv (u', x')).1; set v := (Finv (u', x')).2
    have hv0 : |v| < PB.δ₀ := by linarith [PB.hδ₀, hδ_F_le]
    have hcd_F : ContDiffAt ℝ ∞ F (u, v) := (PB.hU_cd u v hv0).prodMk (PB.hX_cd u v hv0)
    have hdet : fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (1, 0) *
        fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (0, 1) -
        fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (0, 1) *
        fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (1, 0) ≠ 0 :=
      (lt_trans (by have := C.hL; positivity) (hUX_det_pos u v hv_lt.le)).ne'
    let eqv := cleOfTwoByTwo hdet
    have hF' : HasFDerivAt F (eqv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u, v) := by
      have hUd := (PB.hU_cd u v hv0).differentiableAt (by simp)
      have hXd := (PB.hX_cd u v hv0).differentiableAt (by simp)
      refine hasFDerivAt_congr_clm
        (hasFDerivAt_congr_fun (hUd.hasFDerivAt.prodMk hXd.hasFDerivAt) (g := F) fun _ => rfl) ?_
      rintro ⟨a, b⟩
      have hsp : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
      ext
      · change fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (a, b) =
            fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (1, 0) * a +
            fderiv ℝ (fun p : ℝ × ℝ => PB.U p.1 p.2) (u, v) (0, 1) * b
        conv_lhs => rw [hsp]
        rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]; ring
      · change fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (a, b) =
            fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (1, 0) * a +
            fderiv ℝ (fun p : ℝ × ℝ => PB.X p.1 p.2) (u, v) (0, 1) * b
        conv_lhs => rw [hsp]
        rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]; ring
    let ph := hcd_F.toOpenPartialHomeomorph F hF' (by simp)
    have hFeq' : F (u, v) = (u', x') := hFeq
    have hsymm_cd : ContDiffAt ℝ ∞ ph.symm (u', x') := by
      rw [← hFeq']
      exact hcd_F.to_localInverse hF' (by simp)
    have heq_nhds : Finv =ᶠ[𝓝 (u', x')] ph.symm := by
      have hmem_tgt : (u', x') ∈ ph.target := by
        rw [← hFeq']
        exact hcd_F.image_mem_toOpenPartialHomeomorph_target hF' (by simp)
      have hsymm_val : ph.symm (u', x') = (u, v) := by
        rw [← hFeq']
        exact ph.left_inv (hcd_F.mem_toOpenPartialHomeomorph_source hF' (by simp))
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u', x'), |p.2| < ε_F :=
        (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds hx')
      have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u', x'), p ∈ ph.target := ph.open_target.mem_nhds hmem_tgt
      have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u', x'), |(ph.symm p).2| < δ_F :=
        (continuous_abs.comp continuous_snd).continuousAt.comp (ph.continuousAt_symm hmem_tgt)
          |>.preimage_mem_nhds (Iio_mem_nhds (by simpa [hsymm_val] using hv_lt))
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
      obtain ⟨hv_p, hFp⟩ := hFinv p hp1
      have hFsym : F (ph.symm p) = p := ph.right_inv hp2
      have hpr := hUX_inj (Finv p).1 (Finv p).2 (ph.symm p).1 (ph.symm p).2 hv_p.le hp3.le
        (congrArg Prod.fst (hFp.trans hFsym.symm)) (congrArg Prod.snd (hFp.trans hFsym.symm))
      exact Prod.ext hpr.1 hpr.2
    exact hsymm_cd.congr_of_eventuallyEq heq_nhds
  -- Define p₁ and y₁
  let p₁ : ℝ → ℝ → ℝ := fun u' x' => PB.P (Finv (u', x')).1 (Finv (u', x')).2
  let y₁ : ℝ → ℝ → ℝ := fun u' x' => PB.Y (Finv (u', x')).1 (Finv (u', x')).2
  have hp₁_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p₁ p.1 p.2) (u', x') := by
    intro u' x' hx'
    obtain ⟨hv_lt, _⟩ := hFinv (u', x') hx'
    exact (PB.hP_cd _ _ (hv_lt.trans_le (hδ_F_le.trans (half_lt_self PB.hδ₀).le))).comp (u', x') (hFinv_cd u' x' hx')
  have hy₁_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => y₁ p.1 p.2) (u', x') := by
    intro u' x' hx'
    obtain ⟨hv_lt, _⟩ := hFinv (u', x') hx'
    exact (PB.hY_cd _ _ (hv_lt.trans_le (hδ_F_le.trans (half_lt_self PB.hδ₀).le))).comp (u', x') (hFinv_cd u' x' hx')
  have hFinv_per : ∀ u' x', |x'| < ε_F →
      Finv (u' + 1, x') = ((Finv (u', x')).1 + 1, (Finv (u', x')).2) := by
    intro u' x' hx'
    obtain ⟨hv1, hF1⟩ := hFinv (u' + 1, x') hx'
    obtain ⟨hv2, hF2⟩ := hFinv (u', x') hx'
    have hFshift : F ((Finv (u', x')).1 + 1, (Finv (u', x')).2) = (u' + 1, x') := by
      have hp := PB.hper (Finv (u', x')).1 (Finv (u', x')).2 (by linarith [PB.hδ₀, hδ_F_le])
      have hU2 : PB.U (Finv (u', x')).1 (Finv (u', x')).2 = u' := congrArg Prod.fst hF2
      have hX2 : PB.X (Finv (u', x')).1 (Finv (u', x')).2 = x' := congrArg Prod.snd hF2
      exact Prod.ext (by simp [F, hp.1, hU2]) (by simp [F, hp.2.2.2.1, hX2])
    have hpr := hUX_inj _ _ _ _ hv1.le hv2.le
      (congrArg Prod.fst (hF1.trans hFshift.symm)) (congrArg Prod.snd (hF1.trans hFshift.symm))
    exact Prod.ext hpr.1 hpr.2
  have hFinv_sym : ∀ u' x', |x'| < ε_F →
      Finv (u', -x') = ((Finv (u', x')).1, -(Finv (u', x')).2) := by
    intro u' x' hx'
    obtain ⟨hv1, hF1⟩ := hFinv (u', -x') (by simpa using hx')
    obtain ⟨hv2, hF2⟩ := hFinv (u', x') hx'
    have hFneg : F ((Finv (u', x')).1, -(Finv (u', x')).2) = (u', -x') := by
      have hs := PB.hsym (Finv (u', x')).1 (Finv (u', x')).2 (by linarith [PB.hδ₀, hδ_F_le])
      have hU2 : PB.U (Finv (u', x')).1 (Finv (u', x')).2 = u' := congrArg Prod.fst hF2
      have hX2 : PB.X (Finv (u', x')).1 (Finv (u', x')).2 = x' := congrArg Prod.snd hF2
      exact Prod.ext (by simp [F, hs.1, hU2]) (by simp [F, hs.2.2.2.1, hX2])
    have hpr := hUX_inj _ _ _ _ hv1.le (by simpa using hv2.le)
      (congrArg Prod.fst (hF1.trans hFneg.symm)) (congrArg Prod.snd (hF1.trans hFneg.symm))
    exact Prod.ext hpr.1 hpr.2
  have hFinv_zero : ∀ u', Finv (u', 0) = (u', 0) := by
    intro u'
    have h0 : |(0 : ℝ)| < ε_F := by simpa using hε_F
    obtain ⟨hv, hFeq⟩ := hFinv (u', 0) h0
    have hF0 : F (u', 0) = (u', 0) := Prod.ext (PB.hzero u').1 (PB.hzero u').2.2.2.1
    have hpr := hUX_inj _ _ _ _ hv.le (by simpa using hδ_F.le)
      (congrArg Prod.fst (hFeq.trans hF0.symm)) (congrArg Prod.snd (hFeq.trans hF0.symm))
    exact Prod.ext hpr.1 hpr.2
  have hp₁_per : ∀ u' x', |x'| < ε_F → p₁ (u' + 1) x' = p₁ u' x' := fun u' x' hx' => by
    obtain ⟨hv, _⟩ := hFinv (u', x') hx'
    simp only [p₁, hFinv_per u' x' hx']
    exact (PB.hper _ _ (by linarith [PB.hδ₀, hδ_F_le])).2.2.1
  have hy₁_per : ∀ u' x', |x'| < ε_F → y₁ (u' + 1) x' = y₁ u' x' := fun u' x' hx' => by
    obtain ⟨hv, _⟩ := hFinv (u', x') hx'
    simp only [y₁, hFinv_per u' x' hx']
    exact (PB.hper _ _ (by linarith [PB.hδ₀, hδ_F_le])).2.2.2.2
  have hp₁_sym : ∀ u' x', |x'| < ε_F → p₁ u' (-x') = p₁ u' x' := fun u' x' hx' => by
    obtain ⟨hv, _⟩ := hFinv (u', x') hx'
    simp only [p₁, hFinv_sym u' x' hx']
    exact (PB.hsym _ _ (by linarith [PB.hδ₀, hδ_F_le])).2.2.1
  have hy₁_sym : ∀ u' x', |x'| < ε_F → y₁ u' (-x') = -y₁ u' x' := fun u' x' hx' => by
    obtain ⟨hv, _⟩ := hFinv (u', x') hx'
    simp only [y₁, hFinv_sym u' x' hx']
    exact (PB.hsym _ _ (by linarith [PB.hδ₀, hδ_F_le])).2.2.2.2
  -- Closedness: ∂_{x'} p₁ = ∂_{u'} y₁ via tubeMap_symp_pullback + chord_map_lagrangian!
  have hclosed : ∀ u' x', |x'| < ε_F →
      fderiv ℝ (fun p : ℝ × ℝ => p₁ p.1 p.2) (u', x') (0, 1) =
        fderiv ℝ (fun p : ℝ × ℝ => y₁ p.1 p.2) (u', x') (1, 0) := by
    intro u' x' hx'
    obtain ⟨hv_lt, hFeq⟩ := hFinv (u', x') hx'
    have hq_rad : 0 < 1 - 2 * C.κ u' * (p₁ u' x' + (1 / 2) * C.κ u' * C.L * (x' ^ 2 + y₁ u' x' ^ 2)) / C.L := by
      have hUeq : PB.U (Finv (u', x')).1 (Finv (u', x')).2 = u' := congrArg Prod.fst hFeq
      have hXeq : PB.X (Finv (u', x')).1 (Finv (u', x')).2 = x' := congrArg Prod.snd hFeq
      have hQeq : p₁ u' x' + (1 / 2) * C.κ u' * C.L * (x' ^ 2 + y₁ u' x' ^ 2) =
          PB.Q (Finv (u', x')).1 (Finv (u', x')).2 := by
        have h := PB.hQ_eq (Finv (u', x')).1 (Finv (u', x')).2
        rwa [hUeq, hXeq] at h
      have hQlt := PB.hQ_lt (Finv (u', x')).1 (Finv (u', x')).2 (by linarith [hδ₁_lt, hδ_F_le])
      have hrad := PB.hrad_ge (PB.U (Finv (u', x')).1 (Finv (u', x')).2)
        (PB.Q (Finv (u', x')).1 (Finv (u', x')).2) (hQlt.le.trans (by linarith [PB.hQ₀]))
      rw [hUeq, ← hQeq] at hrad
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hrad
    have hpull := C.tubeMap_symp_pullback
      (u := Prod.fst) (p := fun p => p₁ p.1 p.2) (x := Prod.snd) (y := fun p => y₁ p.1 p.2)
      (a := (u', x'))
      differentiableAt_fst ((hp₁_cd u' x' hx').differentiableAt (by simp))
      differentiableAt_snd ((hy₁_cd u' x' hx').differentiableAt (by simp)) hq_rad
    -- On a neighborhood of (u', x'), tubeMap(p.1, p₁ p, p.2, y₁ p) = chord_map (Finv p)
    let Φ : ℝ × ℝ → ℂ × ℂ := fun q =>
      ((C.α (q.1 + q.2) + C.α (q.1 - q.2)) / 2, (C.α (q.1 + q.2) - C.α (q.1 - q.2)) / 2)
    have hev : (fun p : ℝ × ℝ => C.tubeMap p.1 (p₁ p.1 p.2) p.2 (y₁ p.1 p.2)) =ᶠ[𝓝 (u', x')]
        (Φ ∘ Finv) := by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hx')] with p hp
      obtain ⟨hvp, hFp⟩ := hFinv p hp
      have hUeq : PB.U (Finv p).1 (Finv p).2 = p.1 := congrArg Prod.fst hFp
      have hXeq : PB.X (Finv p).1 (Finv p).2 = p.2 := congrArg Prod.snd hFp
      have h := PB.hMap_eq (Finv p).1 (Finv p).2 (by linarith [PB.hδ₀, hδ_F_le])
      rwa [hUeq, hXeq] at h
    have hΦ_diff : DifferentiableAt ℝ Φ (Finv (u', x')) := by
      have h1 : ContDiff ℝ ∞ Φ :=
        (((C.hα_smooth.comp (contDiff_fst.add contDiff_snd)).add
          (C.hα_smooth.comp (contDiff_fst.sub contDiff_snd))).div_const 2).prodMk
        (((C.hα_smooth.comp (contDiff_fst.add contDiff_snd)).sub
          (C.hα_smooth.comp (contDiff_fst.sub contDiff_snd))).div_const 2)
      exact h1.differentiable (by simp) _
    have hFinv_diff : DifferentiableAt ℝ Finv (u', x') := (hFinv_cd u' x' hx').differentiableAt (by simp)
    have hfd_eq : fderiv ℝ (fun p : ℝ × ℝ => C.tubeMap p.1 (p₁ p.1 p.2) p.2 (y₁ p.1 p.2)) (u', x') =
        (fderiv ℝ Φ (Finv (u', x'))).comp (fderiv ℝ Finv (u', x')) := by
      rw [hev.fderiv_eq, (hΦ_diff.hasFDerivAt.comp (u', x') hFinv_diff.hasFDerivAt).fderiv]
    -- ω(d(Φ ∘ Finv)(1,0), d(Φ ∘ Finv)(0,1)) = det(dFinv) * ω(∂_u Φ, ∂_v Φ) = 0!
    have hsymp0 :
        let da := fderiv ℝ (fun p : ℝ × ℝ => C.tubeMap p.1 (p₁ p.1 p.2) p.2 (y₁ p.1 p.2)) (u', x') (1, 0)
        let db := fderiv ℝ (fun p : ℝ × ℝ => C.tubeMap p.1 (p₁ p.1 p.2) p.2 (y₁ p.1 p.2)) (u', x') (0, 1)
        (starRingEnd ℂ da.1 * db.1 + starRingEnd ℂ da.2 * db.2).im = 0 := by
      dsimp only
      rw [hfd_eq]
      simp only [ContinuousLinearMap.comp_apply]
      set v1 := fderiv ℝ Finv (u', x') (1, 0)
      set v2 := fderiv ℝ Finv (u', x') (0, 1)
      set Φu := fderiv ℝ Φ (Finv (u', x')) (1, 0)
      set Φv := fderiv ℝ Φ (Finv (u', x')) (0, 1)
      have hlin : ∀ w : ℝ × ℝ, fderiv ℝ Φ (Finv (u', x')) w = w.1 • Φu + w.2 • Φv := fun w => by
        have hs : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
        conv_lhs => rw [hs]
        rw [map_add, map_smul, map_smul]
      rw [hlin v1, hlin v2]
      have hlag : (starRingEnd ℂ Φu.1 * Φv.1 + starRingEnd ℂ Φu.2 * Φv.2).im = 0 :=
        C.chord_map_lagrangian (Finv (u', x')).1 (Finv (u', x')).2
      have hlag' : (starRingEnd ℂ Φv.1 * Φu.1 + starRingEnd ℂ Φv.2 * Φu.2).im = 0 := by
        have h1 : starRingEnd ℂ Φv.1 * Φu.1 + starRingEnd ℂ Φv.2 * Φu.2 =
            starRingEnd ℂ (starRingEnd ℂ Φu.1 * Φv.1 + starRingEnd ℂ Φu.2 * Φv.2) := by
          simp only [map_add, map_mul, starRingEnd_self_apply]; ring
        rw [h1, Complex.conj_im, hlag, neg_zero]
      have hd1 : (starRingEnd ℂ Φu.1 * Φu.1 + starRingEnd ℂ Φu.2 * Φu.2).im = 0 := by
        rw [Complex.add_im, mul_comm _ Φu.1, Complex.mul_conj, mul_comm _ Φu.2, Complex.mul_conj]; simp
      have hd2 : (starRingEnd ℂ Φv.1 * Φv.1 + starRingEnd ℂ Φv.2 * Φv.2).im = 0 := by
        rw [Complex.add_im, mul_comm _ Φv.1, Complex.mul_conj, mul_comm _ Φv.2, Complex.mul_conj]; simp
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
        map_add, map_mul, Complex.conj_ofReal]
      have hexp :
          ((v1.1 : ℂ) * starRingEnd ℂ Φu.1 + (v1.2 : ℂ) * starRingEnd ℂ Φv.1) *
            ((v2.1 : ℂ) * Φu.1 + (v2.2 : ℂ) * Φv.1) +
          ((v1.1 : ℂ) * starRingEnd ℂ Φu.2 + (v1.2 : ℂ) * starRingEnd ℂ Φv.2) *
            ((v2.1 : ℂ) * Φu.2 + (v2.2 : ℂ) * Φv.2) =
          ((v1.1 * v2.1 : ℝ) : ℂ) * (starRingEnd ℂ Φu.1 * Φu.1 + starRingEnd ℂ Φu.2 * Φu.2) +
          ((v1.1 * v2.2 : ℝ) : ℂ) * (starRingEnd ℂ Φu.1 * Φv.1 + starRingEnd ℂ Φu.2 * Φv.2) +
          ((v1.2 * v2.1 : ℝ) : ℂ) * (starRingEnd ℂ Φv.1 * Φu.1 + starRingEnd ℂ Φv.2 * Φu.2) +
          ((v1.2 * v2.2 : ℝ) : ℂ) * (starRingEnd ℂ Φv.1 * Φv.1 + starRingEnd ℂ Φv.2 * Φv.2) := by
        push_cast; ring
      rw [hexp]
      simp only [Complex.add_im, Complex.im_ofReal_mul, hd1, hd2, hlag, hlag', mul_zero, add_zero]
    dsimp only at hpull hsymp0
    rw [hsymp0] at hpull
    have hf1 : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) (u', x') (1, 0) = 1 := by
      rw [hasFDerivAt_fst.fderiv]; rfl
    have hf2 : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) (u', x') (0, 1) = 0 := by
      rw [hasFDerivAt_fst.fderiv]; rfl
    have hs1 : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) (u', x') (1, 0) = 0 := by
      rw [hasFDerivAt_snd.fderiv]; rfl
    have hs2 : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) (u', x') (0, 1) = 1 := by
      rw [hasFDerivAt_snd.fderiv]; rfl
    rw [hf1, hf2, hs1, hs2] at hpull
    linarith
  refine ⟨⟨PB, δ_F, ε_F, hδ_F, hδ_F_le, hε_F, hUX_inj, hUX_det_pos,
    ⟨K_UX, hK_UX, ?_, fun u v hv => ?_⟩, hX_bounds, Finv, hFinv, hFinv_cd, hFinv_zero,
    p₁, y₁, fun _ _ => rfl, fun _ _ => rfl, hp₁_cd, hy₁_cd, hp₁_per, hy₁_per, hp₁_sym, hy₁_sym, hclosed⟩⟩
  · have h1 : δ_F ≤ c_lin / (4 * K_UX) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : K_UX * δ_F ≤ K_UX * (c_lin / (4 * K_UX)) := mul_le_mul_of_nonneg_left h1 hK_UX.le
    have h3 : K_UX * (c_lin / (4 * K_UX)) = c_lin / 4 := by field_simp [hK_UX.ne']
    linarith
  · have hq := hR_quad u v (hv.trans hδ_F_le)
    rw [Prod.norm_def] at hq
    exact ⟨(le_max_left _ _).trans hq, (le_max_right _ _).trans hq, hDR_le u v (hv.trans hδ_F_le)⟩

private lemma exists_smoothTubeData : Nonempty (SmoothTubeData C) := by
  obtain ⟨⟨PB, δ_F, ε_F, hδ_F, hδ_F_le, hε_F, hUX_inj, hUX_det_pos, hUX_bounds, hX_bounds,
    Finv, hFinv, hFinv_cd, hFinv_zero, p₁, y₁, hp₁_def, hy₁_def,
    hp₁_cd, hy₁_cd, hp₁_per, hy₁_per, hp₁_sym, hy₁_sym, hclosed⟩⟩ := C.exists_smoothTubeInvData
  let S : ℝ → ℝ → ℝ := fun u' x' => ∫ ξ in (0 : ℝ)..x', y₁ u' ξ
  have hS_per : ∀ u' x', |x'| < ε_F → S (u' + 1) x' = S u' x' := fun u' x' hx' => by
    simp only [S]
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have hξlt : |ξ| < ε_F := by
      have h1 : |ξ| ≤ |x'| := by
        rcases le_or_gt 0 x' with h0 | h0
        · rw [Set.uIcc_of_le h0] at hξ
          rw [abs_of_nonneg hξ.1, abs_of_nonneg h0]; exact hξ.2
        · rw [Set.uIcc_of_ge h0.le] at hξ
          rw [abs_of_nonpos hξ.2, abs_of_neg h0]; linarith [hξ.1]
      exact lt_of_le_of_lt h1 hx'
    exact hy₁_per u' ξ hξlt
  have hS_sym : ∀ u' x', |x'| < ε_F → S u' (-x') = S u' x' := fun u' x' hx' => by
    simp only [S]
    have hcomp := intervalIntegral.integral_comp_neg (f := fun ξ => y₁ u' ξ) (a := 0) (b := x')
    simp only [neg_zero] at hcomp
    rw [intervalIntegral.integral_symm]
    calc -(∫ ξ in (-x')..0, y₁ u' ξ) = -(∫ ξ in (0 : ℝ)..x', y₁ u' (-ξ)) := by rw [hcomp]
      _ = -(∫ ξ in (0 : ℝ)..x', -y₁ u' ξ) := by
          congr 1
          apply intervalIntegral.integral_congr
          intro ξ hξ
          have hξlt : |ξ| < ε_F := by
            have h1 : |ξ| ≤ |x'| := by
              rcases le_or_gt 0 x' with h0 | h0
              · rw [Set.uIcc_of_le h0] at hξ
                rw [abs_of_nonneg hξ.1, abs_of_nonneg h0]; exact hξ.2
              · rw [Set.uIcc_of_ge h0.le] at hξ
                rw [abs_of_nonpos hξ.2, abs_of_neg h0]; linarith [hξ.1]
            exact lt_of_le_of_lt h1 hx'
          exact hy₁_sym u' ξ hξlt
      _ = ∫ ξ in (0 : ℝ)..x', y₁ u' ξ := by rw [intervalIntegral.integral_neg, neg_neg]
  -- Total derivative of S(u', x') = ∫_0^{x'} y₁(u', ξ) dξ
  have hS_fderiv : ∀ u' x', |x'| < ε_F →
      HasFDerivAt (fun p : ℝ × ℝ => S p.1 p.2)
        ((p₁ u' x') • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (y₁ u' x') • ContinuousLinearMap.snd ℝ ℝ ℝ) (u', x') := by
    intro u' x' hx'
    -- Step 1: ∂_{u'} S(u', x') = p₁(u', x') via Leibniz rule + hclosed + FTC!
    have hSu : ∀ a b, |b| < ε_F → HasDerivAt (fun s => S s b) (p₁ a b) a := by
      intro a b hb
      set r := (ε_F - |b|) / 2
      have hr : 0 < r := by simp only [r]; linarith
      set R := |b| + r
      have hR_ge : |b| ≤ R := by simp only [R]; linarith
      have hR_lt : R < ε_F := by simp only [R, r]; linarith
      let K : Set (ℝ × ℝ) := Set.Icc (a - 1) (a + 1) ×ˢ Set.Icc (-R) R
      have hK_sub : K ⊆ {p : ℝ × ℝ | |p.2| < ε_F} := fun p hp => by
        change |p.2| < ε_F; have := abs_le.mpr hp.2; linarith
      have hy₁_open : IsOpen {p : ℝ × ℝ | |p.2| < ε_F} :=
        isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
      have hy₁_cdOn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => y₁ p.1 p.2) {p | |p.2| < ε_F} :=
        fun p hp => (hy₁_cd p.1 p.2 hp).contDiffWithinAt
      have hdy_cont : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) p (1, 0)) K := by
        have h1 := (hy₁_cdOn.continuousOn_fderiv_of_isOpen hy₁_open (by simp)).mono hK_sub
        exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn h1
      obtain ⟨M_y, hMy⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hdy_cont
      have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := MeasureTheory.volume)
        (F := fun s ξ => y₁ s ξ)
        (F' := fun s ξ => fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) (s, ξ) (1, 0))
        (x₀ := a) (a := (0 : ℝ)) (b := b) (s := Set.Ioo (a - 1) (a + 1)) (bound := fun _ => max M_y 0)
        (Ioo_mem_nhds (by linarith) (by linarith))
        (Filter.Eventually.of_forall fun s => by
          have hc : ContinuousOn (fun ξ => y₁ s ξ) (Set.uIcc 0 b) := fun ξ hξ => by
            have hξ_lt : |ξ| < ε_F := by
              have h1 : |ξ| ≤ |b| := by
                rcases le_or_gt 0 b with h0 | h0
                · rw [Set.uIcc_of_le h0] at hξ
                  rw [abs_of_nonneg hξ.1, abs_of_nonneg h0]; exact hξ.2
                · rw [Set.uIcc_of_ge h0.le] at hξ
                  rw [abs_of_nonpos hξ.2, abs_of_neg h0]; linarith [hξ.1]
              exact lt_of_le_of_lt h1 hb
            exact ((hy₁_cd s ξ hξ_lt).continuousAt.comp
              ((continuousAt_const (y := s)).prodMk continuousAt_id)).continuousWithinAt
          exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
        (ContinuousOn.intervalIntegrable fun ξ hξ => by
          have hξ_lt : |ξ| < ε_F := by
            have h1 : |ξ| ≤ |b| := by
              rcases le_or_gt 0 b with h0 | h0
              · rw [Set.uIcc_of_le h0] at hξ
                rw [abs_of_nonneg hξ.1, abs_of_nonneg h0]; exact hξ.2
              · rw [Set.uIcc_of_ge h0.le] at hξ
                rw [abs_of_nonpos hξ.2, abs_of_neg h0]; linarith [hξ.1]
            exact lt_of_le_of_lt h1 hb
          exact ((hy₁_cd a ξ hξ_lt).continuousAt.comp
            ((continuousAt_const (y := a)).prodMk continuousAt_id)).continuousWithinAt)
        (by
          have hc : ContinuousOn (fun ξ => fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) (a, ξ) (1, 0))
              (Set.uIcc 0 b) := by
            refine hdy_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
            intro ξ hξ
            have h1 : |ξ| ≤ |b| := by
              rcases le_or_gt 0 b with h0 | h0
              · rw [Set.uIcc_of_le h0] at hξ
                rw [abs_of_nonneg hξ.1, abs_of_nonneg h0]; exact hξ.2
              · rw [Set.uIcc_of_ge h0.le] at hξ
                rw [abs_of_nonpos hξ.2, abs_of_neg h0]; linarith [hξ.1]
            exact ⟨⟨by linarith, by linarith⟩, abs_le.mp (h1.trans hR_ge)⟩
          exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
        (Filter.Eventually.of_forall fun ξ hξ s hs => by
          have hξ_le : |ξ| ≤ |b| := by
            have hmem := Set.uIoc_subset_uIcc hξ
            rcases le_or_gt 0 b with h0 | h0
            · rw [Set.uIcc_of_le h0] at hmem
              rw [abs_of_nonneg hmem.1, abs_of_nonneg h0]; exact hmem.2
            · rw [Set.uIcc_of_ge h0.le] at hmem
              rw [abs_of_nonpos hmem.2, abs_of_neg h0]; linarith [hmem.1]
          have hmemK : (s, ξ) ∈ K := ⟨⟨hs.1.le, hs.2.le⟩, abs_le.mp (hξ_le.trans hR_ge)⟩
          exact (hMy (s, ξ) hmemK).trans (le_max_left _ _))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun ξ hξ s _ => by
          have hξ_lt : |ξ| < ε_F := by
            have hmem := Set.uIoc_subset_uIcc hξ
            have h1 : |ξ| ≤ |b| := by
              rcases le_or_gt 0 b with h0 | h0
              · rw [Set.uIcc_of_le h0] at hmem
                rw [abs_of_nonneg hmem.1, abs_of_nonneg h0]; exact hmem.2
              · rw [Set.uIcc_of_ge h0.le] at hmem
                rw [abs_of_nonpos hmem.2, abs_of_neg h0]; linarith [hmem.1]
            exact lt_of_le_of_lt h1 hb
          exact hasDerivAt_fst_line ((hy₁_cd s ξ hξ_lt).differentiableAt (by simp)))
      -- Now evaluate ∫_0^b ∂_u y₁(a, ξ) dξ = ∫_0^b ∂_ξ p₁(a, ξ) dξ = p₁(a, b) - p₁(a, 0) = p₁(a, b)!
      have hint_eq : (∫ ξ in (0 : ℝ)..b, fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) (a, ξ) (1, 0)) = p₁ a b := by
        have hcongr : (∫ ξ in (0 : ℝ)..b, fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) (a, ξ) (1, 0)) =
            ∫ ξ in (0 : ℝ)..b, fderiv ℝ (fun q : ℝ × ℝ => p₁ q.1 q.2) (a, ξ) (0, 1) := by
          apply intervalIntegral.integral_congr
          intro ξ hξ
          have hξ_lt : |ξ| < ε_F := by
            have h1 : |ξ| ≤ |b| := by
              rcases le_or_gt 0 b with h0 | h0
              · rw [Set.uIcc_of_le h0] at hξ
                rw [abs_of_nonneg hξ.1, abs_of_nonneg h0]; exact hξ.2
              · rw [Set.uIcc_of_ge h0.le] at hξ
                rw [abs_of_nonpos hξ.2, abs_of_neg h0]; linarith [hξ.1]
            exact lt_of_le_of_lt h1 hb
          exact (hclosed a ξ hξ_lt).symm
        rw [hcongr]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun ξ => p₁ a ξ)
          (f' := fun ξ => fderiv ℝ (fun q : ℝ × ℝ => p₁ q.1 q.2) (a, ξ) (0, 1))
          (fun ξ hξ => by
            have hξ_lt : |ξ| < ε_F := by
              have h1 : |ξ| ≤ |b| := by
                rcases le_or_gt 0 b with h0 | h0
                · rw [Set.uIcc_of_le h0] at hξ
                  rw [abs_of_nonneg hξ.1, abs_of_nonneg h0]; exact hξ.2
                · rw [Set.uIcc_of_ge h0.le] at hξ
                  rw [abs_of_nonpos hξ.2, abs_of_neg h0]; linarith [hξ.1]
              exact lt_of_le_of_lt h1 hb
            exact hasDerivAt_snd_line ((hp₁_cd a ξ hξ_lt).differentiableAt (by simp)))
          (by
            have hp₁_cdOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => p₁ q.1 q.2) {q | |q.2| < ε_F} :=
              fun q hq => (hp₁_cd q.1 q.2 hq).contDiffWithinAt
            have hc : ContinuousOn (fun ξ => fderiv ℝ (fun q : ℝ × ℝ => p₁ q.1 q.2) (a, ξ) (0, 1))
                (Set.uIcc 0 b) := by
              have h1 := (hp₁_cdOn.continuousOn_fderiv_of_isOpen hy₁_open (by simp))
              refine ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn h1).comp
                (continuous_const.prodMk continuous_id).continuousOn ?_
              intro ξ hξ
              change |ξ| < ε_F
              have h1 : |ξ| ≤ |b| := by
                rcases le_or_gt 0 b with h0 | h0
                · rw [Set.uIcc_of_le h0] at hξ
                  rw [abs_of_nonneg hξ.1, abs_of_nonneg h0]; exact hξ.2
                · rw [Set.uIcc_of_ge h0.le] at hξ
                  rw [abs_of_nonpos hξ.2, abs_of_neg h0]; linarith [hξ.1]
              exact lt_of_le_of_lt h1 hb
            exact hc.intervalIntegrable)
        have hp0 : p₁ a 0 = 0 := by rw [hp₁_def, hFinv_zero]; exact (PB.hzero a).2.2.1
        rw [hftc, hp0, sub_zero]
      have hret := hleib.2
      rwa [hint_eq] at hret
    -- Step 2: Combine continuous partial derivatives ∂_u S = p₁ and ∂_x S = y₁ into HasFDerivAt S!
    -- For any (du, dx) near (0, 0):
    -- S(u' + du, x' + dx) - S(u', x') = (S(u' + du, x' + dx) - S(u', x' + dx)) + (S(u', x' + dx) - S(u', x'))
    -- = (∫_0^{du} p₁(u' + t, x' + dx) dt) + (∫_{x'}^{x' + dx} y₁(u', ξ) dξ) — MVT gives o(‖(du, dx)‖)!
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hp_cont : ContinuousAt (fun p : ℝ × ℝ => p₁ p.1 p.2) (u', x') := (hp₁_cd u' x' hx').continuousAt
    have hy_cont : ContinuousAt (fun p : ℝ × ℝ => y₁ p.1 p.2) (u', x') := (hy₁_cd u' x' hx').continuousAt
    obtain ⟨r₁, hr₁, hp_ball⟩ := Metric.continuousAt_iff.mp hp_cont (c / 2) (by positivity)
    obtain ⟨r₂, hr₂, hy_ball⟩ := Metric.continuousAt_iff.mp hy_cont (c / 2) (by positivity)
    set r := min (min r₁ r₂) ((ε_F - |x'|) / 2)
    have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr] with h hh
    have hh_lt : max |h.1| |h.2| < r := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hh
    have hh1 : |h.1| < r := (le_max_left _ _).trans_lt hh_lt
    have hh2 : |h.2| < r := (le_max_right _ _).trans_lt hh_lt
    have hx'h : |x' + h.2| < ε_F := by
      have : |x' + h.2| ≤ |x'| + |h.2| := abs_add_le _ _
      have : r ≤ (ε_F - |x'|) / 2 := min_le_right _ _
      linarith
    -- Term 1: |S(u'+h.1, x'+h.2) - S(u', x'+h.2) - p₁(u', x') * h.1| ≤ (c/2) * |h.1|
    have ht1 : |S (u' + h.1) (x' + h.2) - S u' (x' + h.2) - p₁ u' x' * h.1| ≤ (c / 2) * |h.1| := by
      let g : ℝ → ℝ := fun s => S s (x' + h.2) - p₁ u' x' * s
      have hgd : ∀ s, HasDerivAt g (p₁ s (x' + h.2) - p₁ u' x') s := fun s => by
        have h1 := (hSu s (x' + h.2) hx'h).sub ((hasDerivAt_id' s).const_mul (p₁ u' x'))
        rwa [mul_one] at h1
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := g) (s := Set.Icc (u' - |h.1|) (u' + |h.1|)) (C := c / 2)
        (x := u') (y := u' + h.1)
        (fun s _ => (hgd s).differentiableAt)
        (fun s hs => by
          rw [(hgd s).deriv]
          have hdist : dist (s, x' + h.2) (u', x') < r₁ := by
            rw [dist_eq_norm, Prod.norm_def]
            have h1 : |s - u'| < r₁ := by
              have : |s - u'| ≤ |h.1| := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
              exact lt_of_le_of_lt this (hh1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
            have h2 : |x' + h.2 - x'| < r₁ := by
              simpa using hh2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
            simpa [Real.norm_eq_abs] using max_lt h1 h2
          exact (hp_ball hdist).le)
        (convex_Icc _ _)
        ⟨by linarith [abs_nonneg h.1], by linarith [abs_nonneg h.1]⟩
        ⟨by linarith [neg_abs_le h.1], by linarith [le_abs_self h.1]⟩
      have hgeq : g (u' + h.1) - g u' = S (u' + h.1) (x' + h.2) - S u' (x' + h.2) - p₁ u' x' * h.1 := by
        simp only [g]; ring
      simpa [hgeq, Real.norm_eq_abs] using hmv
    -- Term 2: |S(u', x'+h.2) - S(u', x') - y₁(u', x') * h.2| ≤ (c/2) * |h.2|
    have ht2 : |S u' (x' + h.2) - S u' x' - y₁ u' x' * h.2| ≤ (c / 2) * |h.2| := by
      let g : ℝ → ℝ := fun ξ => S u' ξ - y₁ u' x' * ξ
      have hg_deriv : ∀ ξ, |ξ - x'| ≤ |h.2| → HasDerivAt g (y₁ u' ξ - y₁ u' x') ξ := fun ξ hξ => by
        have hξlt : |ξ| < ε_F := by
          have : |ξ| ≤ |x'| + |ξ - x'| := by
            have := abs_add_le x' (ξ - x'); simpa using this
          have : r ≤ (ε_F - |x'|) / 2 := min_le_right _ _
          linarith
        have hi := intervalIntegral.integral_hasDerivAt_right
          (ContinuousOn.intervalIntegrable fun t ht => by
            have htlt : |t| < ε_F := by
              have h1 : |t| ≤ |ξ| := by
                rcases le_or_gt 0 ξ with h0 | h0
                · rw [Set.uIcc_of_le h0] at ht
                  rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
                · rw [Set.uIcc_of_ge h0.le] at ht
                  rw [abs_of_nonpos ht.2, abs_of_neg h0]; linarith [ht.1]
              exact lt_of_le_of_lt h1 hξlt
            exact ((hy₁_cd u' t htlt).continuousAt.comp
              ((continuousAt_const (y := u')).prodMk continuousAt_id)).continuousWithinAt)
          (ContinuousAt.stronglyMeasurableAtFilter (isOpen_lt continuous_abs continuous_const)
            (fun t ht => (hy₁_cd u' t ht).continuousAt.comp
              ((continuousAt_const (y := u')).prodMk continuousAt_id)) ξ hξlt)
          ((hy₁_cd u' ξ hξlt).continuousAt.comp ((continuousAt_const (y := u')).prodMk continuousAt_id))
        have h1 := hi.sub ((hasDerivAt_id' ξ).const_mul (y₁ u' x'))
        rwa [mul_one] at h1
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := g) (s := Set.Icc (x' - |h.2|) (x' + |h.2|)) (C := c / 2)
        (x := x') (y := x' + h.2)
        (fun ξ hξ => (hg_deriv ξ (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)).differentiableAt)
        (fun ξ hξ => by
          have hξb : |ξ - x'| ≤ |h.2| := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          rw [(hg_deriv ξ hξb).deriv]
          have hdist : dist (u', ξ) (u', x') < r₂ := by
            rw [dist_eq_norm, Prod.norm_def]
            have h2 : |ξ - x'| < r₂ := lt_of_le_of_lt hξb
              (hh2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
            simpa [Real.norm_eq_abs] using max_lt hr₂ h2
          exact (hy_ball hdist).le)
        (convex_Icc _ _)
        ⟨by linarith [abs_nonneg h.2], by linarith [abs_nonneg h.2]⟩
        ⟨by linarith [neg_abs_le h.2], by linarith [le_abs_self h.2]⟩
      have hgeq : g (x' + h.2) - g x' = S u' (x' + h.2) - S u' x' - y₁ u' x' * h.2 := by
        simp only [g]; ring
      simpa [hgeq, Real.norm_eq_abs] using hmv
    have hsum : S (u' + h.1) (x' + h.2) - S u' x' - (p₁ u' x' * h.1 + y₁ u' x' * h.2) =
        (S (u' + h.1) (x' + h.2) - S u' (x' + h.2) - p₁ u' x' * h.1) +
        (S u' (x' + h.2) - S u' x' - y₁ u' x' * h.2) := by ring
    change ‖S (u' + h.1) (x' + h.2) - S u' x' - (p₁ u' x' * h.1 + y₁ u' x' * h.2)‖ ≤ c * ‖h‖
    rw [hsum, Real.norm_eq_abs]
    have hnorm : ‖h‖ = max |h.1| |h.2| := by rw [Prod.norm_def]; rfl
    rw [hnorm]
    calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (c / 2) * |h.1| + (c / 2) * |h.2| := add_le_add ht1 ht2
      _ ≤ (c / 2) * max |h.1| |h.2| + (c / 2) * max |h.1| |h.2| := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = c * max |h.1| |h.2| := by ring
  -- ContDiffAt ℝ ∞ S follows immediately from hS_fderiv and ContDiffAt ℝ ∞ of p₁ and y₁!
  have hS_cd : ∀ u' x', |x'| < ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => S p.1 p.2) (u', x') := by
    intro u' x' hx'
    rw [contDiffAt_infty]
    intro n
    cases n with
    | zero => exact contDiffAt_zero.mpr ⟨{p : ℝ × ℝ | |p.2| < ε_F},
        (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds hx'),
        fun p hp => (hS_fderiv p.1 p.2 hp).differentiableAt.continuousAt.continuousWithinAt⟩
    | succ m =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
      rw [contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun p => (p₁ p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (y₁ p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, ?_⟩
      · exact ⟨{p : ℝ × ℝ | |p.2| < ε_F},
          (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds hx'),
          fun p hp => hS_fderiv p.1 p.2 hp⟩
      · have hm_le : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
        have hp1 : ContDiffAt ℝ m (fun p : ℝ × ℝ => p₁ p.1 p.2) (u', x') :=
          (hp₁_cd u' x' hx').of_le hm_le
        have hy1 : ContDiffAt ℝ m (fun p : ℝ × ℝ => y₁ p.1 p.2) (u', x') :=
          (hy₁_cd u' x' hx').of_le hm_le
        exact (hp1.smul contDiffAt_const).add (hy1.smul contDiffAt_const)
  have hS_match : ∀ u v, |v| ≤ δ_F → |PB.X u v| < ε_F →
      p₁ (PB.U u v) (PB.X u v) = PB.P u v ∧ y₁ (PB.U u v) (PB.X u v) = PB.Y u v := by
    intro u v hv hXlt
    obtain ⟨hv', hF'⟩ := hFinv (PB.U u v, PB.X u v) hXlt
    have hpr := hUX_inj _ _ u v hv'.le hv (congrArg Prod.fst hF') (congrArg Prod.snd hF')
    rw [hp₁_def, hy₁_def, hpr.1, hpr.2]; exact ⟨rfl, rfl⟩
  -- Quadratic/cubic bounds on y₁, S, p₁ for |x'| ≤ ε_F / 2
  have hS_bounds : ∃ C_S > 0, ∀ u' x', |x'| ≤ ε_F / 2 →
      |y₁ u' x'| ≤ C_S * x' ^ 2 ∧ |S u' x'| ≤ C_S * |x'| ^ 3 ∧ |p₁ u' x'| ≤ C_S * |x'| := by
    let U_open : Set (ℝ × ℝ) := {p | |p.2| < ε_F}
    have hU_open : IsOpen U_open := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    set R := ε_F / 2
    have hR : 0 < R := by positivity
    have hR_lt : R < ε_F := half_lt_self hε_F
    have hsub : Set.univ ×ˢ Set.Icc (-R) R ⊆ U_open := fun p hp => by
      change |p.2| < ε_F; have := abs_le.mpr hp.2; linarith
    have hy_cdOn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => y₁ p.1 p.2) U_open :=
      fun p hp => (hy₁_cd p.1 p.2 hp).contDiffWithinAt
    have hp_cdOn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p₁ p.1 p.2) U_open :=
      fun p hp => (hp₁_cd p.1 p.2 hp).contDiffWithinAt
    have hdy_cdOn : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ => y₁ p.1 p.2)) U_open :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).mp hy_cdOn).2
    have hD2y_cont : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2)) p‖)
        (Set.univ ×ˢ Set.Icc (-R) R) :=
      (((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).mp hdy_cdOn).2.continuousOn.mono hsub).norm
    have hD2y_per : ∀ u' x', |x'| ≤ R →
        ‖fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2)) (u' + 1, x')‖ =
        ‖fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2)) (u', x')‖ := fun u' x' hx' => by
      have hdy_per : ∀ p : ℝ × ℝ, |p.2| < ε_F →
          fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) (p + (1, 0)) =
          fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) p := fun p hp => by
        have hev : (fun q : ℝ × ℝ => y₁ (q + (1, 0)).1 (q + (1, 0)).2) =ᶠ[𝓝 p]
            (fun q : ℝ × ℝ => y₁ q.1 q.2) := by
          filter_upwards [hU_open.mem_nhds hp] with q hq
          simpa [Prod.add_def] using hy₁_per q.1 q.2 hq
        rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := fun q : ℝ × ℝ => y₁ q.1 q.2) (1, 0) (x := p)]
        exact hev.fderiv_eq
      have hev2 : (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) (p + (1, 0))) =ᶠ[𝓝 (u', x')]
          fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) := by
        filter_upwards [hU_open.mem_nhds (show |x'| < ε_F by linarith)] with p hp
        exact hdy_per p hp
      have h3 : fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2)) ((u', x') + (1, 0)) =
          fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2)) (u', x') := by
        rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2)) (1, 0) (x := (u', x'))]
        exact hev2.fderiv_eq
      simpa [Prod.add_def] using congrArg norm h3
    have hDp_cont : ContinuousOn (fun p => ‖fderiv ℝ (fun q : ℝ × ℝ => p₁ q.1 q.2) p‖)
        (Set.univ ×ˢ Set.Icc (-R) R) :=
      (((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).mp hp_cdOn).2.continuousOn.mono hsub).norm
    have hDp_per : ∀ u' x', |x'| ≤ R →
        ‖fderiv ℝ (fun q : ℝ × ℝ => p₁ q.1 q.2) (u' + 1, x')‖ =
        ‖fderiv ℝ (fun q : ℝ × ℝ => p₁ q.1 q.2) (u', x')‖ := fun u' x' hx' => by
      have hev : (fun q : ℝ × ℝ => p₁ (q + (1, 0)).1 (q + (1, 0)).2) =ᶠ[𝓝 (u', x')]
          (fun q : ℝ × ℝ => p₁ q.1 q.2) := by
        filter_upwards [hU_open.mem_nhds (show |x'| < ε_F by linarith)] with q hq
        simpa [Prod.add_def] using hp₁_per q.1 q.2 hq
      have h3 : fderiv ℝ (fun q : ℝ × ℝ => p₁ q.1 q.2) ((u', x') + (1, 0)) =
          fderiv ℝ (fun q : ℝ × ℝ => p₁ q.1 q.2) (u', x') := by
        rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := fun q : ℝ × ℝ => p₁ q.1 q.2) (1, 0) (x := (u', x'))]
        exact hev.fderiv_eq
      simpa [Prod.add_def] using congrArg norm h3
    obtain ⟨M_y2, hMy2, hMy2_le⟩ := exists_periodic_strip_bound hR hD2y_cont hD2y_per
    obtain ⟨M_p1, hMp1, hMp1_le⟩ := exists_periodic_strip_bound hR hDp_cont hDp_per
    have hdy0 : ∀ u', fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) (u', 0) = 0 := by
      intro u'
      have h0 : |(0 : ℝ)| < ε_F := by simpa using hε_F
      have hY0 : HasFDerivAt (fun p : ℝ × ℝ => PB.Y p.1 p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (Finv (u', 0)) := by
        rw [hFinv_zero u']; exact PB.hY_fderiv0 u'
      have hcomp := hY0.comp (u', 0) ((hFinv_cd u' 0 h0).differentiableAt (by simp)).hasFDerivAt
      have hy₁_eq : (fun q : ℝ × ℝ => y₁ q.1 q.2) = (fun q : ℝ × ℝ => PB.Y q.1 q.2) ∘ Finv :=
        funext fun q => hy₁_def q.1 q.2
      rw [hy₁_eq]; simpa using hcomp.fderiv
    refine ⟨max M_y2 M_p1, by positivity, fun u' x' hx' => ?_⟩
    have hdy_le : ∀ u'' ξ, |ξ| ≤ R → ‖fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2) (u'', ξ)‖ ≤ M_y2 * |ξ| := by
      intro u'' ξ hξ
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fderiv ℝ (fun q : ℝ × ℝ => y₁ q.1 q.2)) (s := Set.univ ×ˢ Set.Icc (-R) R) (C := M_y2)
        (x := (u'', (0 : ℝ))) (y := (u'', ξ))
        (fun q hq => (hdy_cdOn.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds (hsub hq)))
        (fun q hq => (le_abs_self _).trans (hMy2_le q.1 q.2 (abs_le.mpr hq.2)))
        (convex_univ.prod (convex_Icc _ _))
        ⟨trivial, by linarith, by linarith⟩ ⟨trivial, abs_le.mp hξ⟩
      rw [hdy0 u'', sub_zero] at hmv
      have hd : ‖((u'', ξ) : ℝ × ℝ) - (u'', 0)‖ = |ξ| := by rw [Prod.norm_def]; simp
      rwa [hd] at hmv
    have hy_le : ∀ ξ, |ξ| ≤ R → |y₁ u' ξ| ≤ M_y2 * ξ ^ 2 := by
      intro ξ hξ
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun q : ℝ × ℝ => y₁ q.1 q.2) (s := Set.univ ×ˢ Set.Icc (-|ξ|) |ξ|) (C := M_y2 * |ξ|)
        (x := (u', (0 : ℝ))) (y := (u', ξ))
        (fun q hq => (hy_cdOn.differentiableOn (by simp)).differentiableAt
          (hU_open.mem_nhds (hsub ⟨trivial, abs_le.mp ((abs_le.mpr hq.2).trans hξ)⟩)))
        (fun q hq => (hdy_le q.1 q.2 ((abs_le.mpr hq.2).trans hξ)).trans
          (mul_le_mul_of_nonneg_left (abs_le.mpr hq.2) hMy2.le))
        (convex_univ.prod (convex_Icc _ _))
        ⟨trivial, by linarith [abs_nonneg ξ], abs_nonneg ξ⟩ ⟨trivial, neg_abs_le ξ, le_abs_self ξ⟩
      have hy0 : y₁ u' 0 = 0 := by rw [hy₁_def, hFinv_zero]; exact (PB.hzero u').2.2.2.2
      rw [hy0, sub_zero] at hmv
      have hd : ‖((u', ξ) : ℝ × ℝ) - (u', 0)‖ = |ξ| := by rw [Prod.norm_def]; simp
      rw [hd, Real.norm_eq_abs] at hmv
      have hsq : M_y2 * |ξ| * |ξ| = M_y2 * ξ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      rwa [hsq] at hmv
    have hp_le : |p₁ u' x'| ≤ M_p1 * |x'| := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun q : ℝ × ℝ => p₁ q.1 q.2) (s := Set.univ ×ˢ Set.Icc (-R) R) (C := M_p1)
        (x := (u', (0 : ℝ))) (y := (u', x'))
        (fun q hq => (hp_cdOn.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds (hsub hq)))
        (fun q hq => (le_abs_self _).trans (hMp1_le q.1 q.2 (abs_le.mpr hq.2)))
        (convex_univ.prod (convex_Icc _ _))
        ⟨trivial, by linarith, by linarith⟩ ⟨trivial, abs_le.mp hx'⟩
      have hp0 : p₁ u' 0 = 0 := by rw [hp₁_def, hFinv_zero]; exact (PB.hzero u').2.2.1
      rw [hp0, sub_zero] at hmv
      have hd : ‖((u', x') : ℝ × ℝ) - (u', 0)‖ = |x'| := by rw [Prod.norm_def]; simp
      simpa [hd, Real.norm_eq_abs] using hmv
    have hS_le : |S u' x'| ≤ M_y2 * |x'| ^ 3 := by
      simp only [S]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x')
        (f := fun ξ => y₁ u' ξ) (C := M_y2 * x' ^ 2) (fun ξ hξ => by
          have hmem := Set.uIoc_subset_uIcc hξ
          have hξle : |ξ| ≤ |x'| := by
            rcases le_or_gt 0 x' with h0 | h0
            · rw [Set.uIcc_of_le h0] at hmem
              rw [abs_of_nonneg hmem.1, abs_of_nonneg h0]; exact hmem.2
            · rw [Set.uIcc_of_ge h0.le] at hmem
              rw [abs_of_nonpos hmem.2, abs_of_neg h0]; linarith [hmem.1]
          rw [Real.norm_eq_abs]
          exact (hy_le ξ (hξle.trans hx')).trans
            (mul_le_mul_of_nonneg_left (by nlinarith [sq_abs ξ, sq_abs x', abs_nonneg ξ]) hMy2.le))
      rw [Real.norm_eq_abs, sub_zero] at hbd
      have hcub : M_y2 * x' ^ 2 * |x'| = M_y2 * |x'| ^ 3 := by rw [← sq_abs x']; ring
      rwa [hcub] at hbd
    refine ⟨(hy_le x' hx').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      hS_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hp_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
  exact ⟨⟨PB, δ_F, ε_F, hδ_F, hδ_F_le, hε_F, hUX_inj, hUX_det_pos,
    hUX_bounds, hX_bounds, S, p₁, y₁,
    hS_cd, hp₁_cd, hy₁_cd,
    fun u' x' hx' => ⟨hS_per u' x' hx', hp₁_per u' x' hx', hy₁_per u' x' hx'⟩,
    fun u' x' hx' => ⟨hS_sym u' x' hx', hp₁_sym u' x' hx', hy₁_sym u' x' hx'⟩,
    hS_fderiv, hS_match, hS_bounds⟩⟩

/- ## Section 5: Cutoff `S_t`, straightening `(U_t, X_t)`, and smoothed half-torus `G_A` -/

private structure SmoothedHalfData {γ : Circle → ℝ²} (C : CurveData γ) (φ : ℝ) where
  TD : SmoothTubeData C
  c_ang : ℝ
  hc_ang0 : 0 < c_ang
  hc_ang1 : c_ang ≤ 1 / 2
  hc_ang2 : 4 * c_ang < (Complex.exp (Complex.I * (φ : ℂ))).im
  ε₁ : ℝ
  ε₂ : ℝ
  δ₀ : ℝ
  δ₃ : ℝ
  δ₄ : ℝ
  hε₁ : 0 < ε₁
  hε₂_eq : ε₂ = 2 * ε₁
  hδ₀ : 0 < δ₀
  hδ₀_lt : 2 * δ₀ < δ₃
  hδ₃_lt : δ₃ < δ₄
  hδ₄_lt : δ₄ < 1 / 8
  hδ₄_le : δ₄ ≤ TD.δ_F
  hLδ₀_le : C.L * δ₀ ≤ ε₁ / 2
  hneck_Q : ∀ u τ, |τ| ≤ δ₀ →
    |(1 / 2) * C.κ u * C.L * (neckRad C.L δ₀ τ) ^ 2| < TD.PB.Q₀ / 2
  U_t : ℝ → ℝ → ℝ
  X_t : ℝ → ℝ → ℝ
  p_t : ℝ → ℝ → ℝ
  y_t : ℝ → ℝ → ℝ
  G_A : ℝ → ℝ → ℂ × ℂ
  hG_A_def : ∀ u v, G_A u v = C.tubeMap (U_t u v) (p_t (U_t u v) (X_t u v)) (X_t u v) (y_t (U_t u v) (X_t u v))
  hG_A_cd : ∀ u v, |v| < δ₄ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v)
  hG_A_per : ∀ u v, |v| < δ₄ → G_A (u + 1) v = G_A u v
  hG_A_sym : ∀ u v, |v| < δ₄ → G_A u (-v) = ((G_A u v).1, -(G_A u v).2)
  hG_A_inner : ∀ u v, |v| ≤ δ₀ → G_A u v = C.tubeMap u 0 (C.L * v) 0
  hG_A_outer : ∀ u v, δ₃ ≤ |v| → |v| < δ₄ →
    G_A u v = ((C.α (u + v) + C.α (u - v)) / 2, (C.α (u + v) - C.α (u - v)) / 2)
  hG_A_lag : ∀ u v, |v| < δ₄ →
    let du := fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (1, 0)
    let dv := fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (0, 1)
    (starRingEnd ℂ du.1 * dv.1 + starRingEnd ℂ du.2 * dv.2).im = 0
  hG_A_imm : ∀ u v, |v| < δ₄ →
    LinearIndependent ℝ ![fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (1, 0),
      fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (0, 1)]
  hUX_t_per : ∀ u v, |v| ≤ δ₃ → U_t (u + 1) v = U_t u v + 1 ∧ X_t (u + 1) v = X_t u v
  hUX_t_inj : ∀ u₁ v₁ u₂ v₂, |v₁| ≤ δ₃ → |v₂| ≤ δ₃ →
    U_t u₁ v₁ = U_t u₂ v₂ → X_t u₁ v₁ = X_t u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂
  hUX_t_outer : ∀ u v, |v| ≤ δ₃ → ε₂ ≤ |X_t u v| → U_t u v = TD.PB.U u v ∧ X_t u v = TD.PB.X u v
  hX_t_sign : ∀ u v, |v| ≤ δ₃ →
    (0 < v → 0 < X_t u v) ∧ (v < 0 → X_t u v < 0) ∧ (C.L / 2) * |v| ≤ |X_t u v|
  hG_A_Q : ∀ u v, |v| ≤ δ₃ →
    |p_t (U_t u v) (X_t u v) + (1 / 2) * C.κ (U_t u v) * C.L * (X_t u v ^ 2 + y_t (U_t u v) (X_t u v) ^ 2)| < TD.PB.Q₀ / 2
  hG_A_cone : ∀ u v, |v| ≤ δ₃ →
    |y_t (U_t u v) (X_t u v)| ≤ c_ang * |X_t u v| ∧
    (|X_t u v| ≤ ε₁ → y_t (U_t u v) (X_t u v) = 0 ∧ p_t (U_t u v) (X_t u v) = 0) ∧
    ‖(G_A u v).2‖ ≤ 6 * ε₂
  hchord_small : ∀ u v, |v| ≤ 1 / 4 → ‖(C.α (u + v) - C.α (u - v)) / 2‖ ≤ 6 * ε₂ →
    |v| < TD.δ_F ∧ |TD.PB.X u v| < TD.ε_F / 2 ∧
    |TD.PB.Y u v| ≤ c_ang * |TD.PB.X u v| ∧
    (δ₃ ≤ |v| → ε₂ ≤ |TD.PB.X u v|)

private structure SmoothedHalfCore {γ : Circle → ℝ²} (C : CurveData γ) (φ : ℝ) where
  TD : SmoothTubeData C
  c_ang : ℝ
  hc_ang0 : 0 < c_ang
  hc_ang1 : c_ang ≤ 1 / 2
  hc_ang2 : 4 * c_ang < (Complex.exp (Complex.I * (φ : ℂ))).im
  ε₁ : ℝ
  ε₂ : ℝ
  δ₀ : ℝ
  δ₃ : ℝ
  δ₄ : ℝ
  hε₁ : 0 < ε₁
  hε₂ : 0 < ε₂
  hε₂_eq : ε₂ = 2 * ε₁
  hδ₀ : 0 < δ₀
  hδ₀_lt : 2 * δ₀ < δ₃
  hδ₃_def : δ₃ = 2 * ε₂ / C.L
  hδ₃_lt : δ₃ < δ₄
  hδ₄_lt : δ₄ < 1 / 8
  hδ₄_le : δ₄ ≤ TD.δ_F
  hLδ₀_le : C.L * δ₀ ≤ ε₁ / 2
  hneck_Q : ∀ u τ, |τ| ≤ δ₀ →
    |(1 / 2) * C.κ u * C.L * (neckRad C.L δ₀ τ) ^ 2| < TD.PB.Q₀ / 2
  hX_t_le : ∀ u v, |v| ≤ δ₄ →
    |C.L * v + evenCutoff δ₀ (2 * δ₀) v * (TD.PB.X u v - C.L * v)| ≤ (3 * C.L / 2) * |v|
  hX_t_lt_εF : ∀ u v, |v| ≤ δ₄ →
    |C.L * v + evenCutoff δ₀ (2 * δ₀) v * (TD.PB.X u v - C.L * v)| < TD.ε_F / 2
  hX_t_sign : ∀ u v, |v| ≤ δ₃ →
    (0 < v → 0 < C.L * v + evenCutoff δ₀ (2 * δ₀) v * (TD.PB.X u v - C.L * v)) ∧
    (v < 0 → C.L * v + evenCutoff δ₀ (2 * δ₀) v * (TD.PB.X u v - C.L * v) < 0) ∧
    (C.L / 2) * |v| ≤ |C.L * v + evenCutoff δ₀ (2 * δ₀) v * (TD.PB.X u v - C.L * v)|
  hU_t_cd : ∀ u v, |v| < δ₄ →
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 + evenCutoff δ₀ (2 * δ₀) p.2 * (TD.PB.U p.1 p.2 - p.1)) (u, v)
  hX_t_cd : ∀ u v, |v| < δ₄ →
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => C.L * p.2 + evenCutoff δ₀ (2 * δ₀) p.2 * (TD.PB.X p.1 p.2 - C.L * p.2)) (u, v)
  hp_t_cd : ∀ u' x', |x'| < TD.ε_F →
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => evenCutoff ε₁ ε₂ p.2 * TD.p₁ p.1 p.2) (u', x')
  hy_t_cd : ∀ u' x', |x'| < TD.ε_F →
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (evenCutoff ε₁ ε₂) p.2 * TD.S p.1 p.2 + evenCutoff ε₁ ε₂ p.2 * TD.y₁ p.1 p.2) (u', x')
  hp_ty_t_bounds : ∀ u' x', |x'| < TD.ε_F / 2 → |x'| ≤ 3 * ε₂ →
    |deriv (evenCutoff ε₁ ε₂) x' * TD.S u' x' + evenCutoff ε₁ ε₂ x' * TD.y₁ u' x'| ≤ c_ang * |x'| ∧
    (|x'| ≤ ε₁ →
      deriv (evenCutoff ε₁ ε₂) x' * TD.S u' x' + evenCutoff ε₁ ε₂ x' * TD.y₁ u' x' = 0 ∧
      evenCutoff ε₁ ε₂ x' * TD.p₁ u' x' = 0) ∧
    |evenCutoff ε₁ ε₂ x' * TD.p₁ u' x' + (1 / 2) * C.κ u' * C.L *
      (x' ^ 2 + (deriv (evenCutoff ε₁ ε₂) x' * TD.S u' x' + evenCutoff ε₁ ε₂ x' * TD.y₁ u' x') ^ 2)| < TD.PB.Q₀ / 2
  hUX_t_inj : ∀ u₁ v₁ u₂ v₂, |v₁| ≤ δ₃ → |v₂| ≤ δ₃ →
    u₁ + evenCutoff δ₀ (2 * δ₀) v₁ * (TD.PB.U u₁ v₁ - u₁) =
      u₂ + evenCutoff δ₀ (2 * δ₀) v₂ * (TD.PB.U u₂ v₂ - u₂) →
    C.L * v₁ + evenCutoff δ₀ (2 * δ₀) v₁ * (TD.PB.X u₁ v₁ - C.L * v₁) =
      C.L * v₂ + evenCutoff δ₀ (2 * δ₀) v₂ * (TD.PB.X u₂ v₂ - C.L * v₂) →
    u₁ = u₂ ∧ v₁ = v₂
  hUX_t_det_pos : ∀ u v, |v| < δ₄ →
    C.L / 2 < fderiv ℝ (fun p : ℝ × ℝ => p.1 + evenCutoff δ₀ (2 * δ₀) p.2 * (TD.PB.U p.1 p.2 - p.1)) (u, v) (1, 0) *
        fderiv ℝ (fun p : ℝ × ℝ => C.L * p.2 + evenCutoff δ₀ (2 * δ₀) p.2 * (TD.PB.X p.1 p.2 - C.L * p.2)) (u, v) (0, 1) -
      fderiv ℝ (fun p : ℝ × ℝ => p.1 + evenCutoff δ₀ (2 * δ₀) p.2 * (TD.PB.U p.1 p.2 - p.1)) (u, v) (0, 1) *
        fderiv ℝ (fun p : ℝ × ℝ => C.L * p.2 + evenCutoff δ₀ (2 * δ₀) p.2 * (TD.PB.X p.1 p.2 - C.L * p.2)) (u, v) (1, 0)
  hchord_small : ∀ u v, |v| ≤ 1 / 4 → ‖(C.α (u + v) - C.α (u - v)) / 2‖ ≤ 6 * ε₂ →
    |v| < TD.δ_F ∧ |TD.PB.X u v| < TD.ε_F / 2 ∧
    |TD.PB.Y u v| ≤ c_ang * |TD.PB.X u v| ∧
    (δ₃ ≤ |v| → ε₂ ≤ |TD.PB.X u v|)

private structure SmoothedParams {γ : Circle → ℝ²} (C : CurveData γ) (φ : ℝ) where
  TD : SmoothTubeData C
  c_ang : ℝ
  hc_ang0 : 0 < c_ang
  hc_ang1 : c_ang ≤ 1 / 2
  hc_ang2 : 4 * c_ang < (Complex.exp (Complex.I * (φ : ℂ))).im
  K_UX : ℝ
  hK_UX : 0 < K_UX
  c_lin : ℝ
  hc_lin : 0 < c_lin
  hc_lin_1 : c_lin ≤ 1
  hc_lin_L : c_lin ≤ C.L
  hK_δF : K_UX * TD.δ_F ≤ c_lin / 4
  hUX_b : ∀ u v, |v| ≤ TD.δ_F →
    |TD.PB.U u v - u| ≤ K_UX * v ^ 2 ∧ |TD.PB.X u v - C.L * v| ≤ K_UX * v ^ 2 ∧
    ‖fderiv ℝ (fun p : ℝ × ℝ => (TD.PB.U p.1 p.2 - p.1, TD.PB.X p.1 p.2 - C.L * p.2)) (u, v)‖ ≤ K_UX * |v|
  C_S : ℝ
  hC_S : 0 < C_S
  hS_b : ∀ u' x', |x'| ≤ TD.ε_F / 2 →
    |TD.y₁ u' x'| ≤ C_S * x' ^ 2 ∧ |TD.S u' x'| ≤ C_S * |x'| ^ 3 ∧ |TD.p₁ u' x'| ≤ C_S * |x'|
  M_st : ℝ
  hM_st : 0 < M_st
  hst_b : ∀ x, |deriv Real.smoothTransition x| ≤ M_st
  M_κ : ℝ
  hM_κ : 0 < M_κ
  hκ_b : ∀ u, |C.κ u| ≤ M_κ
  ε₁ : ℝ
  ε₂ : ℝ
  δ₀ : ℝ
  δ₃ : ℝ
  δ₄ : ℝ
  hε₁ : 0 < ε₁
  hε₂ : 0 < ε₂
  hε₂_eq : ε₂ = 2 * ε₁
  hε₂_b3 : ε₂ ≤ c_ang / ((3 * M_st + 4) * C_S)
  hε₂_le1 : ε₂ ≤ 1
  hε₂_b4 : ε₂ ≤ TD.PB.Q₀ / (16 * (C_S + M_κ * C.L))
  hδ₀ : 0 < δ₀
  hδ₀_lt : 2 * δ₀ < δ₃
  hδ₃_def : δ₃ = 2 * ε₂ / C.L
  hδ₃_lt : δ₃ < δ₄
  hδ₄_le : δ₄ ≤ TD.δ_F
  hδ₄_le_εF : δ₄ ≤ TD.ε_F / (4 * C.L)
  hδ₄_lt : δ₄ < 1 / 8
  hLδ₀_le : C.L * δ₀ ≤ ε₁ / 2
  K_str : ℝ
  hK_str : 0 < K_str
  hK_str_def : K_str = (2 + 6 * M_st) * K_UX
  hδ₀_d3 : δ₀ ≤ c_lin / (8 * K_str)
  hδ₀_d4 : δ₀ ≤ C.L / (16 * K_str * (1 + C.L))
  hneck_Q : ∀ u τ, |τ| ≤ δ₀ →
    |(1 / 2) * C.κ u * C.L * (neckRad C.L δ₀ τ) ^ 2| < TD.PB.Q₀ / 2
  hchord_small : ∀ u v, |v| ≤ 1 / 4 → ‖(C.α (u + v) - C.α (u - v)) / 2‖ ≤ 6 * ε₂ →
    |v| < TD.δ_F ∧ |TD.PB.X u v| < TD.ε_F / 2 ∧
    |TD.PB.Y u v| ≤ c_ang * |TD.PB.X u v| ∧
    (δ₃ ≤ |v| → ε₂ ≤ |TD.PB.X u v|)

private lemma exists_smoothedParams {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi) :
    Nonempty (SmoothedParams C φ) := by
  obtain ⟨TD⟩ := C.exists_smoothTubeData
  set ζ := Complex.exp (Complex.I * (φ : ℂ))
  have hζim : 0 < ζ.im := by
    simp only [ζ, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi
  set c_ang := min (1 / 2 : ℝ) (ζ.im / 8)
  have hc_ang0 : 0 < c_ang := lt_min (by norm_num) (by positivity)
  have hc_ang1 : c_ang ≤ 1 / 2 := min_le_left _ _
  have hc_ang2 : 4 * c_ang < ζ.im := by
    have : c_ang ≤ ζ.im / 8 := min_le_right _ _
    linarith
  obtain ⟨K_UX, hK_UX, hK_δF, hUX_b⟩ := TD.hUX_bounds
  obtain ⟨C_S, hC_S, hS_b⟩ := TD.hS_bounds
  obtain ⟨M_st, hM_st, hst_b⟩ := exists_smoothTransition_deriv_bound
  obtain ⟨M_κ, hM_κ, hκ_b⟩ := exists_periodic_bound C.κ_smooth.continuous C.κ_per
  obtain ⟨c_ch, hc_ch, hch⟩ := C.exists_chord_arc_bound
  -- Choose ε₂ small enough for all constraints simultaneously!
  set b1 := TD.ε_F / 12
  set b2 := C.L * TD.δ_F / 8
  set b3 := c_ang / ((3 * M_st + 4) * C_S)
  set b4 := min (1 : ℝ) (TD.PB.Q₀ / (16 * (C_S + M_κ * C.L)))
  set b5 := c_ch * TD.δ_F / 16
  set b6 := c_ch * TD.ε_F / (48 * C.L)
  set b7 := c_ch * c_ang / (36 * C.L * C_S)
  set b8 := C.L / 64
  set ε₂ := min (min (min b1 b2) (min b3 b4)) (min (min b5 b6) (min b7 b8))
  have hε₂ : 0 < ε₂ := by
    have hb1 : 0 < b1 := by have := TD.hε_F; positivity
    have hb2 : 0 < b2 := by have := C.hL; have := TD.hδ_F; positivity
    have hb3 : 0 < b3 := by positivity
    have hb4 : 0 < b4 := lt_min one_pos (by have := TD.PB.hQ₀; have := C.hL; positivity)
    have hb5 : 0 < b5 := by have := TD.hδ_F; positivity
    have hb6 : 0 < b6 := by have := TD.hε_F; have := C.hL; positivity
    have hb7 : 0 < b7 := by have := C.hL; positivity
    have hb8 : 0 < b8 := by have := C.hL; positivity
    exact lt_min (lt_min (lt_min hb1 hb2) (lt_min hb3 hb4))
      (lt_min (lt_min hb5 hb6) (lt_min hb7 hb8))
  have hε₂_le_b1 : ε₂ ≤ b1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε₂_le_b2 : ε₂ ≤ b2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₂_le_b3 : ε₂ ≤ b3 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₂_le_b4 : ε₂ ≤ b4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hε₂_le_b5 : ε₂ ≤ b5 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε₂_le_b6 : ε₂ ≤ b6 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₂_le_b7 : ε₂ ≤ b7 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₂_le_b8 : ε₂ ≤ b8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  set ε₁ := ε₂ / 2
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂_eq : ε₂ = 2 * ε₁ := by simp only [ε₁]; ring
  set δ₃ := 2 * ε₂ / C.L
  have hδ₃ : 0 < δ₃ := div_pos (by positivity) C.hL
  have hδ₃_le_half : δ₃ ≤ TD.δ_F / 4 := by
    have : δ₃ ≤ 2 * b2 / C.L := div_le_div_of_nonneg_right (by linarith) C.hL.le
    have hsimp : 2 * b2 / C.L = TD.δ_F / 4 := by simp only [b2]; field_simp [C.hL.ne']; ring
    linarith
  set δ₄ := min (TD.δ_F / 2) (TD.ε_F / (4 * C.L))
  have hδ₄ : 0 < δ₄ := lt_min (by have := TD.hδ_F; positivity) (by have := TD.hε_F; have := C.hL; positivity)
  have hδ₃_lt : δ₃ < δ₄ := by
    apply lt_min
    · linarith [TD.hδ_F]
    · have h1 : 2 * ε₂ / C.L ≤ 2 * b1 / C.L := div_le_div_of_nonneg_right (by linarith) C.hL.le
      have h2 : 2 * b1 / C.L = TD.ε_F / (6 * C.L) := by simp only [b1]; field_simp [C.hL.ne']; ring
      have h3 : TD.ε_F / (6 * C.L) < TD.ε_F / (4 * C.L) := by
        rw [div_lt_div_iff₀ (by have := C.hL; positivity) (by have := C.hL; positivity)]
        nlinarith [TD.hε_F, C.hL]
      linarith
  have hδ₄_le : δ₄ ≤ TD.δ_F := (min_le_left _ _).trans (by linarith [TD.hδ_F])
  have hδ₄_lt : δ₄ < 1 / 8 := by
    have h1 : TD.δ_F ≤ TD.PB.δ₀ / 2 := TD.hδ_F_le
    have h2 : TD.PB.δ₀ < 1 / 8 := TD.PB.hδ₀_lt
    linarith [min_le_left (TD.δ_F / 2) (TD.ε_F / (4 * C.L))]
  -- Choose δ₀ for straightening (U_t, X_t) and neck radius
  set c_lin := min (1 : ℝ) C.L
  have hc_lin : 0 < c_lin := lt_min one_pos C.hL
  set K_str := (2 + 6 * M_st) * K_UX
  have hK_str : 0 < K_str := by positivity
  set d1 := δ₃ / 4
  set d2 := ε₁ / (6 * C.L)
  set d3 := c_lin / (8 * K_str)
  set d4 := C.L / (16 * K_str * (1 + C.L))
  set d5 := Real.sqrt (TD.PB.Q₀ / (4 * M_κ * C.L ^ 3))
  set δ₀ := min (min d1 d2) (min (min d3 d4) d5)
  have hδ₀ : 0 < δ₀ := by
    have hd1 : 0 < d1 := by positivity
    have hd2 : 0 < d2 := by have := C.hL; positivity
    have hd3 : 0 < d3 := by positivity
    have hd4 : 0 < d4 := by have := C.hL; positivity
    have hd5 : 0 < d5 := Real.sqrt_pos.mpr (by have := TD.PB.hQ₀; have := C.hL; positivity)
    exact lt_min (lt_min hd1 hd2) (lt_min (lt_min hd3 hd4) hd5)
  have hδ₀_le_d1 : δ₀ ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_le_d2 : δ₀ ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀_le_d3 : δ₀ ≤ d3 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ₀_le_d4 : δ₀ ≤ d4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ₀_le_d5 : δ₀ ≤ d5 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ₀_lt : 2 * δ₀ < δ₃ := by have : d1 = δ₃ / 4 := rfl; linarith
  have hLδ₀_le : C.L * δ₀ ≤ ε₁ / 2 := by
    have h1 : C.L * δ₀ ≤ C.L * d2 := mul_le_mul_of_nonneg_left hδ₀_le_d2 C.hL.le
    have h2 : C.L * d2 = ε₁ / 6 := by simp only [d2]; field_simp [C.hL.ne']
    linarith
  have hneck_Q : ∀ u τ, |τ| ≤ δ₀ →
      |(1 / 2) * C.κ u * C.L * (neckRad C.L δ₀ τ) ^ 2| < TD.PB.Q₀ / 2 := by
    intro u τ hτ
    have hr := neckRad_le C.hL hδ₀ hτ
    have hr0 := (neckRad_pos C.hL hδ₀ τ).le
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos C.hL, abs_of_nonneg (sq_nonneg (neckRad C.L δ₀ τ))]
    have hsq : (neckRad C.L δ₀ τ) ^ 2 ≤ (C.L * δ₀) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have h1 : (1 / 2) * |C.κ u| * C.L * (neckRad C.L δ₀ τ) ^ 2 ≤
        (1 / 2) * M_κ * C.L * (C.L * δ₀) ^ 2 := by
      have := C.hL
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hκ_b u) (by norm_num)) C.hL.le)
        hsq (sq_nonneg _) (by positivity)
    have hd5_sq : δ₀ ^ 2 ≤ TD.PB.Q₀ / (4 * M_κ * C.L ^ 3) := by
      have : δ₀ ^ 2 ≤ d5 ^ 2 := pow_le_pow_left₀ hδ₀.le hδ₀_le_d5 2
      rw [Real.sq_sqrt (by have := TD.PB.hQ₀; have := C.hL; positivity)] at this
      exact this
    have h2 : (1 / 2) * M_κ * C.L * (C.L * δ₀) ^ 2 = (1 / 2) * M_κ * C.L ^ 3 * δ₀ ^ 2 := by ring
    have h3 : (1 / 2) * M_κ * C.L ^ 3 * (TD.PB.Q₀ / (4 * M_κ * C.L ^ 3)) = TD.PB.Q₀ / 8 := by
      field_simp [hM_κ.ne', C.hL.ne']; ring
    have h4 : (1 / 2) * M_κ * C.L ^ 3 * δ₀ ^ 2 ≤ TD.PB.Q₀ / 8 := by
      have := mul_le_mul_of_nonneg_left hd5_sq (by have := C.hL; positivity : 0 ≤ (1 / 2) * M_κ * C.L ^ 3)
      linarith
    linarith [TD.PB.hQ₀]
  -- Chord-arc smallness property
  have hchord_small : ∀ u v, |v| ≤ 1 / 4 → ‖(C.α (u + v) - C.α (u - v)) / 2‖ ≤ 6 * ε₂ →
      |v| < TD.δ_F ∧ |TD.PB.X u v| < TD.ε_F / 2 ∧
      |TD.PB.Y u v| ≤ c_ang * |TD.PB.X u v| ∧
      (δ₃ ≤ |v| → ε₂ ≤ |TD.PB.X u v|) := by
    intro u v hv14 hnorm
    have h2v : |2 * v| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hch1 := hch (u - v) (2 * v) h2v
    have hadd : u - v + 2 * v = u + v := by ring
    rw [hadd] at hch1
    have hnorm2 : ‖C.α (u + v) - C.α (u - v)‖ ≤ 12 * ε₂ := by
      rw [norm_div, Complex.norm_ofNat] at hnorm; linarith
    have hv_le : |v| ≤ 6 * ε₂ / c_ch := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hch1
      rw [le_div_iff₀ hc_ch]; linarith
    have hv_lt_δF : |v| < TD.δ_F := by
      have h1 : 6 * ε₂ / c_ch ≤ 6 * b5 / c_ch := div_le_div_of_nonneg_right (by linarith) hc_ch.le
      have h2 : 6 * b5 / c_ch = (3 / 8) * TD.δ_F := by simp only [b5]; field_simp [hc_ch.ne']; ring
      linarith [TD.hδ_F]
    have hX_le : |TD.PB.X u v| ≤ 9 * C.L * ε₂ / c_ch := by
      have h1 := (TD.hX_bounds u v hv_lt_δF.le).2
      have h2 : (3 * C.L / 2) * (6 * ε₂ / c_ch) = 9 * C.L * ε₂ / c_ch := by ring
      have h3 := mul_le_mul_of_nonneg_left hv_le (by have := C.hL; positivity : 0 ≤ 3 * C.L / 2)
      linarith
    have hX_lt_εF : |TD.PB.X u v| < TD.ε_F / 2 := by
      have h1 : 9 * C.L * ε₂ / c_ch ≤ 9 * C.L * b6 / c_ch :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε₂_le_b6 (by have := C.hL; positivity)) hc_ch.le
      have h2 : 9 * C.L * b6 / c_ch = (3 / 16) * TD.ε_F := by
        simp only [b6]; field_simp [hc_ch.ne', C.hL.ne']; ring
      linarith [TD.hε_F]
    have hY_le : |TD.PB.Y u v| ≤ c_ang * |TD.PB.X u v| := by
      have hmt := TD.hS_match u v hv_lt_δF.le (hX_lt_εF.trans (by linarith [TD.hε_F]))
      rw [← hmt.2]
      have hyb := (hS_b (TD.PB.U u v) (TD.PB.X u v) hX_lt_εF.le).1
      have hsq : TD.PB.X u v ^ 2 = |TD.PB.X u v| * |TD.PB.X u v| := by rw [← sq, sq_abs]
      have hCX : C_S * |TD.PB.X u v| ≤ c_ang := by
        have h1 : C_S * (9 * C.L * ε₂ / c_ch) ≤ C_S * (9 * C.L * b7 / c_ch) := by
          have := C.hL; gcongr
        have h2 : C_S * (9 * C.L * b7 / c_ch) = c_ang / 4 := by
          simp only [b7]; field_simp [hc_ch.ne', C.hL.ne', hC_S.ne']; ring
        have h3 : C_S * |TD.PB.X u v| ≤ C_S * (9 * C.L * ε₂ / c_ch) :=
          mul_le_mul_of_nonneg_left hX_le hC_S.le
        linarith [h3, h1, h2, hc_ang0]
      calc |TD.y₁ (TD.PB.U u v) (TD.PB.X u v)| ≤ C_S * TD.PB.X u v ^ 2 := hyb
        _ = (C_S * |TD.PB.X u v|) * |TD.PB.X u v| := by rw [hsq]; ring
        _ ≤ c_ang * |TD.PB.X u v| := mul_le_mul_of_nonneg_right hCX (abs_nonneg _)
    refine ⟨hv_lt_δF, hX_lt_εF, hY_le, fun hv3 => ?_⟩
    have h1 := (TD.hX_bounds u v hv_lt_δF.le).1
    have h2 : (C.L / 2) * δ₃ = ε₂ := by simp only [δ₃]; field_simp [C.hL.ne']
    have h3 := mul_le_mul_of_nonneg_left hv3 (by have := C.hL; positivity : 0 ≤ C.L / 2)
    linarith
  exact ⟨⟨TD, c_ang, hc_ang0, hc_ang1, hc_ang2,
    K_UX, hK_UX, c_lin, hc_lin, min_le_left _ _, min_le_right _ _, hK_δF, hUX_b,
    C_S, hC_S, hS_b, M_st, hM_st, hst_b, M_κ, hM_κ, hκ_b,
    ε₁, ε₂, δ₀, δ₃, δ₄, hε₁, hε₂, hε₂_eq, hε₂_le_b3,
    hε₂_le_b4.trans (min_le_left _ _), hε₂_le_b4.trans (min_le_right _ _),
    hδ₀, hδ₀_lt, rfl, hδ₃_lt, hδ₄_le, min_le_right _ _, hδ₄_lt, hLδ₀_le,
    K_str, hK_str, rfl, hδ₀_le_d3, hδ₀_le_d4, hneck_Q, hchord_small⟩⟩

private lemma smoothed_py_bounds {φ : ℝ} (SP : SmoothedParams C φ) :
    ∀ u' x', |x'| < SP.TD.ε_F / 2 → |x'| ≤ 3 * SP.ε₂ →
      |deriv (evenCutoff SP.ε₁ SP.ε₂) x' * SP.TD.S u' x' + evenCutoff SP.ε₁ SP.ε₂ x' * SP.TD.y₁ u' x'| ≤ SP.c_ang * |x'| ∧
      (|x'| ≤ SP.ε₁ →
        deriv (evenCutoff SP.ε₁ SP.ε₂) x' * SP.TD.S u' x' + evenCutoff SP.ε₁ SP.ε₂ x' * SP.TD.y₁ u' x' = 0 ∧
        evenCutoff SP.ε₁ SP.ε₂ x' * SP.TD.p₁ u' x' = 0) ∧
      |evenCutoff SP.ε₁ SP.ε₂ x' * SP.TD.p₁ u' x' + (1 / 2) * C.κ u' * C.L *
        (x' ^ 2 + (deriv (evenCutoff SP.ε₁ SP.ε₂) x' * SP.TD.S u' x' + evenCutoff SP.ε₁ SP.ε₂ x' * SP.TD.y₁ u' x') ^ 2)| < SP.TD.PB.Q₀ / 2 := by
  obtain ⟨TD, c_ang, hc_ang0, hc_ang1, _hc_ang2,
    _K_UX, _hK_UX, _c_lin, _hc_lin, _hc_lin_1, _hc_lin_L, _hK_δF, _hUX_b,
    C_S, hC_S, hS_b, M_st, hM_st, hst_b, M_κ, _hM_κ, hκ_b,
    ε₁, ε₂, _δ₀, _δ₃, _δ₄, hε₁, hε₂, hε₂_eq, hε₂_b3, hε₂_le1, hε₂_b4,
    _hδ₀, _hδ₀_lt, _hδ₃_def, _hδ₃_lt, _hδ₄_le, _hδ₄_le_εF, _hδ₄_lt, _hLδ₀_le,
    _K_str, _hK_str, _hK_str_def, _hδ₀_d3, _hδ₀_d4, _hneck_Q, _hchord_small⟩ := SP
  let χ : ℝ → ℝ := evenCutoff ε₁ ε₂
  let p_t : ℝ → ℝ → ℝ := fun u' x' => χ x' * TD.p₁ u' x'
  let y_t : ℝ → ℝ → ℝ := fun u' x' => deriv χ x' * TD.S u' x' + χ x' * TD.y₁ u' x'
  -- Cone and Q bounds on (p_t, y_t) for |x'| ≤ 3 * ε₂ (and on |v| < δ₄)
  have hχ_deriv_le : ∀ x', |deriv χ x'| ≤ (8 / 3) * M_st / ε₂ := fun x' => by
    have h1 := deriv_evenCutoff_bound hε₁ (show ε₁ < ε₂ by linarith) hst_b x'
    have h2 : M_st * (2 * ε₂ / (ε₂ ^ 2 - ε₁ ^ 2)) = (8 / 3) * M_st / ε₂ := by
      rw [hε₂_eq]; field_simp [hε₁.ne']; ring
    linarith
  have hp_ty_t_bounds : ∀ u' x', |x'| < TD.ε_F / 2 → |x'| ≤ 3 * ε₂ →
      |y_t u' x'| ≤ c_ang * |x'| ∧
      (|x'| ≤ ε₁ → y_t u' x' = 0 ∧ p_t u' x' = 0) ∧
      |p_t u' x' + (1 / 2) * C.κ u' * C.L * (x' ^ 2 + y_t u' x' ^ 2)| < TD.PB.Q₀ / 2 := by
    intro u' x' hx'F hx'3
    obtain ⟨hyb, hSb, hpb⟩ := hS_b u' x' hx'F.le
    have hχ0 : 0 ≤ χ x' := evenCutoff_nonneg _ _ _
    have hχ1 : χ x' ≤ 1 := evenCutoff_le_one _ _ _
    have hy_t_le : |y_t u' x'| ≤ c_ang * |x'| := by
      by_cases hbig : ε₂ < |x'|
      · have hev : χ =ᶠ[𝓝 x'] fun _ => (1 : ℝ) := by
          filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hbig)] with t ht
          exact evenCutoff_eq_one hε₁ (by linarith) ht.le
        have hd0 : deriv χ x' = 0 := by simpa using hev.deriv_eq
        have hχval : χ x' = 1 := evenCutoff_eq_one hε₁ (by linarith) hbig.le
        simp only [y_t, hd0, zero_mul, zero_add, hχval, one_mul]
        have hsq : x' ^ 2 = |x'| * |x'| := by rw [← sq, sq_abs]
        have h3ε : C_S * (3 * ε₂) ≤ c_ang := by
          have h2 : (3 * M_st + 4) * C_S * ε₂ ≤ c_ang := by
            have := mul_le_mul_of_nonneg_left hε₂_b3 (by positivity : 0 ≤ (3 * M_st + 4) * C_S)
            have hsimp : (3 * M_st + 4) * C_S * (c_ang / ((3 * M_st + 4) * C_S)) = c_ang := by
              field_simp [(show (3 * M_st + 4) * C_S ≠ 0 by positivity)]
            linarith
          have h3 : (3 : ℝ) * (C_S * ε₂) ≤ (3 * M_st + 4) * (C_S * ε₂) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_pos hC_S hε₂).le
          linarith
        calc |TD.y₁ u' x'| ≤ C_S * x' ^ 2 := hyb
          _ = (C_S * |x'|) * |x'| := by rw [hsq]; ring
          _ ≤ (C_S * (3 * ε₂)) * |x'| := by gcongr
          _ ≤ c_ang * |x'| := mul_le_mul_of_nonneg_right h3ε (abs_nonneg _)
      · push Not at hbig
        have htri : |y_t u' x'| ≤ |deriv χ x'| * |TD.S u' x'| + |χ x'| * |TD.y₁ u' x'| := by
          calc |y_t u' x'| ≤ |deriv χ x' * TD.S u' x'| + |χ x' * TD.y₁ u' x'| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
        have ht1 : |deriv χ x'| * |TD.S u' x'| ≤ (8 / 3) * M_st * C_S * ε₂ * |x'| := by
          have h1 : |deriv χ x'| * |TD.S u' x'| ≤ ((8 / 3) * M_st / ε₂) * (C_S * |x'| ^ 3) :=
            mul_le_mul (hχ_deriv_le x') hSb (abs_nonneg _) (by positivity)
          have h2 : |x'| ^ 3 ≤ ε₂ ^ 2 * |x'| := by
            have hsq' : |x'| ^ 2 ≤ ε₂ ^ 2 := pow_le_pow_left₀ (abs_nonneg x') hbig 2
            calc |x'| ^ 3 = |x'| ^ 2 * |x'| := by ring
              _ ≤ ε₂ ^ 2 * |x'| := mul_le_mul_of_nonneg_right hsq' (abs_nonneg _)
          have h3 : ((8 / 3) * M_st / ε₂) * (C_S * (ε₂ ^ 2 * |x'|)) = (8 / 3) * M_st * C_S * ε₂ * |x'| := by
            field_simp [hε₂.ne']
          have h4 : ((8 / 3) * M_st / ε₂) * (C_S * |x'| ^ 3) ≤
              ((8 / 3) * M_st / ε₂) * (C_S * (ε₂ ^ 2 * |x'|)) := by gcongr
          linarith
        have ht2 : |χ x'| * |TD.y₁ u' x'| ≤ C_S * ε₂ * |x'| := by
          rw [abs_of_nonneg hχ0]
          have hsq : x' ^ 2 = |x'| * |x'| := by rw [← sq, sq_abs]
          calc χ x' * |TD.y₁ u' x'| ≤ 1 * (C_S * x' ^ 2) := mul_le_mul hχ1 hyb (abs_nonneg _) zero_le_one
            _ = (C_S * |x'|) * |x'| := by rw [one_mul, hsq]; ring
            _ ≤ (C_S * ε₂) * |x'| := by gcongr
        have hcoef : ((8 / 3) * M_st + 1) * C_S * ε₂ ≤ c_ang := by
          have h1 := mul_le_mul_of_nonneg_left hε₂_b3 (by positivity : 0 ≤ (3 * M_st + 4) * C_S)
          have hsimp : (3 * M_st + 4) * C_S * (c_ang / ((3 * M_st + 4) * C_S)) = c_ang := by
            field_simp [(show (3 * M_st + 4) * C_S ≠ 0 by positivity)]
          have h2 : ((8 / 3) * M_st + 1) * (C_S * ε₂) ≤ (3 * M_st + 4) * (C_S * ε₂) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_pos hC_S hε₂).le
          linarith
        calc |y_t u' x'| ≤ (8 / 3) * M_st * C_S * ε₂ * |x'| + C_S * ε₂ * |x'| := by linarith
          _ = (((8 / 3) * M_st + 1) * C_S * ε₂) * |x'| := by ring
          _ ≤ c_ang * |x'| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    have hflat : |x'| ≤ ε₁ → y_t u' x' = 0 ∧ p_t u' x' = 0 := by
      intro hx'1
      have hχz : χ x' = 0 := evenCutoff_eq_zero hε₁ (by linarith) hx'1
      have hdχz : deriv χ x' = 0 := by
        have hcomp : HasDerivAt χ
            (deriv Real.smoothTransition ((x' ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)) *
              (2 * x' / (ε₂ ^ 2 - ε₁ ^ 2))) x' := by
          have hg : HasDerivAt (fun t : ℝ => (t ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))
              (2 * x' / (ε₂ ^ 2 - ε₁ ^ 2)) x' := by
            simpa using (((hasDerivAt_pow 2 x').sub_const (ε₁ ^ 2)).div_const (ε₂ ^ 2 - ε₁ ^ 2))
          have hf : HasDerivAt Real.smoothTransition
              (deriv Real.smoothTransition ((x' ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)))
              ((x' ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)) :=
            ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
          exact hf.comp x' hg
        rw [hcomp.deriv]
        have hle0 : (x' ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2) ≤ 0 := by
          have hd : 0 < ε₂ ^ 2 - ε₁ ^ 2 := by
            rw [hε₂_eq]
            have : 0 < ε₁ ^ 2 := sq_pos_of_pos hε₁
            linarith [show (2 * ε₁) ^ 2 - ε₁ ^ 2 = 3 * ε₁ ^ 2 by ring]
          have hn : x' ^ 2 - ε₁ ^ 2 ≤ 0 := by
            have : x' ^ 2 ≤ ε₁ ^ 2 := by rw [← sq_abs x']; exact pow_le_pow_left₀ (abs_nonneg x') hx'1 2
            linarith
          exact div_nonpos_of_nonpos_of_nonneg hn hd.le
        have hdst0 : deriv Real.smoothTransition ((x' ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)) = 0 := by
          rcases lt_or_eq_of_le hle0 with hlt | heq0
          · have hev : Real.smoothTransition =ᶠ[𝓝 ((x' ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))] fun _ => (0 : ℝ) := by
              filter_upwards [gt_mem_nhds hlt] with s hs
              exact Real.smoothTransition.zero_of_nonpos hs.le
            simpa using hev.deriv_eq
          · rw [heq0]
            -- At 0: smoothTransition is 0 on (-∞, 0] and differentiable at 0, so deriv at 0 = 0!
            have hd0 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (0 : ℝ)).hasDerivAt
            have hleft : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0) 0 := by
              have heqOn : Set.EqOn Real.smoothTransition (fun _ => 0) (Set.Iic 0) :=
                fun s hs => Real.smoothTransition.zero_of_nonpos hs
              exact (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr heqOn
                Real.smoothTransition.zero
            exact (uniqueDiffWithinAt_Iic 0).eq_deriv _ hd0.hasDerivWithinAt hleft
        rw [hdst0, zero_mul]
      simp [y_t, p_t, hχz, hdχz]
    have hQ_lt : |p_t u' x' + (1 / 2) * C.κ u' * C.L * (x' ^ 2 + y_t u' x' ^ 2)| < TD.PB.Q₀ / 2 := by
      have hp_t_le : |p_t u' x'| ≤ C_S * (3 * ε₂) := by
        simp only [p_t, abs_mul, abs_of_nonneg hχ0]
        calc χ x' * |TD.p₁ u' x'| ≤ 1 * (C_S * |x'|) := mul_le_mul hχ1 hpb (abs_nonneg _) zero_le_one
          _ ≤ C_S * (3 * ε₂) := by rw [one_mul]; gcongr
      have hxy_le : x' ^ 2 + y_t u' x' ^ 2 ≤ 12 * ε₂ := by
        have hsq1 : x' ^ 2 ≤ 9 * ε₂ ^ 2 := by
          have : x' ^ 2 ≤ (3 * ε₂) ^ 2 := by rw [← sq_abs x']; exact pow_le_pow_left₀ (abs_nonneg x') hx'3 2
          linarith [show (3 * ε₂) ^ 2 = 9 * ε₂ ^ 2 by ring]
        have hsq2 : y_t u' x' ^ 2 ≤ (1 / 4) * x' ^ 2 := by
          have h1 : |y_t u' x'| ≤ (1 / 2) * |x'| := hy_t_le.trans (mul_le_mul_of_nonneg_right hc_ang1 (abs_nonneg _))
          have h2 : |y_t u' x'| ^ 2 ≤ ((1 / 2) * |x'|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          linarith [show ((1 / 2) * |x'|) ^ 2 = (1 / 4) * x' ^ 2 by rw [mul_pow, sq_abs]; ring]
        have hε2_sq : ε₂ ^ 2 ≤ ε₂ := by
          have := mul_le_mul_of_nonneg_left hε₂_le1 hε₂.le
          linarith [show ε₂ * ε₂ = ε₂ ^ 2 by ring]
        linarith
      have htri : |p_t u' x' + (1 / 2) * C.κ u' * C.L * (x' ^ 2 + y_t u' x' ^ 2)| ≤
          |p_t u' x'| + (1 / 2) * |C.κ u'| * C.L * (x' ^ 2 + y_t u' x' ^ 2) := by
        calc _ ≤ |p_t u' x'| + |(1 / 2) * C.κ u' * C.L * (x' ^ 2 + y_t u' x' ^ 2)| := abs_add_le _ _
          _ = _ := by
              congr 1
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_pos C.hL, abs_of_nonneg (add_nonneg (sq_nonneg x') (sq_nonneg (y_t u' x')))]
      have hb4_le : ε₂ ≤ TD.PB.Q₀ / (16 * (C_S + M_κ * C.L)) := hε₂_b4
      have hprod : 6 * (C_S + M_κ * C.L) * ε₂ ≤ (6 / 16) * TD.PB.Q₀ := by
        have h1 := mul_le_mul_of_nonneg_left hb4_le (by have := C.hL; positivity : 0 ≤ 6 * (C_S + M_κ * C.L))
        have h2 : 6 * (C_S + M_κ * C.L) * (TD.PB.Q₀ / (16 * (C_S + M_κ * C.L))) = (6 / 16) * TD.PB.Q₀ := by
          field_simp [(show C_S + M_κ * C.L ≠ 0 by have := C.hL; positivity)]
        linarith
      have hterm2 : (1 / 2) * |C.κ u'| * C.L * (x' ^ 2 + y_t u' x' ^ 2) ≤ 6 * M_κ * C.L * ε₂ := by
        have h1 : (1 / 2) * |C.κ u'| * C.L * (x' ^ 2 + y_t u' x' ^ 2) ≤
            (1 / 2) * M_κ * C.L * (12 * ε₂) := by have := C.hL; gcongr; exact hκ_b u'
        linarith
      have hsum : C_S * (3 * ε₂) + 6 * M_κ * C.L * ε₂ ≤ 6 * (C_S + M_κ * C.L) * ε₂ := by
        have hpos : 0 ≤ C_S * ε₂ := mul_nonneg hC_S.le hε₂.le
        linarith [show 6 * (C_S + M_κ * C.L) * ε₂ = 6 * (C_S * ε₂) + 6 * M_κ * C.L * ε₂ by ring,
          show C_S * (3 * ε₂) = 3 * (C_S * ε₂) by ring]
      linarith [htri, hp_t_le, hterm2, hsum, hprod, TD.PB.hQ₀]
    exact ⟨hy_t_le, hflat, hQ_lt⟩
  exact hp_ty_t_bounds

private lemma exists_smoothedHalfCore {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi) :
    Nonempty (SmoothedHalfCore C φ) := by
  obtain ⟨SP⟩ := C.exists_smoothedParams hφ0 hφpi
  have hp_ty_t_bounds := C.smoothed_py_bounds SP
  rcases SP with ⟨TD, c_ang, hc_ang0, hc_ang1, hc_ang2,
    K_UX, hK_UX, c_lin, hc_lin, hc_lin_1, hc_lin_L, hK_δF, hUX_b,
    _C_S, _hC_S, _hS_b, M_st, hM_st, hst_b, _M_κ, _hM_κ, _hκ_b,
    ε₁, ε₂, δ₀, δ₃, δ₄, hε₁, hε₂, hε₂_eq, _hε₂_b3, _hε₂_le1, _hε₂_b4,
    hδ₀, hδ₀_lt, hδ₃_def, hδ₃_lt, hδ₄_le, hδ₄_le_εF, hδ₄_lt, hLδ₀_le,
    K_str, hK_str, hK_str_def, hδ₀_d3, hδ₀_d4, hneck_Q, hchord_small⟩
  -- Define cutoff χ, straightening ρ, U_t, X_t, p_t, y_t, G_A
  let χ : ℝ → ℝ := evenCutoff ε₁ ε₂
  let ρ : ℝ → ℝ := evenCutoff δ₀ (2 * δ₀)
  let U_t : ℝ → ℝ → ℝ := fun u v => u + ρ v * (TD.PB.U u v - u)
  let X_t : ℝ → ℝ → ℝ := fun u v => C.L * v + ρ v * (TD.PB.X u v - C.L * v)
  let p_t : ℝ → ℝ → ℝ := fun u' x' => χ x' * TD.p₁ u' x'
  let y_t : ℝ → ℝ → ℝ := fun u' x' => deriv χ x' * TD.S u' x' + χ x' * TD.y₁ u' x'
  let G_A : ℝ → ℝ → ℂ × ℂ := fun u v => C.tubeMap (U_t u v) (p_t (U_t u v) (X_t u v)) (X_t u v) (y_t (U_t u v) (X_t u v))
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_evenCutoff ε₁ ε₂
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_evenCutoff δ₀ (2 * δ₀)
  have hX_t_le : ∀ u v, |v| ≤ δ₄ → |X_t u v| ≤ (3 * C.L / 2) * |v| := by
    intro u v hv
    have hX := TD.hX_bounds u v (hv.trans hδ₄_le)
    have hρ0 : 0 ≤ ρ v := evenCutoff_nonneg _ _ _
    have hρ1 : ρ v ≤ 1 := evenCutoff_le_one _ _ _
    have hconv : X_t u v = (1 - ρ v) * (C.L * v) + ρ v * TD.PB.X u v := by simp only [X_t]; ring
    rw [hconv]
    calc |(1 - ρ v) * (C.L * v) + ρ v * TD.PB.X u v|
        ≤ |(1 - ρ v) * (C.L * v)| + |ρ v * TD.PB.X u v| := abs_add_le _ _
      _ = (1 - ρ v) * (C.L * |v|) + ρ v * |TD.PB.X u v| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos C.hL, abs_of_nonneg hρ0]
      _ ≤ (1 - ρ v) * ((3 * C.L / 2) * |v|) + ρ v * ((3 * C.L / 2) * |v|) := by
          gcongr
          · nlinarith [C.hL, abs_nonneg v]
          · exact hX.2
      _ = (3 * C.L / 2) * |v| := by ring
  have hX_t_lt_εF : ∀ u v, |v| ≤ δ₄ → |X_t u v| < TD.ε_F / 2 := by
    intro u v hv
    have h1 := hX_t_le u v hv
    have h2 : δ₄ ≤ TD.ε_F / (4 * C.L) := hδ₄_le_εF
    have h3 : (3 * C.L / 2) * |v| ≤ (3 * C.L / 2) * (TD.ε_F / (4 * C.L)) :=
      mul_le_mul_of_nonneg_left (hv.trans h2) (by have := C.hL; positivity)
    have h4 : (3 * C.L / 2) * (TD.ε_F / (4 * C.L)) = 3 * TD.ε_F / 8 := by
      field_simp [C.hL.ne']; ring
    linarith [TD.hε_F]
  have hX_t_sign : ∀ u v, |v| ≤ δ₃ →
      (0 < v → 0 < X_t u v) ∧ (v < 0 → X_t u v < 0) ∧ (C.L / 2) * |v| ≤ |X_t u v| := by
    intro u v hv
    have hρ0 : 0 ≤ ρ v := evenCutoff_nonneg _ _ _
    have hρ1 : ρ v ≤ 1 := evenCutoff_le_one _ _ _
    have hv_F : |v| ≤ TD.δ_F := hv.trans (hδ₃_lt.le.trans hδ₄_le)
    have hXerr := (hUX_b u v hv_F).2.1
    have hKv : K_UX * |v| ≤ C.L / 4 := by
      have h1 : K_UX * |v| ≤ K_UX * TD.δ_F := mul_le_mul_of_nonneg_left hv_F hK_UX.le
      exact h1.trans (hK_δF.trans (div_le_div_of_nonneg_right hc_lin_L (by norm_num)))
    have herr : |X_t u v - C.L * v| ≤ (C.L / 4) * |v| := by
      have h1 : |X_t u v - C.L * v| ≤ |TD.PB.X u v - C.L * v| := by
        simp only [X_t, add_sub_cancel_left, abs_mul, abs_of_nonneg hρ0]
        exact mul_le_of_le_one_left (abs_nonneg _) hρ1
      have hsq : v ^ 2 = |v| * |v| := by rw [← sq, sq_abs]
      calc |X_t u v - C.L * v| ≤ K_UX * v ^ 2 := h1.trans hXerr
        _ = (K_UX * |v|) * |v| := by rw [hsq]; ring
        _ ≤ (C.L / 4) * |v| := mul_le_mul_of_nonneg_right hKv (abs_nonneg _)
    have htri : |C.L * v| - |X_t u v - C.L * v| ≤ |X_t u v| := by
      have := abs_sub_abs_le_abs_sub (C.L * v) (X_t u v)
      rw [abs_sub_comm] at this; linarith
    rw [abs_mul, abs_of_pos C.hL] at htri
    have hCv : 0 ≤ C.L * |v| := mul_nonneg C.hL.le (abs_nonneg v)
    refine ⟨fun hvpos => ?_, fun hvneg => ?_, ?_⟩
    · rw [abs_of_pos hvpos] at herr
      have h1 := (abs_le.mp herr).1
      have h2 : 0 < C.L * v := mul_pos C.hL hvpos
      linarith [show (C.L / 4) * v = (1 / 4) * (C.L * v) by ring]
    · rw [abs_of_neg hvneg] at herr
      have h1 := (abs_le.mp herr).2
      have h2 : 0 < C.L * (-v) := mul_pos C.hL (neg_pos.mpr hvneg)
      linarith [show (C.L / 4) * (-v) = (1 / 4) * (C.L * (-v)) by ring]
    · linarith [htri, herr, hCv,
        show (C.L / 2) * |v| = (1 / 2) * (C.L * |v|) by ring,
        show (C.L / 4) * |v| = (1 / 4) * (C.L * |v|) by ring]
  -- Smoothness & derivatives of (U_t, X_t) and (p_t, y_t)
  have hU_t_cd : ∀ u v, |v| < δ₄ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) := by
    intro u v hv
    have hv0 : |v| < TD.PB.δ₀ := by linarith [TD.hδ_F_le, hδ₄_le, TD.PB.hδ₀]
    exact contDiffAt_fst.add ((hρ_cd.contDiffAt.comp (u, v) contDiffAt_snd).mul
      ((TD.PB.hU_cd u v hv0).sub contDiffAt_fst))
  have hX_t_cd : ∀ u v, |v| < δ₄ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) := by
    intro u v hv
    have hv0 : |v| < TD.PB.δ₀ := by linarith [TD.hδ_F_le, hδ₄_le, TD.PB.hδ₀]
    exact (contDiffAt_const.mul contDiffAt_snd).add
      ((hρ_cd.contDiffAt.comp (u, v) contDiffAt_snd).mul
        ((TD.PB.hX_cd u v hv0).sub (contDiffAt_const.mul contDiffAt_snd)))
  have hp_t_cd : ∀ u' x', |x'| < TD.ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p_t p.1 p.2) (u', x') :=
    fun u' x' hx' => (hχ_cd.contDiffAt.comp (u', x') contDiffAt_snd).mul (TD.hp₁_cd u' x' hx')
  have hy_t_cd : ∀ u' x', |x'| < TD.ε_F → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => y_t p.1 p.2) (u', x') := by
    intro u' x' hx'
    have hdχ : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_cd).2
    exact ((hdχ.contDiffAt.comp (u', x') contDiffAt_snd).mul (TD.hS_cd u' x' hx')).add
      ((hχ_cd.contDiffAt.comp (u', x') contDiffAt_snd).mul (TD.hy₁_cd u' x' hx'))
  -- Derivative bound on straightening remainder R_t(u, v) = (U_t u v - u, X_t u v - L * v) on |v| ≤ δ₄
  let R_t : ℝ × ℝ → ℝ × ℝ := fun p => (U_t p.1 p.2 - p.1, X_t p.1 p.2 - C.L * p.2)
  have hDR_t_small_inner : ∀ u v, |v| ≤ 2 * δ₀ →
      ‖fderiv ℝ R_t (u, v)‖ ≤ min (c_lin / 4) (C.L / (8 * (1 + C.L))) := by
    intro u v hbig
    have hvF : |v| ≤ TD.δ_F := hbig.trans (hδ₀_lt.le.trans (hδ₃_lt.le.trans hδ₄_le))
    have hv0 : |v| < TD.PB.δ₀ := by linarith [TD.hδ_F_le, TD.PB.hδ₀]
    let R0 : ℝ × ℝ → ℝ × ℝ := fun p => (TD.PB.U p.1 p.2 - p.1, TD.PB.X p.1 p.2 - C.L * p.2)
    have hR0_diff : DifferentiableAt ℝ R0 (u, v) :=
      ((TD.PB.hU_cd u v hv0).sub contDiffAt_fst).prodMk
        ((TD.PB.hX_cd u v hv0).sub (contDiffAt_const.mul contDiffAt_snd)) |>.differentiableAt (by simp)
    have hR_t_eq : R_t = fun p => (ρ p.2) • R0 p := by ext p <;> simp [R_t, R0, U_t, X_t]
    have hfd : fderiv ℝ R_t (u, v) =
        (ρ v) • fderiv ℝ R0 (u, v) +
        ((deriv ρ v) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R0 (u, v)) := by
      rw [hR_t_eq]
      have hρ' : HasFDerivAt (fun p : ℝ × ℝ => ρ p.2)
          ((deriv ρ v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
        change HasFDerivAt (ρ ∘ Prod.snd) _ (u, v)
        exact hasFDerivAt_congr_clm
          (((hρ_cd.differentiable (by simp) v).hasDerivAt.hasFDerivAt).comp (u, v)
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
          fun ⟨a, b⟩ => by simp [smul_eq_mul]; ring
      have hsm := hρ'.smul hR0_diff.hasFDerivAt
      exact (hasFDerivAt_congr_fun hsm (g := fun p => ρ p.2 • R0 p) fun _ => rfl).fderiv
    rw [hfd]
    have hρ0 : 0 ≤ ρ v := evenCutoff_nonneg _ _ _
    have hρ1 : ρ v ≤ 1 := evenCutoff_le_one _ _ _
    have hdρ : |deriv ρ v| ≤ (4 / 3) * M_st / δ₀ := by
      have h1 := deriv_evenCutoff_bound hδ₀ (by linarith : δ₀ < 2 * δ₀) hst_b v
      have h2 : M_st * (2 * (2 * δ₀) / ((2 * δ₀) ^ 2 - δ₀ ^ 2)) = (4 / 3) * M_st / δ₀ := by
        field_simp [hδ₀.ne']; ring
      linarith
    have hR0_le : ‖R0 (u, v)‖ ≤ K_UX * (2 * δ₀) ^ 2 := by
      rw [Prod.norm_def]
      have hb := hUX_b u v hvF
      have hsq : v ^ 2 ≤ (2 * δ₀) ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hbig 2
      exact max_le (hb.1.trans (mul_le_mul_of_nonneg_left hsq hK_UX.le))
        (hb.2.1.trans (mul_le_mul_of_nonneg_left hsq hK_UX.le))
    have hDR0_le : ‖fderiv ℝ R0 (u, v)‖ ≤ K_UX * (2 * δ₀) :=
      (hUX_b u v hvF).2.2.trans (mul_le_mul_of_nonneg_left hbig hK_UX.le)
    have hterm1 : ‖(ρ v) • fderiv ℝ R0 (u, v)‖ ≤ 2 * K_UX * δ₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
      calc ρ v * ‖fderiv ℝ R0 (u, v)‖ ≤ 1 * (K_UX * (2 * δ₀)) :=
            mul_le_mul hρ1 hDR0_le (norm_nonneg _) zero_le_one
        _ = 2 * K_UX * δ₀ := by ring
    have hterm2 : ‖((deriv ρ v) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R0 (u, v))‖ ≤
        6 * M_st * K_UX * δ₀ := by
      have h1 : ‖((deriv ρ v) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R0 (u, v))‖ ≤
          |deriv ρ v| * ‖R0 (u, v)‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro w
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
          ContinuousLinearMap.coe_snd', smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
        have hw2 : |w.2| ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        calc |deriv ρ v| * |w.2| * ‖R0 (u, v)‖
            ≤ |deriv ρ v| * ‖w‖ * ‖R0 (u, v)‖ := by gcongr
          _ = |deriv ρ v| * ‖R0 (u, v)‖ * ‖w‖ := by ring
      have h3 : ((4 / 3) * M_st / δ₀) * (K_UX * (2 * δ₀) ^ 2) = (16 / 3) * M_st * K_UX * δ₀ := by
        field_simp [hδ₀.ne']; ring
      have h4 : |deriv ρ v| * ‖R0 (u, v)‖ ≤ (16 / 3) * M_st * K_UX * δ₀ := by
        calc |deriv ρ v| * ‖R0 (u, v)‖ ≤ ((4 / 3) * M_st / δ₀) * (K_UX * (2 * δ₀) ^ 2) :=
              mul_le_mul hdρ hR0_le (norm_nonneg _) (by positivity)
          _ = (16 / 3) * M_st * K_UX * δ₀ := h3
      have h5 : (16 / 3 : ℝ) * (M_st * K_UX * δ₀) ≤ 6 * (M_st * K_UX * δ₀) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have htot : ‖(ρ v) • fderiv ℝ R0 (u, v) +
        ((deriv ρ v) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R0 (u, v))‖ ≤ K_str * δ₀ := by
      have htri := norm_add_le ((ρ v) • fderiv ℝ R0 (u, v))
        (((deriv ρ v) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R0 (u, v)))
      have : 2 * K_UX * δ₀ + 6 * M_st * K_UX * δ₀ = K_str * δ₀ := by rw [hK_str_def]; ring
      linarith
    apply htot.trans
    apply le_min
    · have h1 := mul_le_mul_of_nonneg_left hδ₀_d3 hK_str.le
      have h2 : K_str * (c_lin / (8 * K_str)) = c_lin / 8 := by field_simp [hK_str.ne']
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hδ₀_d4 hK_str.le
      have h2 : K_str * (C.L / (16 * K_str * (1 + C.L))) = C.L / (16 * (1 + C.L)) := by
        field_simp [hK_str.ne', (show 1 + C.L ≠ 0 by have := C.hL; positivity)]
      exact h1.trans (h2.le.trans (div_le_div_of_nonneg_left C.hL.le
        (by have := C.hL; positivity) (by linarith [C.hL])))
  have hDR_t_le_clin : ∀ u v, |v| ≤ δ₃ → ‖fderiv ℝ R_t (u, v)‖ ≤ c_lin / 4 := by
    intro u v hv
    by_cases hbig : 2 * δ₀ < |v|
    · let R0 : ℝ × ℝ → ℝ × ℝ := fun p => (TD.PB.U p.1 p.2 - p.1, TD.PB.X p.1 p.2 - C.L * p.2)
      have hev : R_t =ᶠ[𝓝 (u, v)] R0 := by
        filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hbig)] with p hp
        have h1 : ρ p.2 = 1 := evenCutoff_eq_one hδ₀ (by linarith) hp.le
        ext <;> simp [R_t, R0, U_t, X_t, h1]
      rw [hev.fderiv_eq]
      have hvF : |v| ≤ TD.δ_F := hv.trans (hδ₃_lt.le.trans hδ₄_le)
      exact ((hUX_b u v hvF).2.2).trans ((mul_le_mul_of_nonneg_left hvF hK_UX.le).trans hK_δF)
    · push Not at hbig
      exact (hDR_t_small_inner u v hbig).trans (min_le_left _ _)
  have hUX_t_inj : ∀ u₁ v₁ u₂ v₂, |v₁| ≤ δ₃ → |v₂| ≤ δ₃ →
      U_t u₁ v₁ = U_t u₂ v₂ → X_t u₁ v₁ = X_t u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ hv₁ hv₂ hUeq hXeq
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := R_t) (s := Set.univ ×ˢ Set.Icc (-δ₃) δ₃) (C := c_lin / 4)
      (x := (u₂, v₂)) (y := (u₁, v₁))
      (fun x hx => (((hU_t_cd x.1 x.2 (by have := abs_le.mpr hx.2; linarith)).sub contDiffAt_fst).prodMk
        ((hX_t_cd x.1 x.2 (by have := abs_le.mpr hx.2; linarith)).sub
          (contDiffAt_const.mul contDiffAt_snd))).differentiableAt (by simp))
      (fun x hx => hDR_t_le_clin x.1 x.2 (abs_le.mpr hx.2))
      (convex_univ.prod (convex_Icc _ _))
      ⟨trivial, abs_le.mp hv₂⟩ ⟨trivial, abs_le.mp hv₁⟩
    have hRdiff : R_t (u₁, v₁) - R_t (u₂, v₂) = (-(u₁ - u₂), -(C.L * (v₁ - v₂))) := by
      ext <;> simp [R_t, hUeq, hXeq] <;> ring
    rw [hRdiff] at hmv
    have hlb : c_lin * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ ≤ ‖(-(u₁ - u₂), -(C.L * (v₁ - v₂)))‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos C.hL]
      rw [mul_max_of_nonneg _ _ hc_lin.le]
      exact max_le_max
        (by simpa using mul_le_mul_of_nonneg_right hc_lin_1 (abs_nonneg (u₁ - u₂)))
        (mul_le_mul_of_nonneg_right hc_lin_L (abs_nonneg (v₁ - v₂)))
    have h0 : ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ = 0 := by
      have hle : c_lin * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ ≤ (c_lin / 4) * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ :=
        hlb.trans hmv
      have hnn := norm_nonneg (((u₁, v₁) : ℝ × ℝ) - (u₂, v₂))
      by_contra hne
      have hpos : 0 < ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ := lt_of_le_of_ne hnn (Ne.symm hne)
      have h1 : (c_lin / 4) * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ < c_lin * ‖((u₁, v₁) : ℝ × ℝ) - (u₂, v₂)‖ :=
        mul_lt_mul_of_pos_right (by linarith) hpos
      linarith
    have hpeq : (u₁, v₁) = (u₂, v₂) := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact ⟨(Prod.mk.inj hpeq).1, (Prod.mk.inj hpeq).2⟩
  have hUX_t_det_pos : ∀ u v, |v| < δ₄ →
      let ux := fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (1, 0)
      let uy := fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (0, 1)
      let xx := fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (1, 0)
      let xy := fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (0, 1)
      C.L / 2 < ux * xy - uy * xx := by
    intro u v hv
    by_cases hbig : 2 * δ₀ < |v|
    · have hevU : (fun p : ℝ × ℝ => U_t p.1 p.2) =ᶠ[𝓝 (u, v)] (fun p => TD.PB.U p.1 p.2) := by
        filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hbig)] with p hp
        simp [U_t, ρ, evenCutoff_eq_one hδ₀ (by linarith) hp.le]
      have hevX : (fun p : ℝ × ℝ => X_t p.1 p.2) =ᶠ[𝓝 (u, v)] (fun p => TD.PB.X p.1 p.2) := by
        filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hbig)] with p hp
        simp [X_t, ρ, evenCutoff_eq_one hδ₀ (by linarith) hp.le]
      dsimp only
      rw [hevU.fderiv_eq, hevX.fderiv_eq]
      exact TD.hUX_det_pos u v (hv.le.trans hδ₄_le)
    · push Not at hbig
      have hUd := (hU_t_cd u v hv).differentiableAt (by simp)
      have hXd := (hX_t_cd u v hv).differentiableAt (by simp)
      have hDR_eq : ∀ w : ℝ × ℝ, fderiv ℝ R_t (u, v) w =
          (fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) w - w.1,
           fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) w - C.L * w.2) := fun w => by
        have h1 := (hasFDerivAt_congr_fun
          ((hUd.hasFDerivAt.sub hasFDerivAt_fst).prodMk
            (hXd.hasFDerivAt.sub (hasFDerivAt_snd.const_mul C.L)))
          (g := R_t) fun _ => rfl).fderiv
        rw [h1]; rfl
      set ε := C.L / (8 * (1 + C.L))
      have hbd : ∀ w : ℝ × ℝ, ‖w‖ = 1 → ‖fderiv ℝ R_t (u, v) w‖ ≤ ε := fun w hw => by
        calc ‖fderiv ℝ R_t (u, v) w‖ ≤ ‖fderiv ℝ R_t (u, v)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ R_t (u, v)‖ := by rw [hw, mul_one]
          _ ≤ ε := (hDR_t_small_inner u v hbig).trans (min_le_right _ _)
      have hb1 := hbd (1, 0) (by rw [Prod.norm_def]; simp)
      have hb2 := hbd (0, 1) (by rw [Prod.norm_def]; simp)
      rw [hDR_eq, Prod.norm_def] at hb1 hb2
      simp only [Real.norm_eq_abs, mul_zero, sub_zero, mul_one] at hb1 hb2
      set ux := fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (1, 0)
      set uy := fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (0, 1)
      set xx := fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (1, 0)
      set xy := fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (0, 1)
      have hux : |ux - 1| ≤ ε := le_trans (le_max_left _ _) hb1
      have hxx : |xx| ≤ ε := le_trans (le_max_right _ _) hb1
      have huy : |uy| ≤ ε := le_trans (le_max_left _ _) hb2
      have hxy : |xy - C.L| ≤ ε := le_trans (le_max_right _ _) hb2
      have hε0 : 0 ≤ ε := by have := C.hL; positivity
      have hε1 : ε ≤ 1 / 8 := by
        simp only [ε]; rw [div_le_div_iff₀ (by have := C.hL; positivity) (by norm_num)]; linarith [C.hL]
      have hεL : ε * (1 + C.L) = C.L / 8 := by
        simp only [ε]; field_simp [(show 1 + C.L ≠ 0 by have := C.hL; positivity)]
      have h1 : 1 - ε ≤ ux := by linarith [(abs_le.mp hux).1]
      have h2 : C.L - ε ≤ xy := by linarith [(abs_le.mp hxy).1]
      have h3 : uy * xx ≤ ε ^ 2 := by
        have : |uy * xx| ≤ ε * ε := by rw [abs_mul]; exact mul_le_mul huy hxx (abs_nonneg _) hε0
        linarith [(abs_le.mp this).2, show ε * ε = ε ^ 2 by ring]
      have hLε : 0 ≤ C.L - ε := by
        have hε_le_L8 : ε ≤ C.L / 8 := by
          linarith [hεL, mul_nonneg hε0 C.hL.le, show ε * (1 + C.L) = ε + ε * C.L by ring]
        linarith [C.hL]
      have hmul : (1 - ε) * (C.L - ε) ≤ ux * xy := mul_le_mul h1 h2 hLε (by linarith)
      dsimp only
      linarith [hmul, h3, hεL, C.hL, show (1 - ε) * (C.L - ε) = C.L - ε * (1 + C.L) + ε ^ 2 by ring]
  exact ⟨⟨TD, c_ang, hc_ang0, hc_ang1, hc_ang2, ε₁, ε₂, δ₀, δ₃, δ₄,
    hε₁, hε₂, hε₂_eq, hδ₀, hδ₀_lt, hδ₃_def, hδ₃_lt, hδ₄_lt, hδ₄_le, hLδ₀_le, hneck_Q,
    hX_t_le, hX_t_lt_εF, hX_t_sign, hU_t_cd, hX_t_cd, hp_t_cd, hy_t_cd,
    hp_ty_t_bounds, hUX_t_inj, hUX_t_det_pos, hchord_small⟩⟩

private lemma exists_smoothedHalfData {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi) :
    Nonempty (SmoothedHalfData C φ) := by
  obtain ⟨⟨TD, c_ang, hc_ang0, hc_ang1, hc_ang2, ε₁, ε₂, δ₀, δ₃, δ₄,
    hε₁, hε₂, hε₂_eq, hδ₀, hδ₀_lt, hδ₃_def, hδ₃_lt, hδ₄_lt, hδ₄_le, hLδ₀_le, hneck_Q,
    hX_t_le, hX_t_lt_εF, hX_t_sign, hU_t_cd, hX_t_cd, hp_t_cd, hy_t_cd,
    hp_ty_t_bounds, hUX_t_inj, hUX_t_det_pos, hchord_small⟩⟩ := C.exists_smoothedHalfCore hφ0 hφpi
  let χ : ℝ → ℝ := evenCutoff ε₁ ε₂
  let ρ : ℝ → ℝ := evenCutoff δ₀ (2 * δ₀)
  let U_t : ℝ → ℝ → ℝ := fun u v => u + ρ v * (TD.PB.U u v - u)
  let X_t : ℝ → ℝ → ℝ := fun u v => C.L * v + ρ v * (TD.PB.X u v - C.L * v)
  let p_t : ℝ → ℝ → ℝ := fun u' x' => χ x' * TD.p₁ u' x'
  let y_t : ℝ → ℝ → ℝ := fun u' x' => deriv χ x' * TD.S u' x' + χ x' * TD.y₁ u' x'
  let G_A : ℝ → ℝ → ℂ × ℂ := fun u v => C.tubeMap (U_t u v) (p_t (U_t u v) (X_t u v)) (X_t u v) (y_t (U_t u v) (X_t u v))
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_evenCutoff ε₁ ε₂
  -- Closedness of (p_t, y_t): ∂_{x'} p_t = ∂_{u'} y_t on |x'| < TD.ε_F
  have hp_ty_t_closed : ∀ u' x', |x'| < TD.ε_F →
      fderiv ℝ (fun p : ℝ × ℝ => p_t p.1 p.2) (u', x') (0, 1) =
        fderiv ℝ (fun p : ℝ × ℝ => y_t p.1 p.2) (u', x') (1, 0) := by
    intro u' x' hx'
    -- First show ∂_{x'} p₁ = ∂_{u'} y₁ from hS_fderiv? Wait: we don't even have hclosed in TD!
    -- Even better: p_t(u', x') = ∂_{u'} (χ(x') S(u', x')) and y_t(u', x') = ∂_{x'} (χ(x') S(u', x'))!
    -- By symmetry of second derivative (ContDiffAt.isSymmSndFDerivAt) of S_t(u', x') = χ(x') * S(u', x')!
    let S_t : ℝ × ℝ → ℝ := fun p => χ p.2 * TD.S p.1 p.2
    have hS_t_cd : ContDiffAt ℝ ∞ S_t (u', x') :=
      (hχ_cd.contDiffAt.comp (u', x') contDiffAt_snd).mul (TD.hS_cd u' x' hx')
    have hS_t_fd : ∀ p : ℝ × ℝ, |p.2| < TD.ε_F →
        HasFDerivAt S_t ((p_t p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (y_t p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      intro p hp
      have hχ' : HasFDerivAt (fun q : ℝ × ℝ => χ q.2)
          ((deriv χ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hasFDerivAt_congr_clm
          (((hχ_cd.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
          fun ⟨a, b⟩ => by simp [smul_eq_mul]; ring
      exact hasFDerivAt_congr_clm
        (hasFDerivAt_congr_fun (hχ'.mul (TD.hS_fderiv p.1 p.2 hp)) (g := S_t) fun _ => rfl)
        fun ⟨a, b⟩ => by simp [p_t, y_t]; ring
    have hsym := hS_t_cd.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
    have hfd_eq : fderiv ℝ S_t =ᶠ[𝓝 (u', x')] fun p =>
        (p_t p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (y_t p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hx')] with p hp
      exact (hS_t_fd p hp).fderiv
    have h2 : fderiv ℝ (fderiv ℝ S_t) (u', x') (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ S_t) (u', x') (1, 0) (0, 1) := hsym (0, 1) (1, 0)
    have hfd_lin : HasFDerivAt (fun p : ℝ × ℝ =>
        (p_t p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (y_t p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((fderiv ℝ (fun p : ℝ × ℝ => p_t p.1 p.2) (u', x')).smulRight
          (ContinuousLinearMap.fst ℝ ℝ ℝ) +
         (fderiv ℝ (fun p : ℝ × ℝ => y_t p.1 p.2) (u', x')).smulRight
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (u', x') :=
      hasFDerivAt_congr_fun
        ((((hp_t_cd u' x' hx').differentiableAt (by simp)).hasFDerivAt.smul_const
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
         (((hy_t_cd u' x' hx').differentiableAt (by simp)).hasFDerivAt.smul_const
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) fun _ => rfl
    rw [hfd_eq.fderiv_eq, hfd_lin.fderiv] at h2
    simpa using h2
  -- Q bound on |v| < δ₄ (need for smoothness, Lagrangian, immersion on ALL of |v| < δ₄!)
  have hG_A_Q_δ4 : ∀ u v, |v| < δ₄ →
      |p_t (U_t u v) (X_t u v) + (1 / 2) * C.κ (U_t u v) * C.L * (X_t u v ^ 2 + y_t (U_t u v) (X_t u v) ^ 2)| <
        TD.PB.Q₀ / 2 := by
    intro u v hv
    by_cases hv3 : |v| ≤ δ₃
    · have hX3 : |X_t u v| ≤ 3 * ε₂ := by
        have h1 := hX_t_le u v hv.le
        have h2 : (3 * C.L / 2) * δ₃ = 3 * ε₂ := by rw [hδ₃_def]; field_simp [C.hL.ne']
        nlinarith [C.hL]
      exact (hp_ty_t_bounds (U_t u v) (X_t u v) (hX_t_lt_εF u v hv.le) hX3).2.2
    · push Not at hv3
      have hρ1 : ρ v = 1 := evenCutoff_eq_one hδ₀ (by linarith) (by linarith)
      have hUeq : U_t u v = TD.PB.U u v := by simp [U_t, hρ1]
      have hXeq : X_t u v = TD.PB.X u v := by simp [X_t, hρ1]
      have hXgt : ε₂ < |TD.PB.X u v| := by
        have h1 := (TD.hX_bounds u v (hv.le.trans hδ₄_le)).1
        have h2 : (C.L / 2) * δ₃ = ε₂ := by rw [hδ₃_def]; field_simp [C.hL.ne']
        have h3 := mul_lt_mul_of_pos_left hv3 (by have := C.hL; positivity : 0 < C.L / 2)
        linarith
      have hXge : ε₂ ≤ |TD.PB.X u v| := hXgt.le
      have hχ1 : χ (TD.PB.X u v) = 1 := evenCutoff_eq_one hε₁ (by linarith) hXge
      have hdχ0 : deriv χ (TD.PB.X u v) = 0 := by
        have hev : χ =ᶠ[𝓝 (TD.PB.X u v)] fun _ => (1 : ℝ) := by
          filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hXgt)] with t ht
          exact evenCutoff_eq_one hε₁ (by linarith) ht.le
        simpa using hev.deriv_eq
      have hXlt_PB : |TD.PB.X u v| < TD.ε_F := by
        rw [← hXeq]; exact (hX_t_lt_εF u v hv.le).trans (half_lt_self TD.hε_F)
      have hmt := TD.hS_match u v (hv.le.trans hδ₄_le) hXlt_PB
      have hp_eq : p_t (U_t u v) (X_t u v) = TD.PB.P u v := by
        simp only [p_t, hUeq, hXeq, hχ1, one_mul, hmt.1]
      have hy_eq : y_t (U_t u v) (X_t u v) = TD.PB.Y u v := by
        simp only [y_t, hUeq, hXeq, hdχ0, zero_mul, zero_add, hχ1, one_mul, hmt.2]
      rw [hp_eq, hy_eq, hUeq, hXeq, TD.PB.hQ_eq]
      exact TD.PB.hQ_lt u v (by linarith [TD.hδ_F_le, hδ₄_le, TD.PB.hδ₀])
  -- Check outer & inner agreement of G_A
  have hG_A_inner : ∀ u v, |v| ≤ δ₀ → G_A u v = C.tubeMap u 0 (C.L * v) 0 := by
    intro u v hv
    have hρ0 : ρ v = 0 := evenCutoff_eq_zero hδ₀ (by linarith) hv
    have hU : U_t u v = u := by simp [U_t, hρ0]
    have hX : X_t u v = C.L * v := by simp [X_t, hρ0]
    have hX1 : |C.L * v| ≤ ε₁ := by
      rw [abs_mul, abs_of_pos C.hL]
      calc C.L * |v| ≤ C.L * δ₀ := mul_le_mul_of_nonneg_left hv C.hL.le
        _ ≤ ε₁ / 2 := hLδ₀_le
        _ ≤ ε₁ := by linarith
    have hXlt_in : |C.L * v| < TD.ε_F / 2 := by
      rw [← hX]; exact hX_t_lt_εF u v (hv.trans (by linarith))
    have hfl := (hp_ty_t_bounds u (C.L * v) hXlt_in (by linarith [hX1, hε₁, hε₂_eq])).2.1 hX1
    simp only [G_A, hU, hX, p_t, y_t, χ, hfl.1, hfl.2]
  have hG_A_outer : ∀ u v, δ₃ ≤ |v| → |v| < δ₄ →
      G_A u v = ((C.α (u + v) + C.α (u - v)) / 2, (C.α (u + v) - C.α (u - v)) / 2) := by
    intro u v hv3 hv4
    have hρ1 : ρ v = 1 := evenCutoff_eq_one hδ₀ (by linarith) (by linarith)
    have hU : U_t u v = TD.PB.U u v := by simp [U_t, hρ1]
    have hX : X_t u v = TD.PB.X u v := by simp [X_t, hρ1]
    have hXge : ε₂ ≤ |TD.PB.X u v| := by
      have h1 := (TD.hX_bounds u v (hv4.le.trans hδ₄_le)).1
      have h2 : (C.L / 2) * δ₃ = ε₂ := by rw [hδ₃_def]; field_simp [C.hL.ne']
      have h3 := mul_le_mul_of_nonneg_left hv3 (by have := C.hL; positivity : 0 ≤ C.L / 2)
      linarith
    have hχ1 : χ (TD.PB.X u v) = 1 := evenCutoff_eq_one hε₁ (by linarith) hXge
    have hdχ0 : deriv χ (TD.PB.X u v) = 0 := by
      have hcomp : HasDerivAt χ
          (deriv Real.smoothTransition ((TD.PB.X u v ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)) *
            (2 * TD.PB.X u v / (ε₂ ^ 2 - ε₁ ^ 2))) (TD.PB.X u v) := by
        have hg : HasDerivAt (fun t : ℝ => (t ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))
            (2 * TD.PB.X u v / (ε₂ ^ 2 - ε₁ ^ 2)) (TD.PB.X u v) := by
          simpa using (((hasDerivAt_pow 2 (TD.PB.X u v)).sub_const (ε₁ ^ 2)).div_const (ε₂ ^ 2 - ε₁ ^ 2))
        have hf := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
          ((TD.PB.X u v ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))).hasDerivAt
        exact hf.comp (TD.PB.X u v) hg
      rw [hcomp.deriv]
      have hge1 : 1 ≤ (TD.PB.X u v ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2) := by
        have hd : 0 < ε₂ ^ 2 - ε₁ ^ 2 := by nlinarith
        rw [one_le_div hd]
        have hsq : ε₂ ^ 2 ≤ TD.PB.X u v ^ 2 := by rcases le_abs.mp hXge with h | h <;> nlinarith
        linarith
      have hdst0 : deriv Real.smoothTransition ((TD.PB.X u v ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2)) = 0 := by
        rcases lt_or_eq_of_le hge1 with hgt | heq1
        · have hev : Real.smoothTransition =ᶠ[𝓝 ((TD.PB.X u v ^ 2 - ε₁ ^ 2) / (ε₂ ^ 2 - ε₁ ^ 2))] fun _ => (1 : ℝ) := by
            filter_upwards [lt_mem_nhds hgt] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
          simpa using hev.deriv_eq
        · rw [← heq1]
          have hd1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (1 : ℝ)).hasDerivAt
          have hright : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) 1 := by
            have heqOn : Set.EqOn Real.smoothTransition (fun _ => 1) (Set.Ici 1) :=
              fun s hs => Real.smoothTransition.one_of_one_le hs
            exact (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr heqOn
              Real.smoothTransition.one
          exact (uniqueDiffWithinAt_Ici 1).eq_deriv _ hd1.hasDerivWithinAt hright
      rw [hdst0, zero_mul]
    have hXlt_PB : |TD.PB.X u v| < TD.ε_F := by
      rw [← hX]; exact (hX_t_lt_εF u v hv4.le).trans (half_lt_self TD.hε_F)
    have hmt := TD.hS_match u v (hv4.le.trans hδ₄_le) hXlt_PB
    simp only [G_A, hU, hX, p_t, y_t, hdχ0, zero_mul, zero_add, hχ1, one_mul, hmt.1, hmt.2]
    exact TD.PB.hMap_eq u v (by linarith [TD.hδ_F_le, hδ₄_le, TD.PB.hδ₀])
  -- Smoothness, periodicity, symmetry, Lagrangian, immersion of G_A on |v| < δ₄
  have hG_A_cd : ∀ u v, |v| < δ₄ → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) := by
    intro u v hv
    have hXlt : |X_t u v| < TD.ε_F := (hX_t_lt_εF u v hv.le).trans (by linarith [TD.hε_F])
    have hUcd := hU_t_cd u v hv
    have hXcd := hX_t_cd u v hv
    have hpcd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p_t (U_t p.1 p.2) (X_t p.1 p.2)) (u, v) := by
      change ContDiffAt ℝ ∞ ((fun q : ℝ × ℝ => p_t q.1 q.2) ∘ fun p : ℝ × ℝ => (U_t p.1 p.2, X_t p.1 p.2)) (u, v)
      exact (hp_t_cd (U_t u v) (X_t u v) hXlt).comp (u, v) (hUcd.prodMk hXcd)
    have hycd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => y_t (U_t p.1 p.2) (X_t p.1 p.2)) (u, v) := by
      change ContDiffAt ℝ ∞ ((fun q : ℝ × ℝ => y_t q.1 q.2) ∘ fun p : ℝ × ℝ => (U_t p.1 p.2, X_t p.1 p.2)) (u, v)
      exact (hy_t_cd (U_t u v) (X_t u v) hXlt).comp (u, v) (hUcd.prodMk hXcd)
    have hQrad : 0 < 1 - 2 * C.κ (U_t u v) * (p_t (U_t u v) (X_t u v) +
        (1 / 2) * C.κ (U_t u v) * C.L * (X_t u v ^ 2 + y_t (U_t u v) (X_t u v) ^ 2)) / C.L :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (TD.PB.hrad_ge _ _ ((hG_A_Q_δ4 u v hv).le.trans (by linarith [TD.PB.hQ₀])))
    have hQcd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p_t (U_t p.1 p.2) (X_t p.1 p.2) +
        (1 / 2) * C.κ (U_t p.1 p.2) * C.L * (X_t p.1 p.2 ^ 2 + y_t (U_t p.1 p.2) (X_t p.1 p.2) ^ 2)) (u, v) :=
      hpcd.add (((contDiffAt_const.mul (C.κ_smooth.contDiffAt.comp (u, v) hUcd)).mul
        contDiffAt_const).mul ((hXcd.pow 2).add (hycd.pow 2)))
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (G_A p.1 p.2).1) (u, v) := by
      change ContDiffAt ℝ ∞ ((fun q : ℝ × ℝ => C.tubePsi q.1 q.2) ∘ fun p : ℝ × ℝ =>
        (U_t p.1 p.2, p_t (U_t p.1 p.2) (X_t p.1 p.2) +
          (1 / 2) * C.κ (U_t p.1 p.2) * C.L * (X_t p.1 p.2 ^ 2 + y_t (U_t p.1 p.2) (X_t p.1 p.2) ^ 2))) (u, v)
      exact (C.tubePsi_contDiffAt hQrad).comp (u, v) (hUcd.prodMk hQcd)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (G_A p.1 p.2).2) (u, v) :=
      (C.T_smooth.contDiffAt.comp (u, v) hUcd).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp (u, v) hXcd).add
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (u, v) hycd)))
    exact h1.prodMk h2
  have hG_A_per : ∀ u v, |v| < δ₄ → G_A (u + 1) v = G_A u v := by
    intro u v hv
    have hv0 : |v| < TD.PB.δ₀ := by linarith [TD.hδ_F_le, hδ₄_le, TD.PB.hδ₀]
    have hp := TD.PB.hper u v hv0
    have hU : U_t (u + 1) v = U_t u v + 1 := by simp only [U_t, hp.1]; ring
    have hX : X_t (u + 1) v = X_t u v := by simp only [X_t, hp.2.2.2.1]
    have hXlt : |X_t u v| < TD.ε_F := (hX_t_lt_εF u v hv.le).trans (by linarith [TD.hε_F])
    have hSp := TD.hS_per (U_t u v) (X_t u v) hXlt
    simp only [G_A, hU, hX, p_t, y_t, hSp.1, hSp.2.1, hSp.2.2, C.tubeMap_per]
  have hG_A_sym : ∀ u v, |v| < δ₄ → G_A u (-v) = ((G_A u v).1, -(G_A u v).2) := by
    intro u v hv
    have hv0 : |v| < TD.PB.δ₀ := by linarith [TD.hδ_F_le, hδ₄_le, TD.PB.hδ₀]
    have hs := TD.PB.hsym u v hv0
    have hρneg : ρ (-v) = ρ v := evenCutoff_neg _ _ _
    have hU : U_t u (-v) = U_t u v := by simp only [U_t, hρneg, hs.1]
    have hX : X_t u (-v) = -X_t u v := by simp only [X_t, hρneg, hs.2.2.2.1]; ring
    have hXlt : |X_t u v| < TD.ε_F := (hX_t_lt_εF u v hv.le).trans (by linarith [TD.hε_F])
    have hSs := TD.hS_sym (U_t u v) (X_t u v) hXlt
    have hχneg : χ (-X_t u v) = χ (X_t u v) := evenCutoff_neg _ _ _
    have hdχneg : deriv χ (-X_t u v) = -deriv χ (X_t u v) := by
      have h1 : HasDerivAt (χ ∘ fun t : ℝ => -t) (deriv χ (-X_t u v) * (-1)) (X_t u v) :=
        ((hχ_cd.differentiable (by simp) (-X_t u v)).hasDerivAt).comp (X_t u v) (hasDerivAt_neg (X_t u v))
      have heq : (χ ∘ fun t : ℝ => -t) = χ := funext (evenCutoff_neg ε₁ ε₂)
      rw [heq] at h1
      linarith [h1.deriv]
    have hp_eq : p_t (U_t u v) (-X_t u v) = p_t (U_t u v) (X_t u v) := by simp [p_t, hχneg, hSs.2.1]
    have hy_eq : y_t (U_t u v) (-X_t u v) = -y_t (U_t u v) (X_t u v) := by
      simp only [y_t, hdχneg, hχneg, hSs.1, hSs.2.2]; ring
    simp only [G_A, hU, hX, hp_eq, hy_eq, C.tubeMap_neg]
  have hG_A_lag : ∀ u v, |v| < δ₄ →
      let du := fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (1, 0)
      let dv := fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (0, 1)
      (starRingEnd ℂ du.1 * dv.1 + starRingEnd ℂ du.2 * dv.2).im = 0 := by
    intro u v hv
    have hXlt : |X_t u v| < TD.ε_F := (hX_t_lt_εF u v hv.le).trans (by linarith [TD.hε_F])
    have hUdiff := (hU_t_cd u v hv).differentiableAt (by simp)
    have hXdiff := (hX_t_cd u v hv).differentiableAt (by simp)
    have hp_tdiff := (hp_t_cd (U_t u v) (X_t u v) hXlt).differentiableAt (by simp)
    have hy_tdiff := (hy_t_cd (U_t u v) (X_t u v) hXlt).differentiableAt (by simp)
    have hpdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => p_t (U_t q.1 q.2) (X_t q.1 q.2)) (u, v) := by
      change DifferentiableAt ℝ ((fun q : ℝ × ℝ => p_t q.1 q.2) ∘ fun q : ℝ × ℝ => (U_t q.1 q.2, X_t q.1 q.2)) (u, v)
      exact hp_tdiff.comp (u, v) (hUdiff.prodMk hXdiff)
    have hydiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => y_t (U_t q.1 q.2) (X_t q.1 q.2)) (u, v) := by
      change DifferentiableAt ℝ ((fun q : ℝ × ℝ => y_t q.1 q.2) ∘ fun q : ℝ × ℝ => (U_t q.1 q.2, X_t q.1 q.2)) (u, v)
      exact hy_tdiff.comp (u, v) (hUdiff.prodMk hXdiff)
    have hQrad : 0 < 1 - 2 * C.κ (U_t u v) * (p_t (U_t u v) (X_t u v) +
        (1 / 2) * C.κ (U_t u v) * C.L * (X_t u v ^ 2 + y_t (U_t u v) (X_t u v) ^ 2)) / C.L :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (TD.PB.hrad_ge _ _ ((hG_A_Q_δ4 u v hv).le.trans (by linarith [TD.PB.hQ₀])))
    have hpull := C.tubeMap_symp_pullback hUdiff hpdiff hXdiff hydiff hQrad
    dsimp only at hpull ⊢
    rw [hpull]
    have hpc : ∀ w : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => p_t (U_t q.1 q.2) (X_t q.1 q.2)) (u, v) w =
        fderiv ℝ (fun q : ℝ × ℝ => U_t q.1 q.2) (u, v) w *
          fderiv ℝ (fun q : ℝ × ℝ => p_t q.1 q.2) (U_t u v, X_t u v) (1, 0) +
        fderiv ℝ (fun q : ℝ × ℝ => X_t q.1 q.2) (u, v) w *
          fderiv ℝ (fun q : ℝ × ℝ => p_t q.1 q.2) (U_t u v, X_t u v) (0, 1) := fun w => by
      have h1 := (hasFDerivAt_congr_fun
        (hp_tdiff.hasFDerivAt.comp (u, v) (hUdiff.hasFDerivAt.prodMk hXdiff.hasFDerivAt))
        (g := fun q : ℝ × ℝ => p_t (U_t q.1 q.2) (X_t q.1 q.2)) fun _ => rfl).fderiv
      rw [h1]; change fderiv ℝ (fun q : ℝ × ℝ => p_t q.1 q.2) (U_t u v, X_t u v)
        (fderiv ℝ (fun q : ℝ × ℝ => U_t q.1 q.2) (u, v) w, fderiv ℝ (fun q : ℝ × ℝ => X_t q.1 q.2) (u, v) w) = _
      have hs : (fderiv ℝ (fun q : ℝ × ℝ => U_t q.1 q.2) (u, v) w, fderiv ℝ (fun q : ℝ × ℝ => X_t q.1 q.2) (u, v) w) =
          (fderiv ℝ (fun q : ℝ × ℝ => U_t q.1 q.2) (u, v) w) • ((1, 0) : ℝ × ℝ) +
          (fderiv ℝ (fun q : ℝ × ℝ => X_t q.1 q.2) (u, v) w) • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      rw [hs, map_add, map_smul, map_smul]; simp [smul_eq_mul]
    have hyc : ∀ w : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => y_t (U_t q.1 q.2) (X_t q.1 q.2)) (u, v) w =
        fderiv ℝ (fun q : ℝ × ℝ => U_t q.1 q.2) (u, v) w *
          fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (1, 0) +
        fderiv ℝ (fun q : ℝ × ℝ => X_t q.1 q.2) (u, v) w *
          fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (0, 1) := fun w => by
      have h1 := (hasFDerivAt_congr_fun
        (hy_tdiff.hasFDerivAt.comp (u, v) (hUdiff.hasFDerivAt.prodMk hXdiff.hasFDerivAt))
        (g := fun q : ℝ × ℝ => y_t (U_t q.1 q.2) (X_t q.1 q.2)) fun _ => rfl).fderiv
      rw [h1]; change fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v)
        (fderiv ℝ (fun q : ℝ × ℝ => U_t q.1 q.2) (u, v) w, fderiv ℝ (fun q : ℝ × ℝ => X_t q.1 q.2) (u, v) w) = _
      have hs : (fderiv ℝ (fun q : ℝ × ℝ => U_t q.1 q.2) (u, v) w, fderiv ℝ (fun q : ℝ × ℝ => X_t q.1 q.2) (u, v) w) =
          (fderiv ℝ (fun q : ℝ × ℝ => U_t q.1 q.2) (u, v) w) • ((1, 0) : ℝ × ℝ) +
          (fderiv ℝ (fun q : ℝ × ℝ => X_t q.1 q.2) (u, v) w) • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      rw [hs, map_add, map_smul, map_smul]; simp [smul_eq_mul]
    rw [hpc (1, 0), hpc (0, 1), hyc (1, 0), hyc (0, 1), hp_ty_t_closed (U_t u v) (X_t u v) hXlt]
    ring
  have hG_A_imm : ∀ u v, |v| < δ₄ →
      LinearIndependent ℝ ![fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (1, 0),
        fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (0, 1)] := by
    intro u v hv
    rw [linearIndependent_two_iff]
    intro a b hab
    have hXlt : |X_t u v| < TD.ε_F := (hX_t_lt_εF u v hv.le).trans (by linarith [TD.hε_F])
    have hUdiff := (hU_t_cd u v hv).differentiableAt (by simp)
    have hXdiff := (hX_t_cd u v hv).differentiableAt (by simp)
    have hp_tdiff := (hp_t_cd (U_t u v) (X_t u v) hXlt).differentiableAt (by simp)
    have hy_tdiff := (hy_t_cd (U_t u v) (X_t u v) hXlt).differentiableAt (by simp)
    have hQrad : 0 < 1 - 2 * C.κ (U_t u v) * (p_t (U_t u v) (X_t u v) +
        (1 / 2) * C.κ (U_t u v) * C.L * (X_t u v ^ 2 + y_t (U_t u v) (X_t u v) ^ 2)) / C.L :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (TD.PB.hrad_ge _ _ ((hG_A_Q_δ4 u v hv).le.trans (by linarith [TD.PB.hQ₀])))
    let H : ℝ × ℝ → ℂ × ℂ := fun q => C.tubeMap q.1 (p_t q.1 q.2) q.2 (y_t q.1 q.2)
    have hQcd_H : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        p_t q.1 q.2 + (1 / 2) * C.κ q.1 * C.L * (q.2 ^ 2 + y_t q.1 q.2 ^ 2)) (U_t u v, X_t u v) :=
      (hp_t_cd (U_t u v) (X_t u v) hXlt).add
        (((contDiffAt_const.mul (C.κ_smooth.contDiffAt.comp (U_t u v, X_t u v) contDiffAt_fst)).mul
          contDiffAt_const).mul ((contDiffAt_snd.pow 2).add ((hy_t_cd (U_t u v) (X_t u v) hXlt).pow 2)))
    have hH1_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => (H q).1) (U_t u v, X_t u v) := by
      change DifferentiableAt ℝ ((fun r : ℝ × ℝ => C.tubePsi r.1 r.2) ∘ fun q : ℝ × ℝ =>
        (q.1, p_t q.1 q.2 + (1 / 2) * C.κ q.1 * C.L * (q.2 ^ 2 + y_t q.1 q.2 ^ 2))) (U_t u v, X_t u v)
      exact ((C.tubePsi_contDiffAt hQrad).comp (U_t u v, X_t u v)
        (contDiffAt_fst.prodMk hQcd_H)).differentiableAt (by simp)
    have hH2_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => (H q).2) (U_t u v, X_t u v) :=
      ((C.T_smooth.contDiffAt.comp (U_t u v, X_t u v) contDiffAt_fst).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp (U_t u v, X_t u v) contDiffAt_snd).add
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (U_t u v, X_t u v)
            (hy_t_cd (U_t u v) (X_t u v) hXlt))))).differentiableAt (by simp)
    have hHdiff : DifferentiableAt ℝ H (U_t u v, X_t u v) := hH1_diff.prodMk hH2_diff
    -- Push (a, b) through D(U_t, X_t) to (A, B) := D(U_t, X_t)(a, b)
    set A := a * fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (1, 0) +
      b * fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (0, 1)
    set B := a * fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (1, 0) +
      b * fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (0, 1)
    have hHAB : fderiv ℝ H (U_t u v, X_t u v) (A, B) = 0 := by
      have hcomp := (hasFDerivAt_congr_fun
        (hHdiff.hasFDerivAt.comp (u, v) (hUdiff.hasFDerivAt.prodMk hXdiff.hasFDerivAt))
        (g := fun p : ℝ × ℝ => G_A p.1 p.2) fun _ => rfl).fderiv
      have hlin : fderiv ℝ (fun p : ℝ × ℝ => G_A p.1 p.2) (u, v) (a, b) = 0 := by
        have hs : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
        rw [hs, map_add, map_smul, map_smul]; exact hab
      rw [hcomp] at hlin
      have hAB1 : fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (a, b) = A := by
        have hs : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
        rw [hs, map_add, map_smul, map_smul]; simp [A, smul_eq_mul]
      have hAB2 : fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (a, b) = B := by
        have hs : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
        rw [hs, map_add, map_smul, map_smul]; simp [B, smul_eq_mul]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at hlin
      change fderiv ℝ H (U_t u v, X_t u v)
        (fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (a, b),
         fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (a, b)) = 0 at hlin
      rwa [hAB1, hAB2] at hlin
    -- First component of hHAB gives A = 0 via invertibility of D(tubePsi)!
    obtain ⟨ePsi, hePsi⟩ := C.tubePsi_fderiv_equiv hQrad
    have hA0 : A = 0 := by
      have h1 : fderiv ℝ (fun q : ℝ × ℝ => (H q).1) (U_t u v, X_t u v) (A, B) = 0 := by
        have hp1 := (hH1_diff.hasFDerivAt.prodMk hH2_diff.hasFDerivAt).fderiv
        have hfst := congrArg Prod.fst hHAB
        change (fderiv ℝ H (U_t u v, X_t u v) (A, B)).1 = 0 at hfst
        rw [show H = fun q => ((H q).1, (H q).2) from rfl, hp1] at hfst
        exact hfst
      let Qmap : ℝ × ℝ → ℝ := fun q => p_t q.1 q.2 + (1 / 2) * C.κ q.1 * C.L * (q.2 ^ 2 + y_t q.1 q.2 ^ 2)
      have hQdiff : DifferentiableAt ℝ Qmap (U_t u v, X_t u v) := hQcd_H.differentiableAt (by simp)
      change fderiv ℝ ((fun r : ℝ × ℝ => C.tubePsi r.1 r.2) ∘ fun q : ℝ × ℝ => (q.1, Qmap q))
        (U_t u v, X_t u v) (A, B) = 0 at h1
      rw [(hePsi.comp (U_t u v, X_t u v) (hasFDerivAt_fst.prodMk hQdiff.hasFDerivAt)).fderiv] at h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst'] at h1
      exact congrArg Prod.fst (ePsi.map_eq_zero_iff.mp h1)
    -- Second component of hHAB with A = 0 gives B = 0!
    have hB0 : B = 0 := by
      have h2 : fderiv ℝ (fun q : ℝ × ℝ => (H q).2) (U_t u v, X_t u v) (0, B) = 0 := by
        have hp1 := (hH1_diff.hasFDerivAt.prodMk hH2_diff.hasFDerivAt).fderiv
        have hsnd := congrArg Prod.snd hHAB
        rw [hA0] at hsnd
        change (fderiv ℝ H (U_t u v, X_t u v) (0, B)).2 = 0 at hsnd
        rw [show H = fun q => ((H q).1, (H q).2) from rfl, hp1] at hsnd
        exact hsnd
      have hderiv_snd : HasDerivAt (fun x' : ℝ => C.T (U_t u v) * ((x' : ℂ) + Complex.I * (y_t (U_t u v) x' : ℂ)))
          (C.T (U_t u v) * (1 + Complex.I * (fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (0, 1) : ℂ)))
          (X_t u v) := by
        have hyx : HasDerivAt (fun x' => y_t (U_t u v) x')
            (fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (0, 1)) (X_t u v) :=
          hasDerivAt_snd_line hy_tdiff
        have hw : HasDerivAt (fun x' : ℝ => (x' : ℂ) + Complex.I * (y_t (U_t u v) x' : ℂ))
            (1 + Complex.I * (fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (0, 1) : ℂ)) (X_t u v) :=
          (hasDerivAt_id' (X_t u v)).ofReal_comp.add (hyx.ofReal_comp.const_mul Complex.I)
        exact hw.const_mul (C.T (U_t u v))
      have hline : HasDerivAt (fun x' => (H (U_t u v, x')).2)
          (fderiv ℝ (fun q : ℝ × ℝ => (H q).2) (U_t u v, X_t u v) (0, 1)) (X_t u v) :=
        hasDerivAt_snd_line hH2_diff
      have hval : fderiv ℝ (fun q : ℝ × ℝ => (H q).2) (U_t u v, X_t u v) (0, 1) =
          C.T (U_t u v) * (1 + Complex.I * (fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (0, 1) : ℂ)) :=
        hline.unique hderiv_snd
      have hsm : fderiv ℝ (fun q : ℝ × ℝ => (H q).2) (U_t u v, X_t u v) (0, B) =
          B • fderiv ℝ (fun q : ℝ × ℝ => (H q).2) (U_t u v, X_t u v) (0, 1) := by
        have : ((0, B) : ℝ × ℝ) = B • (0, 1) := by ext <;> simp
        rw [this, map_smul]
      rw [hsm, hval] at h2
      have hmul := congrArg (fun z => (starRingEnd ℂ (C.T (U_t u v)) * z).re) h2
      simp only [Complex.real_smul, mul_zero, Complex.zero_re] at hmul
      have hre : (starRingEnd ℂ (C.T (U_t u v)) *
          ((B : ℂ) * (C.T (U_t u v) * (1 + Complex.I *
            (fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (0, 1) : ℂ))))).re = B := by
        have h1 : starRingEnd ℂ (C.T (U_t u v)) *
            ((B : ℂ) * (C.T (U_t u v) * (1 + Complex.I *
              (fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (0, 1) : ℂ)))) =
            (starRingEnd ℂ (C.T (U_t u v)) * C.T (U_t u v)) *
              ((B : ℂ) * (1 + Complex.I *
                (fderiv ℝ (fun q : ℝ × ℝ => y_t q.1 q.2) (U_t u v, X_t u v) (0, 1) : ℂ))) := by ring
        rw [h1, C.conj_T_mul_T, one_mul]
        simp
      linarith
    -- Finally, det(D(U_t, X_t)) > L/2 > 0 and A = 0, B = 0 give a = 0, b = 0!
    have hdet := hUX_t_det_pos u v hv
    set ux := fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (1, 0)
    set uy := fderiv ℝ (fun p : ℝ × ℝ => U_t p.1 p.2) (u, v) (0, 1)
    set xx := fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (1, 0)
    set xy := fderiv ℝ (fun p : ℝ × ℝ => X_t p.1 p.2) (u, v) (0, 1)
    have hdet_ne : ux * xy - uy * xx ≠ 0 := (lt_trans (by have := C.hL; positivity) hdet).ne'
    have ha_eq : (ux * xy - uy * xx) * a = xy * A - uy * B := by simp only [A, B]; ring
    have hb_eq : (ux * xy - uy * xx) * b = ux * B - xx * A := by simp only [A, B]; ring
    rw [hA0, hB0] at ha_eq hb_eq
    simp only [mul_zero, sub_zero] at ha_eq hb_eq
    exact ⟨(mul_eq_zero.mp ha_eq).resolve_left hdet_ne, (mul_eq_zero.mp hb_eq).resolve_left hdet_ne⟩
  refine ⟨⟨TD, c_ang, hc_ang0, hc_ang1, hc_ang2, ε₁, ε₂, δ₀, δ₃, δ₄,
    hε₁, hε₂_eq, hδ₀, hδ₀_lt, hδ₃_lt, hδ₄_lt, hδ₄_le, hLδ₀_le, hneck_Q,
    U_t, X_t, p_t, y_t, G_A, fun _ _ => rfl, hG_A_cd, hG_A_per, hG_A_sym,
    hG_A_inner, hG_A_outer, hG_A_lag, hG_A_imm, ?_, hUX_t_inj, ?_, hX_t_sign, ?_, ?_, hchord_small⟩⟩
  · intro u v hv
    have hv0 : |v| < TD.PB.δ₀ := by linarith [TD.hδ_F_le, hδ₄_le, hδ₃_lt, TD.PB.hδ₀]
    have hp := TD.PB.hper u v hv0
    exact ⟨by simp only [U_t, hp.1]; ring, by simp only [X_t, hp.2.2.2.1]⟩
  · intro u v hv hXge
    have hgt : 2 * δ₀ < |v| := by
      by_contra hle; push Not at hle
      have h1 := hX_t_le u v (hv.trans hδ₃_lt.le)
      have h2 : (3 * C.L / 2) * |v| ≤ 3 * (C.L * δ₀) := by
        have := mul_le_mul_of_nonneg_left hle (by have := C.hL; positivity : 0 ≤ 3 * C.L / 2)
        linarith [show (3 * C.L / 2) * (2 * δ₀) = 3 * (C.L * δ₀) by ring]
      linarith
    have hρ1 : ρ v = 1 := evenCutoff_eq_one hδ₀ (by linarith) hgt.le
    exact ⟨by simp [U_t, hρ1], by simp [X_t, hρ1]⟩
  · intro u v hv
    exact hG_A_Q_δ4 u v (hv.trans_lt hδ₃_lt)
  · intro u v hv
    have hX3 : |X_t u v| ≤ 3 * ε₂ := by
      have h1 := hX_t_le u v (hv.trans hδ₃_lt.le)
      have h2 : (3 * C.L / 2) * δ₃ = 3 * ε₂ := by rw [hδ₃_def]; field_simp [C.hL.ne']
      have h3 := mul_le_mul_of_nonneg_left hv (by have := C.hL; positivity : 0 ≤ 3 * C.L / 2)
      linarith
    have hb := hp_ty_t_bounds (U_t u v) (X_t u v) (hX_t_lt_εF u v (hv.trans hδ₃_lt.le)) hX3
    refine ⟨hb.1, hb.2.1, ?_⟩
    simp only [G_A, tubeMap, norm_mul, C.norm_T, one_mul]
    have htri : ‖(X_t u v : ℂ) + Complex.I * (y_t (U_t u v) (X_t u v) : ℂ)‖ ≤ |X_t u v| + |y_t (U_t u v) (X_t u v)| := by
      calc _ ≤ ‖(X_t u v : ℂ)‖ + ‖Complex.I * (y_t (U_t u v) (X_t u v) : ℂ)‖ := norm_add_le _ _
        _ = |X_t u v| + |y_t (U_t u v) (X_t u v)| := by simp
    have hy1 : |y_t (U_t u v) (X_t u v)| ≤ |X_t u v| :=
      hb.1.trans (by linarith [mul_le_mul_of_nonneg_right hc_ang1 (abs_nonneg (X_t u v)), abs_nonneg (X_t u v)])
    linarith

/- ## Section 6: Global smoothed torus `G` and verification of all 6 conditions of `H1` -/

namespace GlobalTorus

variable {γ : Circle → ℝ²} (C : CurveData γ) {φ : ℝ} (SH : SmoothedHalfData C φ)

private def ζ : ℂ := Complex.exp (Complex.I * (φ : ℂ))

private def rotZ (z : ℂ × ℂ) : ℂ × ℂ := (z.1, ζ (φ := φ) * z.2)

private def chordXY (x t : ℝ) : ℂ × ℂ :=
  ((C.α (x / 2 + t) + C.α (x / 2 - t)) / 2, (C.α (x / 2 + t) - C.α (x / 2 - t)) / 2)

private def neck1XY (x τ : ℝ) : ℂ × ℂ :=
  C.tubeMap (x / 2 - 1 / 2) 0 (neckCurve C.L SH.δ₀ φ τ).re (neckCurve C.L SH.δ₀ φ τ).im

private def neck2XY (x τ : ℝ) : ℂ × ℂ :=
  C.tubeMap (x / 2) 0 (-neckCurve C.L SH.δ₀ φ (-τ)).re (-neckCurve C.L SH.δ₀ φ (-τ)).im

private def regionAXY (x t : ℝ) : ℂ × ℂ :=
  if t < SH.δ₃ then SH.G_A (x / 2) t
  else if t ≤ 1 / 2 - SH.δ₃ then chordXY C x t
  else SH.G_A (x / 2 - 1 / 2) (t - 1 / 2)

private def G_t (x t : ℝ) : ℂ × ℂ :=
  if t < SH.δ₀ then neck2XY C SH x t
  else if t ≤ 1 / 2 - SH.δ₀ then regionAXY C SH x t
  else if t < 1 / 2 + SH.δ₀ then neck1XY C SH x (t - 1 / 2)
  else if t ≤ 1 - SH.δ₀ then rotZ (φ := φ) (regionAXY C SH x (1 - t))
  else neck2XY C SH x (t - 1)

private def G (p : ℝ × ℝ) : ℂ × ℂ :=
  G_t C SH p.1 (Int.fract (p.2 + 1 / 4))

private lemma norm_ζ : ‖ζ (φ := φ)‖ = 1 := by
  simp only [ζ, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I φ

private lemma conj_ζ_mul_ζ : starRingEnd ℂ (ζ (φ := φ)) * ζ (φ := φ) = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ζ]; norm_num

private lemma rotZ_symp (p q : ℂ × ℂ) :
    (starRingEnd ℂ (rotZ (φ := φ) p).1 * (rotZ (φ := φ) q).1 +
      starRingEnd ℂ (rotZ (φ := φ) p).2 * (rotZ (φ := φ) q).2).im =
    (starRingEnd ℂ p.1 * q.1 + starRingEnd ℂ p.2 * q.2).im := by
  simp only [rotZ, map_mul]
  have h1 : starRingEnd ℂ (ζ (φ := φ)) * starRingEnd ℂ p.2 * (ζ (φ := φ) * q.2) =
      starRingEnd ℂ p.2 * q.2 := by
    calc _ = (starRingEnd ℂ (ζ (φ := φ)) * ζ (φ := φ)) * (starRingEnd ℂ p.2 * q.2) := by ring
      _ = starRingEnd ℂ p.2 * q.2 := by rw [conj_ζ_mul_ζ, one_mul]
  rw [h1]

private def rotZ_cle {φ : ℝ} : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  { toFun := rotZ (φ := φ)
    invFun := fun z => (z.1, starRingEnd ℂ (ζ (φ := φ)) * z.2)
    map_add' := fun a b => by ext <;> simp [rotZ, mul_add]
    map_smul' := fun r a => by ext <;> simp [rotZ, Complex.real_smul]; ring
    left_inv := fun a => by
      ext
      · rfl
      · simp only [rotZ, ← mul_assoc, conj_ζ_mul_ζ, one_mul]
    right_inv := fun a => by
      ext
      · rfl
      · simp only [rotZ, ← mul_assoc]
        rw [mul_comm (ζ (φ := φ)), conj_ζ_mul_ζ, one_mul]
    continuous_toFun := by unfold rotZ; fun_prop
    continuous_invFun := by fun_prop }

private lemma α_shift_int (k : ℤ) (s : ℝ) : C.α (s + k) = C.α s :=
  (C.hα_inj (s + k) s).mpr ⟨k, rfl⟩

private lemma chordXY_per (x t : ℝ) : chordXY C (x + 2) t = chordXY C x t := by
  simp only [chordXY]
  have h1 : (x + 2) / 2 + t = (x / 2 + t) + 1 := by ring
  have h2 : (x + 2) / 2 - t = (x / 2 - t) + 1 := by ring
  rw [h1, h2, C.hα_per, C.hα_per]

private lemma chordXY_glide (x t : ℝ) :
    chordXY C (x + 1) (1 / 2 - t) = ((chordXY C x t).1, -(chordXY C x t).2) := by
  simp only [chordXY]
  have h1 : (x + 1) / 2 + (1 / 2 - t) = (x / 2 - t) + 1 := by ring
  have h2 : (x + 1) / 2 - (1 / 2 - t) = x / 2 + t := by ring
  rw [h1, h2, C.hα_per]
  ext <;> ring

private lemma G_A_right_eq_chord (x t : ℝ) (h1 : 1 / 2 - SH.δ₄ < t) (h2 : t ≤ 1 / 2 - SH.δ₃) :
    SH.G_A (x / 2 - 1 / 2) (t - 1 / 2) = chordXY C x t := by
  have habs3 : SH.δ₃ ≤ |t - 1 / 2| := by rw [abs_of_neg (by linarith [SH.hδ₀, SH.hδ₀_lt])]; linarith
  have habs4 : |t - 1 / 2| < SH.δ₄ := by rw [abs_of_neg (by linarith [SH.hδ₀, SH.hδ₀_lt])]; linarith
  rw [SH.hG_A_outer _ _ habs3 habs4]
  simp only [chordXY]
  have ha : (x / 2 - 1 / 2) + (t - 1 / 2) + 1 = x / 2 + t := by ring
  have hb : (x / 2 - 1 / 2) - (t - 1 / 2) = x / 2 - t := by ring
  rw [← ha, C.hα_per, hb]

private lemma neck2_eq_G_A_right (x t : ℝ) (h1 : SH.δ₀ / 2 ≤ t) (h2 : t ≤ SH.δ₀) :
    neck2XY C SH x t = SH.G_A (x / 2) t := by
  have hle : -t ≤ -SH.δ₀ / 2 := by linarith
  have hnc := neckCurve_left (L := C.L) (φ := φ) SH.hδ₀ hle
  have hneg : -neckCurve C.L SH.δ₀ φ (-t) = ((C.L * t : ℝ) : ℂ) := by
    rw [hnc]; push_cast; ring
  have habs : |t| ≤ SH.δ₀ := by rw [abs_of_pos (by linarith [SH.hδ₀])]; exact h2
  rw [neck2XY, hneg, Complex.ofReal_re, Complex.ofReal_im, SH.hG_A_inner (x / 2) t habs]

private lemma neck1_eq_G_A_left (x t : ℝ) (h1 : 1 / 2 - SH.δ₀ ≤ t) (h2 : t ≤ 1 / 2 - SH.δ₀ / 2) :
    neck1XY C SH x (t - 1 / 2) = SH.G_A (x / 2 - 1 / 2) (t - 1 / 2) := by
  have hle : t - 1 / 2 ≤ -SH.δ₀ / 2 := by linarith
  have hnc := neckCurve_left (L := C.L) (φ := φ) SH.hδ₀ hle
  have habs : |t - 1 / 2| ≤ SH.δ₀ := by rw [abs_of_neg (by linarith [SH.hδ₀])]; linarith
  rw [neck1XY, hnc, Complex.ofReal_re, Complex.ofReal_im, SH.hG_A_inner (x / 2 - 1 / 2) (t - 1 / 2) habs]

private lemma neck1_eq_rotZ_G_A_right (x t : ℝ) (h1 : 1 / 2 + SH.δ₀ / 2 ≤ t) (h2 : t ≤ 1 / 2 + SH.δ₀) :
    neck1XY C SH x (t - 1 / 2) = rotZ (φ := φ) (SH.G_A (x / 2 - 1 / 2) (1 / 2 - t)) := by
  have hge : SH.δ₀ / 2 ≤ t - 1 / 2 := by linarith
  have hnc := neckCurve_right (L := C.L) (φ := φ) SH.hδ₀ hge
  have heq : neckCurve C.L SH.δ₀ φ (t - 1 / 2) = ζ (φ := φ) * ((C.L * (1 / 2 - t) : ℝ) : ℂ) := by
    rw [hnc]; simp only [ζ]; push_cast; ring
  have habs : |1 / 2 - t| ≤ SH.δ₀ := by rw [abs_of_neg (by linarith [SH.hδ₀])]; linarith
  rw [neck1XY, heq, SH.hG_A_inner (x / 2 - 1 / 2) (1 / 2 - t) habs]
  have hrot := C.tubeMap_rot (norm_ζ (φ := φ)) (x / 2 - 1 / 2) 0 (C.L * (1 / 2 - t)) 0
  simpa [rotZ] using hrot

private lemma neck2_eq_rotZ_G_A_left (x t : ℝ) (h1 : 1 - SH.δ₀ ≤ t) (h2 : t ≤ 1 - SH.δ₀ / 2) :
    neck2XY C SH x (t - 1) = rotZ (φ := φ) (SH.G_A (x / 2) (1 - t)) := by
  have hge : SH.δ₀ / 2 ≤ -(t - 1) := by linarith
  have hnc := neckCurve_right (L := C.L) (φ := φ) SH.hδ₀ hge
  have heq : -neckCurve C.L SH.δ₀ φ (-(t - 1)) = ζ (φ := φ) * ((C.L * (1 - t) : ℝ) : ℂ) := by
    rw [hnc]; simp only [ζ]; push_cast; ring
  have habs : |1 - t| ≤ SH.δ₀ := by rw [abs_of_pos (by linarith [SH.hδ₀])]; linarith
  rw [neck2XY, heq, SH.hG_A_inner (x / 2) (1 - t) habs]
  have hrot := C.tubeMap_rot (norm_ζ (φ := φ)) (x / 2) 0 (C.L * (1 - t)) 0
  simpa [rotZ] using hrot

private lemma neck2_glide_neck1 (x τ : ℝ) :
    neck2XY C SH x τ = ((neck1XY C SH (x + 1) (-τ)).1, -(neck1XY C SH (x + 1) (-τ)).2) := by
  simp only [neck2XY, neck1XY]
  have hx : (x + 1) / 2 - 1 / 2 = x / 2 := by ring
  rw [hx, Complex.neg_re, Complex.neg_im, C.tubeMap_neg]

private lemma regionAXY_glide (x t : ℝ) (h1 : SH.δ₀ ≤ t) (h2 : t ≤ 1 / 2 - SH.δ₀) :
    regionAXY C SH (x + 1) (1 / 2 - t) = ((regionAXY C SH x t).1, -(regionAXY C SH x t).2) := by
  have hδ4 := SH.hδ₄_lt
  have hδ3 := SH.hδ₃_lt
  have hδ0 := SH.hδ₀_lt
  have hδ0_pos := SH.hδ₀
  unfold regionAXY
  by_cases ht1 : t < SH.δ₃
  · have hr1 : ¬ (1 / 2 - t < SH.δ₃) := by linarith
    have hr2 : ¬ (1 / 2 - t ≤ 1 / 2 - SH.δ₃) := by linarith
    rw [if_pos ht1, if_neg hr1, if_neg hr2]
    have hx : (x + 1) / 2 - 1 / 2 = x / 2 := by ring
    have hv : (1 / 2 - t) - 1 / 2 = -t := by ring
    rw [hx, hv]
    exact SH.hG_A_sym (x / 2) t (by rw [abs_of_pos (by linarith)]; linarith)
  · push Not at ht1
    by_cases ht2 : t ≤ 1 / 2 - SH.δ₃
    · have hr1 : ¬ (1 / 2 - t < SH.δ₃) := by linarith
      have hr2 : 1 / 2 - t ≤ 1 / 2 - SH.δ₃ := by linarith
      rw [if_neg (not_lt.mpr ht1), if_pos ht2, if_neg hr1, if_pos hr2]
      exact chordXY_glide C x t
    · push Not at ht2
      have hr1 : 1 / 2 - t < SH.δ₃ := by linarith
      rw [if_neg (not_lt.mpr ht1), if_neg (not_le.mpr ht2), if_pos hr1]
      have hx : (x + 1) / 2 = (x / 2 - 1 / 2) + 1 := by ring
      have hv : 1 / 2 - t = -(t - 1 / 2) := by ring
      rw [hx, hv, SH.hG_A_per (x / 2 - 1 / 2) (-(t - 1 / 2))
        (by rw [abs_of_pos (by linarith)]; linarith)]
      exact SH.hG_A_sym (x / 2 - 1 / 2) (t - 1 / 2)
        (by rw [abs_of_neg (by linarith)]; linarith)

/-- Property 3: Periodicity and glide-reflection symmetry of `G`. -/
private lemma G_periods (x y : ℝ) :
    G C SH (x + 1, -y) = ((G C SH (x, y)).1, -(G C SH (x, y)).2) ∧
    G C SH (x, y + 1) = G C SH (x, y) := by
  have hper : G C SH (x, y + 1) = G C SH (x, y) := by
    simp only [G]
    have h1 : y + 1 + 1 / 4 = (y + 1 / 4) + 1 := by ring
    rw [h1, Int.fract_add_one]
  refine ⟨?_, hper⟩
  simp only [G]
  set t := Int.fract (y + 1 / 4)
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  have hδ0 := SH.hδ₀
  have hδ0_lt := SH.hδ₀_lt
  have hδ3 := SH.hδ₃_lt
  have hδ4 := SH.hδ₄_lt
  have hfrac_neg : Int.fract (-y + 1 / 4) =
      if t ≤ 1 / 2 then 1 / 2 - t else 3 / 2 - t := by
    have hsum : (-y + 1 / 4) - (1 / 2 - t) = (-(⌊y + 1 / 4⌋ : ℤ) : ℝ) := by
      unfold t Int.fract; ring
    by_cases hle : t ≤ 1 / 2
    · rw [if_pos hle]
      by_cases h0 : t = 0
      · have heq : -y + 1 / 4 = 1 / 2 + ((-⌊y + 1 / 4⌋ : ℤ) : ℝ) := by push_cast; linarith
        rw [h0, sub_zero, heq, Int.fract_add_intCast]
        rw [Int.fract_eq_self]; norm_num
      · have h1 : 0 ≤ 1 / 2 - t := by linarith
        have h2 : 1 / 2 - t < 1 := by linarith
        have heq : -y + 1 / 4 = (1 / 2 - t) + ((-⌊y + 1 / 4⌋ : ℤ) : ℝ) := by push_cast; linarith
        rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h1, h2⟩]
    · push Not at hle
      rw [if_neg (not_le.mpr hle)]
      have h1 : 0 ≤ 3 / 2 - t := by linarith
      have h2 : 3 / 2 - t < 1 := by linarith
      have heq : -y + 1 / 4 = (3 / 2 - t) + ((-(⌊y + 1 / 4⌋ : ℤ) - 1 : ℤ) : ℝ) := by
        push_cast; linarith
      rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h1, h2⟩]
  rw [hfrac_neg]
  unfold G_t
  by_cases hc1 : t < SH.δ₀
  · have hle : t ≤ 1 / 2 := by linarith
    rw [if_pos hle, if_pos hc1]
    have hn1 : ¬ (1 / 2 - t < SH.δ₀) := by linarith
    by_cases ht0' : t = 0
    · rw [ht0']
      have hn1' : ¬ (1 / 2 - (0 : ℝ) < SH.δ₀) := by linarith
      have hn2 : ¬ (1 / 2 - (0 : ℝ) ≤ 1 / 2 - SH.δ₀) := by linarith
      have hp3 : 1 / 2 - (0 : ℝ) < 1 / 2 + SH.δ₀ := by linarith
      rw [if_neg hn1', if_neg hn2, if_pos hp3]
      have hgl := neck2_glide_neck1 C SH x 0
      have h1 : (neck1XY C SH (x + 1) (1 / 2 - 0 - 1 / 2)).1 = (neck2XY C SH x 0).1 := by
        simpa using (congrArg Prod.fst hgl).symm
      have h2 : (neck1XY C SH (x + 1) (1 / 2 - 0 - 1 / 2)).2 = -(neck2XY C SH x 0).2 := by
        have hs := congrArg Prod.snd hgl; dsimp at hs; simpa using neg_eq_iff_eq_neg.mp hs.symm
      exact Prod.ext h1 h2
    · have hn2 : ¬ (1 / 2 - t ≤ 1 / 2 - SH.δ₀) := by linarith
      have hp3 : 1 / 2 - t < 1 / 2 + SH.δ₀ := by linarith
      rw [if_neg hn1, if_neg hn2, if_pos hp3]
      have hgl := neck2_glide_neck1 C SH x t
      have hsub : (1 / 2 - t) - 1 / 2 = -t := by ring
      rw [hsub]
      exact Prod.ext (congrArg Prod.fst hgl).symm
        (by have hs := congrArg Prod.snd hgl; dsimp at hs; exact neg_eq_iff_eq_neg.mp hs.symm)
  · push Not at hc1
    by_cases hc2 : t ≤ 1 / 2 - SH.δ₀
    · have hle : t ≤ 1 / 2 := by linarith
      rw [if_pos hle, if_neg (not_lt.mpr hc1), if_pos hc2]
      have hn1 : ¬ (1 / 2 - t < SH.δ₀) := by linarith
      have hp2 : 1 / 2 - t ≤ 1 / 2 - SH.δ₀ := by linarith
      rw [if_neg hn1, if_pos hp2]
      exact regionAXY_glide C SH x t hc1 hc2
    · push Not at hc2
      by_cases hc3 : t < 1 / 2 + SH.δ₀
      · rw [if_neg (not_lt.mpr hc1), if_neg (not_le.mpr hc2), if_pos hc3]
        by_cases hle : t ≤ 1 / 2
        · rw [if_pos hle]
          have hp1 : 1 / 2 - t < SH.δ₀ := by linarith
          rw [if_pos hp1]
          have hgl := neck2_glide_neck1 C SH (x + 1) (1 / 2 - t)
          have hsub : -(1 / 2 - t) = t - 1 / 2 := by ring
          have hx2 : (x + 1 + 1) / 2 - 1 / 2 = (x / 2 - 1 / 2) + 1 := by ring
          have hper1 : neck1XY C SH (x + 1 + 1) (t - 1 / 2) = neck1XY C SH x (t - 1 / 2) := by
            simp only [neck1XY, hx2, C.tubeMap_per]
          rw [hsub, hper1] at hgl
          exact hgl
        · push Not at hle
          rw [if_neg (not_le.mpr hle)]
          have hn1 : ¬ (3 / 2 - t < SH.δ₀) := by linarith
          have hn2 : ¬ (3 / 2 - t ≤ 1 / 2 - SH.δ₀) := by linarith
          have hn3 : ¬ (3 / 2 - t < 1 / 2 + SH.δ₀) := by linarith
          have hn4 : ¬ (3 / 2 - t ≤ 1 - SH.δ₀) := by linarith
          rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4]
          have hsub1 : (3 / 2 - t) - 1 = 1 / 2 - t := by ring
          rw [hsub1]
          have hgl := neck2_glide_neck1 C SH (x + 1) (1 / 2 - t)
          have hsub : -(1 / 2 - t) = t - 1 / 2 := by ring
          have hx2 : (x + 1 + 1) / 2 - 1 / 2 = (x / 2 - 1 / 2) + 1 := by ring
          have hper1 : neck1XY C SH (x + 1 + 1) (t - 1 / 2) = neck1XY C SH x (t - 1 / 2) := by
            simp only [neck1XY, hx2, C.tubeMap_per]
          rw [hsub, hper1] at hgl
          exact hgl
      · push Not at hc3
        have hgt : ¬ (t ≤ 1 / 2) := by linarith
        rw [if_neg hgt, if_neg (not_lt.mpr hc1), if_neg (not_le.mpr hc2), if_neg (not_lt.mpr hc3)]
        by_cases hc4 : t ≤ 1 - SH.δ₀
        · rw [if_pos hc4]
          have hn1 : ¬ (3 / 2 - t < SH.δ₀) := by linarith
          have hn2 : ¬ (3 / 2 - t ≤ 1 / 2 - SH.δ₀) := by linarith
          have hn3 : ¬ (3 / 2 - t < 1 / 2 + SH.δ₀) := by linarith
          have hp4 : 3 / 2 - t ≤ 1 - SH.δ₀ := by linarith
          rw [if_neg hn1, if_neg hn2, if_neg hn3, if_pos hp4]
          have hsub : 1 - (3 / 2 - t) = 1 / 2 - (1 - t) := by ring
          rw [hsub, regionAXY_glide C SH x (1 - t) (by linarith) (by linarith)]
          simp [rotZ]
        · push Not at hc4
          rw [if_neg (not_le.mpr hc4)]
          have hn1 : ¬ (3 / 2 - t < SH.δ₀) := by linarith
          have hn2 : ¬ (3 / 2 - t ≤ 1 / 2 - SH.δ₀) := by linarith
          have hp3 : 3 / 2 - t < 1 / 2 + SH.δ₀ := by linarith
          rw [if_neg hn1, if_neg hn2, if_pos hp3]
          have hsub : (3 / 2 - t) - 1 / 2 = -(t - 1) := by ring
          rw [hsub]
          have hgl := neck2_glide_neck1 C SH x (t - 1)
          exact Prod.ext (congrArg Prod.fst hgl).symm
            (by have hs := congrArg Prod.snd hgl; dsimp at hs; exact neg_eq_iff_eq_neg.mp hs.symm)

private lemma neck1_local_props (hφ0 : 0 < φ) (x τ : ℝ) (hτ : |τ| < SH.δ₀) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) ∧
    (neck1XY C SH x τ).2 ≠ 0 ∧
    LinearIndependent ℝ ![fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (1, 0),
      fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (0, 1)] ∧
    (let dx := fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (1, 0)
     let dy := fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (0, 1)
     (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0) := by
  have hδ0 := SH.hδ₀
  have hQrad : 0 < 1 - 2 * C.κ (x / 2 - 1 / 2) *
      (0 + (1 / 2) * C.κ (x / 2 - 1 / 2) * C.L *
        ((neckCurve C.L SH.δ₀ φ τ).re ^ 2 + (neckCurve C.L SH.δ₀ φ τ).im ^ 2)) / C.L := by
    have hsq : (neckCurve C.L SH.δ₀ φ τ).re ^ 2 + (neckCurve C.L SH.δ₀ φ τ).im ^ 2 =
        (neckRad C.L SH.δ₀ τ) ^ 2 := by
      have h1 : Complex.normSq (neckCurve C.L SH.δ₀ φ τ) = (neckRad C.L SH.δ₀ τ) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, norm_neckCurve C.hL hδ0]
      simpa [Complex.normSq_apply, sq] using h1
    rw [zero_add, hsq]
    exact lt_of_lt_of_le (by norm_num) (SH.TD.PB.hrad_ge _ _
      ((SH.hneck_Q (x / 2 - 1 / 2) τ hτ.le).le.trans (by linarith [SH.TD.PB.hQ₀])))
  have hnc_cd : ContDiff ℝ ∞ (neckCurve C.L SH.δ₀ φ) := contDiff_neckCurve hδ0
  have hu_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 / 2 - 1 / 2) :=
    (contDiff_fst.div_const 2).sub contDiff_const
  have hx_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (neckCurve C.L SH.δ₀ φ p.2).re) :=
    Complex.reCLM.contDiff.comp (hnc_cd.comp contDiff_snd)
  have hy_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (neckCurve C.L SH.δ₀ φ p.2).im) :=
    Complex.imCLM.contDiff.comp (hnc_cd.comp contDiff_snd)
  have hQ_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      0 + (1 / 2) * C.κ (p.1 / 2 - 1 / 2) * C.L *
        ((neckCurve C.L SH.δ₀ φ p.2).re ^ 2 + (neckCurve C.L SH.δ₀ φ p.2).im ^ 2)) (x, τ) :=
    contDiffAt_const.add (((contDiffAt_const.mul (C.κ_smooth.contDiffAt.comp (x, τ) hu_cd.contDiffAt)).mul
      contDiffAt_const).mul ((hx_cd.pow 2).add (hy_cd.pow 2)).contDiffAt)
  have h1_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (neck1XY C SH p.1 p.2).1) (x, τ) := by
    change ContDiffAt ℝ ∞ ((fun q : ℝ × ℝ => C.tubePsi q.1 q.2) ∘ fun p : ℝ × ℝ =>
      (p.1 / 2 - 1 / 2, 0 + (1 / 2) * C.κ (p.1 / 2 - 1 / 2) * C.L *
        ((neckCurve C.L SH.δ₀ φ p.2).re ^ 2 + (neckCurve C.L SH.δ₀ φ p.2).im ^ 2))) (x, τ)
    exact (C.tubePsi_contDiffAt hQrad).comp (x, τ) (hu_cd.contDiffAt.prodMk hQ_cd)
  have h2_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (neck1XY C SH p.1 p.2).2) (x, τ) := by
    have hreim : (fun p : ℝ × ℝ => (neck1XY C SH p.1 p.2).2) =
        fun p => C.T (p.1 / 2 - 1 / 2) * neckCurve C.L SH.δ₀ φ p.2 := by
      funext p
      simp only [neck1XY, tubeMap]
      congr 1; rw [mul_comm Complex.I]; exact Complex.re_add_im _
    rw [hreim]
    exact (C.T_smooth.contDiffAt.comp (x, τ) hu_cd.contDiffAt).mul (hnc_cd.contDiffAt.comp (x, τ) contDiffAt_snd)
  refine ⟨h1_cd.prodMk h2_cd, ?_, ?_, ?_⟩
  · simp only [neck1XY, tubeMap]
    have hreim : ((neckCurve C.L SH.δ₀ φ τ).re : ℂ) +
        Complex.I * ((neckCurve C.L SH.δ₀ φ τ).im : ℂ) = neckCurve C.L SH.δ₀ φ τ := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im _
    rw [hreim]
    exact mul_ne_zero (by intro h; have h1 := C.norm_T (x / 2 - 1 / 2); rw [h, norm_zero] at h1; exact zero_ne_one h1)
      (neckCurve_ne_zero C.hL hδ0 τ)
  · rw [linearIndependent_two_iff]
    intro a b hab
    have hlin : fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (a, b) = 0 := by
      have hs : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
      rw [hs, map_add, map_smul, map_smul]; exact hab
    obtain ⟨ePsi, hePsi⟩ := C.tubePsi_fderiv_equiv hQrad
    have ha0 : a = 0 := by
      have h1 : fderiv ℝ (fun p : ℝ × ℝ => (neck1XY C SH p.1 p.2).1) (x, τ) (a, b) = 0 := by
        have hfst := congrArg Prod.fst hlin
        have hp := ((h1_cd.differentiableAt (by simp)).hasFDerivAt.prodMk
          (h2_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        change (fderiv ℝ (fun p : ℝ × ℝ => ((neck1XY C SH p.1 p.2).1, (neck1XY C SH p.1 p.2).2)) (x, τ) (a, b)).1 = 0 at hfst
        rw [hp] at hfst; exact hfst
      have hQdiff := hQ_cd.differentiableAt (by simp)
      have hu_fd : HasFDerivAt (fun p : ℝ × ℝ => p.1 / 2 - 1 / 2)
          ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, τ) :=
        hasFDerivAt_congr_fun
          (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ))
          fun p => by ring
      have hcomp := (hasFDerivAt_congr_fun (hePsi.comp (x, τ) (hu_fd.prodMk hQdiff.hasFDerivAt))
        (g := fun p : ℝ × ℝ => (neck1XY C SH p.1 p.2).1) fun _ => rfl).fderiv
      rw [hcomp] at h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul] at h1
      have h2 := congrArg Prod.fst (ePsi.map_eq_zero_iff.mp h1)
      dsimp at h2; linarith
    subst ha0
    refine ⟨rfl, ?_⟩
    have h2 : fderiv ℝ (fun p : ℝ × ℝ => (neck1XY C SH p.1 p.2).2) (x, τ) (0, b) = 0 := by
      have hsnd := congrArg Prod.snd hlin
      have hp := ((h1_cd.differentiableAt (by simp)).hasFDerivAt.prodMk
        (h2_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      change (fderiv ℝ (fun p : ℝ × ℝ => ((neck1XY C SH p.1 p.2).1, (neck1XY C SH p.1 p.2).2)) (x, τ) (0, b)).2 = 0 at hsnd
      rw [hp] at hsnd; exact hsnd
    have hline : HasDerivAt (fun s => (neck1XY C SH x s).2)
        (fderiv ℝ (fun p : ℝ × ℝ => (neck1XY C SH p.1 p.2).2) (x, τ) (0, 1)) τ :=
      hasDerivAt_snd_line (h2_cd.differentiableAt (by simp))
    have hdirect : HasDerivAt (fun s => (neck1XY C SH x s).2)
        (C.T (x / 2 - 1 / 2) * deriv (neckCurve C.L SH.δ₀ φ) τ) τ := by
      have hreim : (fun s => (neck1XY C SH x s).2) =
          fun s => C.T (x / 2 - 1 / 2) * neckCurve C.L SH.δ₀ φ s := by
        funext s; simp only [neck1XY, tubeMap]; congr 1
        rw [mul_comm Complex.I]; exact Complex.re_add_im _
      rw [hreim]
      exact ((hnc_cd.differentiable (by simp) τ).hasDerivAt).const_mul (C.T (x / 2 - 1 / 2))
    have hsm : fderiv ℝ (fun p : ℝ × ℝ => (neck1XY C SH p.1 p.2).2) (x, τ) (0, b) =
        b • (C.T (x / 2 - 1 / 2) * deriv (neckCurve C.L SH.δ₀ φ) τ) := by
      have hs : ((0, b) : ℝ × ℝ) = b • (0, 1) := by ext <;> simp
      rw [hs, map_smul, hline.unique hdirect]
    rw [hsm, Complex.real_smul] at h2
    have hne : C.T (x / 2 - 1 / 2) * deriv (neckCurve C.L SH.δ₀ φ) τ ≠ 0 :=
      mul_ne_zero (by intro h; have h1 := C.norm_T (x / 2 - 1 / 2); rw [h, norm_zero] at h1; exact zero_ne_one h1)
        (deriv_neckCurve_ne_zero C.hL hδ0 hφ0 τ)
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)
  · have hpull := C.tubeMap_symp_pullback
      (hu := hu_cd.differentiable (by simp) (x, τ))
      (hp := differentiableAt_const (0 : ℝ))
      (hx := hx_cd.differentiable (by simp) (x, τ))
      (hy := hy_cd.differentiable (by simp) (x, τ)) hQrad
    dsimp only at hpull ⊢
    change (starRingEnd ℂ (fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (1, 0)).1 *
        (fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (0, 1)).1 +
      starRingEnd ℂ (fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (1, 0)).2 *
        (fderiv ℝ (fun p : ℝ × ℝ => neck1XY C SH p.1 p.2) (x, τ) (0, 1)).2).im = 0
    simp only [neck1XY]
    rw [hpull]
    have hp1 : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) (x, τ) (1, 0) = 0 := by simp
    have hp2 : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) (x, τ) (0, 1) = 0 := by simp
    have hx1 : fderiv ℝ (fun p : ℝ × ℝ => (neckCurve C.L SH.δ₀ φ p.2).re) (x, τ) (1, 0) = 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => (neckCurve C.L SH.δ₀ φ τ).re)
          (fderiv ℝ (fun p : ℝ × ℝ => (neckCurve C.L SH.δ₀ φ p.2).re) (x, τ) (1, 0)) x :=
        hasDerivAt_fst_line (hx_cd.differentiable (by simp) (x, τ))
      exact h1.unique (hasDerivAt_const x _)
    have hy1 : fderiv ℝ (fun p : ℝ × ℝ => (neckCurve C.L SH.δ₀ φ p.2).im) (x, τ) (1, 0) = 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => (neckCurve C.L SH.δ₀ φ τ).im)
          (fderiv ℝ (fun p : ℝ × ℝ => (neckCurve C.L SH.δ₀ φ p.2).im) (x, τ) (1, 0)) x :=
        hasDerivAt_fst_line (hy_cd.differentiable (by simp) (x, τ))
      exact h1.unique (hasDerivAt_const x _)
    rw [hp1, hp2, hx1, hy1]; ring

private lemma comp_aff_local_props (p₀ : ℝ × ℝ)
    {H : ℝ × ℝ → ℂ × ℂ} {a s c1 c2 : ℝ} (ha : a ≠ 0) (hs : s ≠ 0)
    (hH_cd : ContDiffAt ℝ ∞ H (a * p₀.1 + c1, s * p₀.2 + c2))
    (hH_ne : (H (a * p₀.1 + c1, s * p₀.2 + c2)).2 ≠ 0)
    (hH_imm : LinearIndependent ℝ ![fderiv ℝ H (a * p₀.1 + c1, s * p₀.2 + c2) (1, 0),
      fderiv ℝ H (a * p₀.1 + c1, s * p₀.2 + c2) (0, 1)])
    (hH_lag : let dx := fderiv ℝ H (a * p₀.1 + c1, s * p₀.2 + c2) (1, 0)
      let dy := fderiv ℝ H (a * p₀.1 + c1, s * p₀.2 + c2) (0, 1)
      (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0)
    (hrot : Bool)
    (hev : G C SH =ᶠ[𝓝 p₀] fun p =>
      if hrot then rotZ (φ := φ) (H (a * p.1 + c1, s * p.2 + c2))
      else H (a * p.1 + c1, s * p.2 + c2)) :
    ContDiffAt ℝ ∞ (G C SH) p₀ ∧
    (G C SH p₀).2 ≠ 0 ∧
    LinearIndependent ℝ ![fderiv ℝ (G C SH) p₀ (1, 0), fderiv ℝ (G C SH) p₀ (0, 1)] ∧
    (let dx := fderiv ℝ (G C SH) p₀ (1, 0)
     let dy := fderiv ℝ (G C SH) p₀ (0, 1)
     (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0) := by
  let aff : ℝ × ℝ → ℝ × ℝ := fun p => (a * p.1 + c1, s * p.2 + c2)
  have haff_cd : ContDiff ℝ ∞ aff :=
    ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
      ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have haff_fd : HasFDerivAt aff
      (cleOfTwoByTwo (a := a) (b := 0) (c := 0) (d := s) (by simp [mul_ne_zero ha hs]) :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => a * p.1 + c1)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul a).add_const c1
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => s * p.2 + c2)
        (s • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul s).add_const c2
    exact hasFDerivAt_congr_clm (h1.prodMk h2) fun ⟨u, v⟩ => by simp [cleOfTwoByTwo]
  have hHaff_cd : ContDiffAt ℝ ∞ (fun p => H (aff p)) p₀ := hH_cd.comp p₀ haff_cd.contDiffAt
  have hHaff_fd : fderiv ℝ (fun p => H (aff p)) p₀ =
      (fderiv ℝ H (aff p₀)).comp
        (cleOfTwoByTwo (a := a) (b := 0) (c := 0) (d := s) (by simp [mul_ne_zero ha hs]) :
          (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    ((hH_cd.differentiableAt (by simp)).hasFDerivAt.comp p₀ haff_fd).fderiv
  have hdx_eq : fderiv ℝ (fun p => H (aff p)) p₀ (1, 0) = a • fderiv ℝ H (aff p₀) (1, 0) := by
    rw [hHaff_fd]; simp only [ContinuousLinearMap.comp_apply]
    change fderiv ℝ H (aff p₀) (a * 1 + 0 * 0, 0 * 1 + s * 0) = _
    have : ((a * 1 + 0 * 0, 0 * 1 + s * 0) : ℝ × ℝ) = a • (1, 0) := by ext <;> simp
    rw [this, map_smul]
  have hdy_eq : fderiv ℝ (fun p => H (aff p)) p₀ (0, 1) = s • fderiv ℝ H (aff p₀) (0, 1) := by
    rw [hHaff_fd]; simp only [ContinuousLinearMap.comp_apply]
    change fderiv ℝ H (aff p₀) (a * 0 + 0 * 1, 0 * 0 + s * 1) = _
    have : ((a * 0 + 0 * 1, 0 * 0 + s * 1) : ℝ × ℝ) = s • (0, 1) := by ext <;> simp
    rw [this, map_smul]
  have hval0 : G C SH p₀ =
      if hrot then rotZ (φ := φ) (H (aff p₀)) else H (aff p₀) := hev.self_of_nhds
  cases hrot
  · simp only [Bool.false_eq_true, ↓reduceIte] at hev hval0
    refine ⟨hHaff_cd.congr_of_eventuallyEq hev, by rwa [hval0], ?_, ?_⟩
    · rw [hev.fderiv_eq, hdx_eq, hdy_eq, linearIndependent_two_iff]
      intro u v huv
      have hli := (linearIndependent_two_iff _ _).mp hH_imm (u * a) (v * s)
        (by simpa [smul_smul] using huv)
      exact ⟨(mul_eq_zero.mp hli.1).resolve_right ha, (mul_eq_zero.mp hli.2).resolve_right hs⟩
    · dsimp only
      rw [hev.fderiv_eq, hdx_eq, hdy_eq]
      simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal]
      have heq : ((a : ℂ) * starRingEnd ℂ (fderiv ℝ H (aff p₀) (1, 0)).1) *
          ((s : ℂ) * (fderiv ℝ H (aff p₀) (0, 1)).1) +
          ((a : ℂ) * starRingEnd ℂ (fderiv ℝ H (aff p₀) (1, 0)).2) *
          ((s : ℂ) * (fderiv ℝ H (aff p₀) (0, 1)).2) =
          ((a * s : ℝ) : ℂ) * (starRingEnd ℂ (fderiv ℝ H (aff p₀) (1, 0)).1 *
            (fderiv ℝ H (aff p₀) (0, 1)).1 +
            starRingEnd ℂ (fderiv ℝ H (aff p₀) (1, 0)).2 *
            (fderiv ℝ H (aff p₀) (0, 1)).2) := by push_cast; ring
      rw [heq, Complex.im_ofReal_mul, hH_lag, mul_zero]
  · simp only [↓reduceIte] at hev hval0
    have hrot_cd : ContDiffAt ℝ ∞ (fun p => rotZ (φ := φ) (H (aff p))) p₀ :=
      (rotZ_cle (φ := φ)).contDiff.contDiffAt.comp p₀ hHaff_cd
    have hrot_fd : fderiv ℝ (fun p => rotZ (φ := φ) (H (aff p))) p₀ =
        ((rotZ_cle (φ := φ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))).comp (fderiv ℝ (fun p => H (aff p)) p₀) :=
      ((rotZ_cle (φ := φ)).hasFDerivAt.comp p₀ (hHaff_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    refine ⟨hrot_cd.congr_of_eventuallyEq hev, ?_, ?_, ?_⟩
    · rw [hval0]; simp only [rotZ]
      exact mul_ne_zero (by intro h; have := norm_ζ (φ := φ); simp [h] at this) hH_ne
    · rw [hev.fderiv_eq, hrot_fd]
      simp only [ContinuousLinearMap.comp_apply, hdx_eq, hdy_eq, map_smul]
      rw [linearIndependent_two_iff]
      intro u v huv
      have hli0 : u • (a • fderiv ℝ H (aff p₀) (1, 0)) + v • (s • fderiv ℝ H (aff p₀) (0, 1)) = 0 := by
        apply (rotZ_cle (φ := φ)).injective
        simpa [map_add, map_smul, map_zero] using huv
      have hli := (linearIndependent_two_iff _ _).mp hH_imm (u * a) (v * s)
        (by simpa [smul_smul] using hli0)
      exact ⟨(mul_eq_zero.mp hli.1).resolve_right ha, (mul_eq_zero.mp hli.2).resolve_right hs⟩
    · dsimp only
      rw [hev.fderiv_eq, hrot_fd]
      simp only [ContinuousLinearMap.comp_apply, hdx_eq, hdy_eq]
      change (starRingEnd ℂ (rotZ (φ := φ) (a • fderiv ℝ H (aff p₀) (1, 0))).1 *
          (rotZ (φ := φ) (s • fderiv ℝ H (aff p₀) (0, 1))).1 +
        starRingEnd ℂ (rotZ (φ := φ) (a • fderiv ℝ H (aff p₀) (1, 0))).2 *
          (rotZ (φ := φ) (s • fderiv ℝ H (aff p₀) (0, 1))).2).im = 0
      rw [rotZ_symp]
      simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal]
      have heq : ((a : ℂ) * starRingEnd ℂ (fderiv ℝ H (aff p₀) (1, 0)).1) *
          ((s : ℂ) * (fderiv ℝ H (aff p₀) (0, 1)).1) +
          ((a : ℂ) * starRingEnd ℂ (fderiv ℝ H (aff p₀) (1, 0)).2) *
          ((s : ℂ) * (fderiv ℝ H (aff p₀) (0, 1)).2) =
          ((a * s : ℝ) : ℂ) * (starRingEnd ℂ (fderiv ℝ H (aff p₀) (1, 0)).1 *
            (fderiv ℝ H (aff p₀) (0, 1)).1 +
            starRingEnd ℂ (fderiv ℝ H (aff p₀) (1, 0)).2 *
            (fderiv ℝ H (aff p₀) (0, 1)).2) := by push_cast; ring
      rw [heq, Complex.im_ofReal_mul, hH_lag, mul_zero]

private lemma G_A_ne0_local (u v : ℝ) (hv0 : 0 < |v|) (hv4 : |v| < SH.δ₄) :
    (SH.G_A u v).2 ≠ 0 := by
  have hδ4 := SH.hδ₄_lt
  by_cases hv3 : |v| ≤ SH.δ₃
  · rw [SH.hG_A_def]; simp only [tubeMap]
    refine mul_ne_zero (by intro h; have := C.norm_T (SH.U_t u v); simp [h] at this) ?_
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at hre
    have hlb := (SH.hX_t_sign u v hv3).2.2
    rw [hre, abs_zero] at hlb
    nlinarith [C.hL]
  · push Not at hv3
    rw [SH.hG_A_outer u v hv3.le hv4]
    dsimp only
    intro h0
    have heq : C.α (u + v) = C.α (u - v) := by
      have h1 := congrArg (· * (2 : ℂ)) h0
      simp only [div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), zero_mul] at h1
      exact sub_eq_zero.mp h1
    obtain ⟨m, hm⟩ := (C.hα_inj _ _).mp heq
    have h2v : 2 * v = (m : ℝ) := by linarith
    have habs : |(m : ℝ)| < 1 / 4 := by
      rw [← h2v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        rw [abs_of_neg (by linarith)] at habs; linarith
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        rw [abs_of_pos (by linarith)] at habs; linarith
    rw [hm0] at h2v; simp at h2v; simp [h2v] at hv0

private lemma chord_local_props (x t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2,
      (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2)) (x, t) ∧
    ((C.α (x + t) - C.α (x - t)) / 2) ≠ 0 ∧
    LinearIndependent ℝ ![
      fderiv ℝ (fun p : ℝ × ℝ => ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2,
        (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2)) (x, t) (1, 0),
      fderiv ℝ (fun p : ℝ × ℝ => ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2,
        (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2)) (x, t) (0, 1)] ∧
    (let F : ℝ × ℝ → ℂ × ℂ := fun p =>
      ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2, (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2)
     let dx := fderiv ℝ F (x, t) (1, 0)
     let dy := fderiv ℝ F (x, t) (0, 1)
     (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0) := by
  let F : ℝ × ℝ → ℂ × ℂ := fun p =>
    ((C.α (p.1 + p.2) + C.α (p.1 - p.2)) / 2, (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / 2)
  have hF_cd : ContDiff ℝ ∞ F :=
    (((C.hα_smooth.comp (contDiff_fst.add contDiff_snd)).add
      (C.hα_smooth.comp (contDiff_fst.sub contDiff_snd))).div_const 2).prodMk
    (((C.hα_smooth.comp (contDiff_fst.add contDiff_snd)).sub
      (C.hα_smooth.comp (contDiff_fst.sub contDiff_snd))).div_const 2)
  refine ⟨hF_cd.contDiffAt, ?_, ?_, C.chord_map_lagrangian x t⟩
  · intro h0
    have heq : C.α (x + t) = C.α (x - t) := by
      have h1 := congrArg (· * (2 : ℂ)) h0
      simp only [div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), zero_mul] at h1
      exact sub_eq_zero.mp h1
    obtain ⟨m, hm⟩ := (C.hα_inj _ _).mp heq
    have h2t : 2 * t = (m : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_lt : (m : ℝ) < 1 := by linarith
    have : 1 ≤ m := Int.add_one_le_of_lt (by exact_mod_cast hm_pos)
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  · rw [linearIndependent_two_iff]
    intro a b hab
    have hs : HasFDerivAt (fun p : ℝ × ℝ => C.α (p.1 + p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (x + t))) (x, t) :=
      hasFDerivAt_congr_clm
        (((C.hα_smooth.differentiable (by simp) (x + t)).hasDerivAt.hasFDerivAt).comp (x, t)
          ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
        fun ⟨u, v⟩ => by simp [Complex.real_smul]; ring
    have ht : HasFDerivAt (fun p : ℝ × ℝ => C.α (p.1 - p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (x - t))) (x, t) :=
      hasFDerivAt_congr_clm
        (((C.hα_smooth.differentiable (by simp) (x - t)).hasDerivAt.hasFDerivAt).comp (x, t)
          ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
        fun ⟨u, v⟩ => by simp [Complex.real_smul]; ring
    have h1' : HasFDerivAt (fun p : ℝ × ℝ => (C.α (p.1 + p.2) + C.α (p.1 - p.2)) / (2 : ℂ))
        ((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (x + t)) +
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (x - t)))) (x, t) :=
      hasFDerivAt_congr_fun ((hs.add ht).const_smul (1 / 2 : ℝ)) fun p => by
        simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul]; push_cast; ring
    have h2' : HasFDerivAt (fun p : ℝ × ℝ => (C.α (p.1 + p.2) - C.α (p.1 - p.2)) / (2 : ℂ))
        ((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (x + t)) -
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.α (x - t)))) (x, t) :=
      hasFDerivAt_congr_fun ((hs.sub ht).const_smul (1 / 2 : ℝ)) fun p => by
        simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul]; push_cast; ring
    have hF := (hasFDerivAt_congr_fun (h1'.prodMk h2') (g := F) fun _ => rfl).fderiv
    rw [hF] at hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, ContinuousLinearMap.prod_apply,
      smul_apply, add_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Complex.real_smul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hsum : ((a + b : ℝ) : ℂ) * deriv C.α (x + t) = 0 := by
      have := congrArg₂ (· + ·) h1 h2; push_cast at this ⊢; linear_combination this
    have hdiff : ((a - b : ℝ) : ℂ) * deriv C.α (x - t) = 0 := by
      have := congrArg₂ (· - ·) h1 h2; push_cast at this ⊢; linear_combination this
    have hne1 : deriv C.α (x + t) ≠ 0 := by intro h; have := C.hα_speed (x + t); simp [h] at this; linarith [C.hL]
    have hne2 : deriv C.α (x - t) ≠ 0 := by intro h; have := C.hα_speed (x - t); simp [h] at this; linarith [C.hL]
    have hab1 : a + b = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hne1)
    have hab2 : a - b = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne2)
    exact ⟨by linarith, by linarith⟩

private lemma G_local_model_B (p₀ : ℝ × ℝ)
    (c1_hi : Int.fract (p₀.2 + 1 / 4) ≤ 1 - 3 * SH.δ₀ / 4)
    (c5 : 1 / 2 + 3 * SH.δ₀ / 4 ≤ Int.fract (p₀.2 + 1 / 4)) :
    ContDiffAt ℝ ∞ (G C SH) p₀ ∧
    (G C SH p₀).2 ≠ 0 ∧
    LinearIndependent ℝ ![fderiv ℝ (G C SH) p₀ (1, 0), fderiv ℝ (G C SH) p₀ (0, 1)] ∧
    (let dx := fderiv ℝ (G C SH) p₀ (1, 0)
     let dy := fderiv ℝ (G C SH) p₀ (0, 1)
     (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0) := by
  set x₀ := p₀.1; set y₀ := p₀.2
  set k : ℤ := ⌊y₀ + 1 / 4⌋
  set t₀ : ℝ := Int.fract (y₀ + 1 / 4)
  have hy0_eq : y₀ + 1 / 4 - (k : ℝ) = t₀ := rfl
  have hδ0 := SH.hδ₀
  have hδ0_lt := SH.hδ₀_lt
  have hδ3 := SH.hδ₃_lt
  have hδ4 := SH.hδ₄_lt
  have hcomp_aff := @comp_aff_local_props _ C _ SH p₀
  have hG_A_ne0 := G_A_ne0_local C SH
  have hchord_props := chord_local_props C
  have c1 : 3 * SH.δ₀ / 4 ≤ t₀ ∧ t₀ ≤ 1 - 3 * SH.δ₀ / 4 := ⟨by linarith, c1_hi⟩
  have hfr_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, Int.fract (p.2 + 1 / 4) = p.2 + 1 / 4 - (k : ℝ) := by
    have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
        p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith, by linarith⟩))
    filter_upwards [hopen] with p hp
    have : p.2 + 1 / 4 = (p.2 + 1 / 4 - (k : ℝ)) + (k : ℝ) := by ring
    conv_lhs => rw [this]
    rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hp.1.le, hp.2⟩]
  -- Region B (t₀ ∈ [1/2 + 3*δ₀/4, 1 - 3*δ₀/4]): rotZ applied to the mirror of Charts 2, 3, 4!
  by_cases c6 : t₀ < 1 / 2 + (SH.δ₃ + SH.δ₄) / 2
  · -- Mirror of Chart 4: rotZ (G_A(x/2 - 1/2, 1/2 - t)) on (1/2 + δ₀/2, 1/2 + δ₄)
    have hv_lt : |1 / 2 - t₀| < SH.δ₄ := by rw [abs_of_neg (by linarith)]; linarith
    have hv_pos : 0 < |1 / 2 - t₀| := by rw [abs_of_neg (by linarith)]; linarith
    have harg : ((1 / 2 : ℝ) * x₀ + (-1 / 2), (-1 : ℝ) * y₀ + (1 / 4 + (k : ℝ))) =
        (x₀ / 2 - 1 / 2, 1 / 2 - t₀) := by
      exact Prod.ext (by ring) (by linarith [hy0_eq])
    refine hcomp_aff (H := fun q : ℝ × ℝ => SH.G_A q.1 q.2)
      (a := 1 / 2) (s := -1) (c1 := -1 / 2) (c2 := 1 / 4 + (k : ℝ)) (by norm_num) (by norm_num)
      (harg ▸ SH.hG_A_cd (x₀ / 2 - 1 / 2) (1 / 2 - t₀) hv_lt)
      (harg ▸ hG_A_ne0 (x₀ / 2 - 1 / 2) (1 / 2 - t₀) hv_pos hv_lt)
      (harg ▸ SH.hG_A_imm (x₀ / 2 - 1 / 2) (1 / 2 - t₀) hv_lt)
      (harg ▸ SH.hG_A_lag (x₀ / 2 - 1 / 2) (1 / 2 - t₀) hv_lt) true ?_
    simp only [↓reduceIte]
    have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
        p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (1 / 2 + SH.δ₀ / 2) (1 / 2 + SH.δ₄) :=
      ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith, by linarith⟩))
    filter_upwards [hfr_nhds, hopen] with p hfr hp
    simp only [G, hfr, G_t]
    set t := p.2 + 1 / 4 - (k : ℝ)
    have heq1 : (1 / 2 : ℝ) * p.1 + (-1 / 2) = p.1 / 2 - 1 / 2 := by ring
    have heq2 : (-1 : ℝ) * p.2 + (1 / 4 + (k : ℝ)) = 1 / 2 - t := by simp [t]; ring
    rw [heq1, heq2, if_neg (by linarith [hp.1]), if_neg (by linarith [hp.1])]
    by_cases hlt0 : t < 1 / 2 + SH.δ₀
    · rw [if_pos hlt0]; exact neck1_eq_rotZ_G_A_right C SH p.1 t hp.1.le hlt0.le
    · push Not at hlt0
      rw [if_neg (not_lt.mpr hlt0), if_pos (by linarith [hp.2]), regionAXY,
        if_neg (by linarith [hp.2])]
      by_cases hle : 1 - t ≤ 1 / 2 - SH.δ₃
      · rw [if_pos hle]
        have heq_sub : 1 / 2 - t = (1 - t) - 1 / 2 := by ring
        rw [heq_sub, G_A_right_eq_chord C SH p.1 (1 - t) (by linarith [hp.2]) hle]
      · rw [if_neg hle]
        have heq_sub : (1 - t) - 1 / 2 = 1 / 2 - t := by ring
        rw [heq_sub]
  · push Not at c6
    by_cases c7 : t₀ ≤ 1 - (SH.δ₃ + SH.δ₄) / 2
    · -- Mirror of Chart 3: rotZ (chordXY x (1 - t)) on (1/2 + δ₃, 1 - δ₃)
      have hcp := hchord_props (x₀ / 2) (1 - t₀) (by linarith) (by linarith)
      have harg : ((1 / 2 : ℝ) * x₀ + 0, (-1 : ℝ) * y₀ + (3 / 4 + (k : ℝ))) =
          (x₀ / 2, 1 - t₀) := by
        exact Prod.ext (by ring) (by linarith [hy0_eq])
      refine hcomp_aff (H := fun q : ℝ × ℝ =>
          ((C.α (q.1 + q.2) + C.α (q.1 - q.2)) / 2, (C.α (q.1 + q.2) - C.α (q.1 - q.2)) / 2))
        (a := 1 / 2) (s := -1) (c1 := 0) (c2 := 3 / 4 + (k : ℝ)) (by norm_num) (by norm_num)
        (harg ▸ hcp.1) (harg ▸ hcp.2.1) (harg ▸ hcp.2.2.1) (harg ▸ hcp.2.2.2) true ?_
      simp only [↓reduceIte]
      have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
          p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (1 / 2 + SH.δ₃) (1 - SH.δ₃) :=
        ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith, by linarith⟩))
      filter_upwards [hfr_nhds, hopen] with p hfr hp
      simp only [G, hfr, G_t]
      set t := p.2 + 1 / 4 - (k : ℝ)
      rw [if_neg (by linarith [hp.1]), if_neg (by linarith [hp.1]),
        if_neg (by linarith [hp.1]), if_pos (by linarith [hp.2]), regionAXY,
        if_neg (by linarith [hp.2]), if_pos (by linarith [hp.1])]
      simp only [chordXY]
      have heq1 : (1 / 2 : ℝ) * p.1 + 0 = p.1 / 2 := by ring
      have heq2 : (-1 : ℝ) * p.2 + (3 / 4 + (k : ℝ)) = 1 - t := by simp [t]; ring
      rw [heq1, heq2]
    · push Not at c7
      -- Mirror of Chart 2: rotZ (G_A(x/2, 1 - t)) on (1 - δ₄, 1 - δ₀/2)
      have hv_lt : |1 - t₀| < SH.δ₄ := by rw [abs_of_pos (by linarith [c1.2])]; linarith
      have hv_pos : 0 < |1 - t₀| := by rw [abs_of_pos (by linarith [c1.2])]; linarith [c1.2]
      have harg : ((1 / 2 : ℝ) * x₀ + 0, (-1 : ℝ) * y₀ + (3 / 4 + (k : ℝ))) =
          (x₀ / 2, 1 - t₀) := by
        exact Prod.ext (by ring) (by linarith [hy0_eq])
      refine hcomp_aff (H := fun q : ℝ × ℝ => SH.G_A q.1 q.2)
        (a := 1 / 2) (s := -1) (c1 := 0) (c2 := 3 / 4 + (k : ℝ)) (by norm_num) (by norm_num)
        (harg ▸ SH.hG_A_cd (x₀ / 2) (1 - t₀) hv_lt)
        (harg ▸ hG_A_ne0 (x₀ / 2) (1 - t₀) hv_pos hv_lt)
        (harg ▸ SH.hG_A_imm (x₀ / 2) (1 - t₀) hv_lt)
        (harg ▸ SH.hG_A_lag (x₀ / 2) (1 - t₀) hv_lt) true ?_
      simp only [↓reduceIte]
      have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
          p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (1 - SH.δ₄) (1 - SH.δ₀ / 2) :=
        ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith, by linarith [c1.2]⟩))
      filter_upwards [hfr_nhds, hopen] with p hfr hp
      simp only [G, hfr, G_t]
      set t := p.2 + 1 / 4 - (k : ℝ)
      have heq1 : (1 / 2 : ℝ) * p.1 + 0 = p.1 / 2 := by ring
      have heq2 : (-1 : ℝ) * p.2 + (3 / 4 + (k : ℝ)) = 1 - t := by simp [t]; ring
      rw [heq1, heq2, if_neg (by linarith [hp.1]), if_neg (by linarith [hp.1]),
        if_neg (by linarith [hp.1])]
      by_cases hle0 : t ≤ 1 - SH.δ₀
      · rw [if_pos hle0, regionAXY]
        by_cases hlt3 : 1 - t < SH.δ₃
        · rw [if_pos hlt3]
        · push Not at hlt3
          rw [if_neg (not_lt.mpr hlt3), if_pos (by linarith [hp.1])]
          exact congrArg (rotZ (φ := φ)) (SH.hG_A_outer (p.1 / 2) (1 - t)
            (by rw [abs_of_pos (by linarith [hp.2])]; exact hlt3)
            (by rw [abs_of_pos (by linarith [hp.2])]; linarith [hp.1])).symm
      · push Not at hle0
        rw [if_neg (not_le.mpr hle0)]
        exact neck2_eq_rotZ_G_A_left C SH p.1 t hle0.le hp.2.le

/-- Local representation lemma: near every `(x₀, y₀) ∈ ℝ × ℝ`, `G` agrees identically on a
neighborhood with one of the smooth Lagrangian immersion building blocks! -/
private lemma G_local_model (hφ0 : 0 < φ) (_hφpi : φ < Real.pi) (p₀ : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (G C SH) p₀ ∧
    (G C SH p₀).2 ≠ 0 ∧
    LinearIndependent ℝ ![fderiv ℝ (G C SH) p₀ (1, 0), fderiv ℝ (G C SH) p₀ (0, 1)] ∧
    (let dx := fderiv ℝ (G C SH) p₀ (1, 0)
     let dy := fderiv ℝ (G C SH) p₀ (0, 1)
     (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0) := by
  set x₀ := p₀.1; set y₀ := p₀.2
  set k : ℤ := ⌊y₀ + 1 / 4⌋
  set t₀ : ℝ := Int.fract (y₀ + 1 / 4)
  have ht0_ge : 0 ≤ t₀ := Int.fract_nonneg _
  have ht0_lt : t₀ < 1 := Int.fract_lt_one _
  have hy0_eq : y₀ + 1 / 4 - (k : ℝ) = t₀ := rfl
  have hδ0 := SH.hδ₀
  have hδ0_lt := SH.hδ₀_lt
  have hδ3 := SH.hδ₃_lt
  have hδ4 := SH.hδ₄_lt
  have hneck1_props := neck1_local_props C SH hφ0
  have hcomp_aff := @comp_aff_local_props _ C _ SH p₀
  have hG_A_ne0 := G_A_ne0_local C SH
  have hchord_props := chord_local_props C
  -- Case split on t₀ ∈ [0, 1) into 8 open overlapping charts covering [0, 1)!
  by_cases c1 : t₀ < 3 * SH.δ₀ / 4 ∨ 1 - 3 * SH.δ₀ / 4 < t₀
  · -- Chart 1: Neck 2 around t = 0 / 1!
    -- Note neck2XY(x, τ) = ((neck1XY(x+1, -τ)).1, -(neck1XY(x+1, -τ)).2), which is linear equiv of neck1XY!
    set m : ℤ := if t₀ < 3 * SH.δ₀ / 4 then k else k + 1
    set τ₀ : ℝ := y₀ + 1 / 4 - (m : ℝ)
    have hτ0 : |τ₀| < SH.δ₀ := by
      rcases c1 with hlt | hgt
      · have hm : m = k := if_pos hlt
        rw [show τ₀ = t₀ by simp only [τ₀, hm]; exact hy0_eq]
        rw [abs_of_nonneg ht0_ge]; linarith
      · have hnot : ¬ (t₀ < 3 * SH.δ₀ / 4) := by linarith
        have hm : m = k + 1 := if_neg hnot
        have hτeq : τ₀ = t₀ - 1 := by simp only [τ₀, hm]; push_cast; linarith [hy0_eq]
        rw [hτeq, abs_of_neg (by linarith)]; linarith
    have hev : G C SH =ᶠ[𝓝 p₀] fun p =>
        ((neck1XY C SH (p.1 + 1) (-(p.2 + 1 / 4 - (m : ℝ)))).1,
         -(neck1XY C SH (p.1 + 1) (-(p.2 + 1 / 4 - (m : ℝ)))).2) := by
      have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.2 + 1 / 4 - (m : ℝ)| < SH.δ₀ :=
        ((continuous_snd.add continuous_const).sub continuous_const).abs.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds hτ0)
      filter_upwards [hopen] with p hp
      rw [← neck2_glide_neck1]
      set τ := p.2 + 1 / 4 - (m : ℝ)
      have hτ_lt : -SH.δ₀ < τ ∧ τ < SH.δ₀ := abs_lt.mp hp
      simp only [G, G_t]
      by_cases hτ0' : 0 ≤ τ
      · have hfr : Int.fract (p.2 + 1 / 4) = τ := by
          have : p.2 + 1 / 4 = τ + (m : ℝ) := by simp [τ]
          rw [this, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hτ0', by linarith⟩]
        rw [hfr, if_pos hτ_lt.2]
      · push Not at hτ0'
        have hfr : Int.fract (p.2 + 1 / 4) = τ + 1 := by
          have : p.2 + 1 / 4 = (τ + 1) + ((m - 1 : ℤ) : ℝ) := by push_cast; simp only [τ]; ring
          rw [this, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr]
        have hn1 : ¬ (τ + 1 < SH.δ₀) := by linarith
        have hn2 : ¬ (τ + 1 ≤ 1 / 2 - SH.δ₀) := by linarith
        have hn3 : ¬ (τ + 1 < 1 / 2 + SH.δ₀) := by linarith
        have hn4 : ¬ (τ + 1 ≤ 1 - SH.δ₀) := by linarith
        rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4]
        simp
    -- Flip sign of 2nd coord on neck1XY preserves all 4 properties:
    let neg2 : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
      { toFun := fun z => (z.1, -z.2)
        invFun := fun z => (z.1, -z.2)
        map_add' := fun a b => by ext <;> simp; ring
        map_smul' := fun r a => by ext <;> simp
        left_inv := fun a => by ext <;> simp
        right_inv := fun a => by ext <;> simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hnp := hneck1_props (x₀ + 1) (-τ₀) (by simpa using hτ0)
    -- Apply hcomp_aff to H = neg2 ∘ neck1XY with a = 1, s = -1, c1 = 1, c2 = m - 1/4!
    let H : ℝ × ℝ → ℂ × ℂ := fun q => neg2 (neck1XY C SH q.1 q.2)
    have hH_cd : ContDiffAt ℝ ∞ H (1 * x₀ + 1, (-1) * y₀ + ((m : ℝ) - 1 / 4)) := by
      have harg : (1 * x₀ + 1, (-1) * y₀ + ((m : ℝ) - 1 / 4)) = (x₀ + 1, -τ₀) :=
        Prod.ext (by ring) (by simp only [τ₀]; ring)
      rw [harg]
      exact neg2.contDiff.contDiffAt.comp (x₀ + 1, -τ₀) hnp.1
    have hH_fd : fderiv ℝ H (x₀ + 1, -τ₀) =
        (neg2 : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)).comp (fderiv ℝ (fun q : ℝ × ℝ => neck1XY C SH q.1 q.2) (x₀ + 1, -τ₀)) :=
      (neg2.hasFDerivAt.comp (x₀ + 1, -τ₀) (hnp.1.differentiableAt (by simp)).hasFDerivAt).fderiv
    have harg : (1 * x₀ + 1, (-1) * y₀ + ((m : ℝ) - 1 / 4)) = (x₀ + 1, -τ₀) :=
      Prod.ext (by ring) (by simp only [τ₀]; ring)
    refine hcomp_aff (H := H) (a := 1) (s := -1) (c1 := 1) (c2 := (m : ℝ) - 1 / 4)
      one_ne_zero (by norm_num) hH_cd ?_ ?_ ?_ false ?_
    · rw [harg]; simp only [H, neg2]; exact neg_ne_zero.mpr hnp.2.1
    · rw [harg, hH_fd, linearIndependent_two_iff]
      intro a b hab
      apply (linearIndependent_two_iff _ _).mp hnp.2.2.1 a b
      apply neg2.injective; simpa [map_add, map_smul, map_zero] using hab
    · dsimp only; rw [harg, hH_fd]
      simp only [ContinuousLinearMap.comp_apply, neg2, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        map_neg, neg_mul, mul_neg, neg_neg]
      exact hnp.2.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      filter_upwards [hev] with p hp
      rw [hp]; simp only [H, neg2]; congr 2 <;> ring
  · push Not at c1
    -- Here 3*δ₀/4 ≤ t₀ ≤ 1 - 3*δ₀/4, so on a neighborhood of p₀, Int.fract (p.2 + 1/4) = p.2 + 1/4 - k!
    have hfr_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, Int.fract (p.2 + 1 / 4) = p.2 + 1 / 4 - (k : ℝ) := by
      have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
          p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith [c1.1], by linarith [c1.2]⟩))
      filter_upwards [hopen] with p hp
      have : p.2 + 1 / 4 = (p.2 + 1 / 4 - (k : ℝ)) + (k : ℝ) := by ring
      conv_lhs => rw [this]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hp.1.le, hp.2⟩]
    by_cases c2 : t₀ < SH.δ₃
    · -- Chart 2: G_A(x/2, t) for t ∈ (δ₀/2, δ₃)
      have hv_lt : |t₀| < SH.δ₄ := by rw [abs_of_pos (by linarith [c1.1])]; linarith
      have harg : ((1 / 2 : ℝ) * x₀ + 0, (1 : ℝ) * y₀ + (1 / 4 - (k : ℝ))) = (x₀ / 2, t₀) := by
        exact Prod.ext (by ring) (by linarith [hy0_eq])
      refine hcomp_aff (H := fun q : ℝ × ℝ => SH.G_A q.1 q.2)
        (a := 1 / 2) (s := 1) (c1 := 0) (c2 := 1 / 4 - (k : ℝ)) (by norm_num) one_ne_zero
        (harg ▸ SH.hG_A_cd (x₀ / 2) t₀ hv_lt)
        (harg ▸ hG_A_ne0 (x₀ / 2) t₀ (by rw [abs_of_pos (by linarith [c1.1])]; linarith [c1.1]) hv_lt)
        (harg ▸ SH.hG_A_imm (x₀ / 2) t₀ hv_lt)
        (harg ▸ SH.hG_A_lag (x₀ / 2) t₀ hv_lt) false ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
          p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (SH.δ₀ / 2) SH.δ₃ :=
        ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith [c1.1], c2⟩))
      filter_upwards [hfr_nhds, hopen] with p hfr hp
      simp only [G, hfr, G_t]
      set t := p.2 + 1 / 4 - (k : ℝ)
      have heq1 : (1 / 2 : ℝ) * p.1 + 0 = p.1 / 2 := by ring
      have heq2 : (1 : ℝ) * p.2 + (1 / 4 - (k : ℝ)) = t := by simp [t]; ring
      rw [heq1, heq2]
      by_cases hlt0 : t < SH.δ₀
      · rw [if_pos hlt0]; exact neck2_eq_G_A_right C SH p.1 t hp.1.le hlt0.le
      · rw [if_neg hlt0, if_pos (by linarith [hp.2]), regionAXY, if_pos hp.2]
    · push Not at c2
      by_cases c3 : t₀ ≤ 1 / 2 - SH.δ₃
      · -- Chart 3: chordXY on (δ₃ - ..., 1/2 - δ₃ + ...), actually on (δ₀, 1/2 - δ₀) check if t₀ ∈ [δ₃, 1/2 - δ₃]
        -- Wait: on (δ₃, 1/2 - δ₃) open, G_t = chordXY; at t₀ = δ₃, use G_A(x/2, t) which is valid on (δ₀/2, δ₄)!
        -- Let's split c2 at (SH.δ₃ + SH.δ₄)/2 instead? Or check: if t₀ < (SH.δ₃ + SH.δ₄)/2, Chart 2 ALREADY works!
        by_cases c2' : t₀ < (SH.δ₃ + SH.δ₄) / 2
        · -- Still in G_A(x/2, t) chart! Because G_A(x/2, t) = chordXY for t ∈ [δ₃, δ₄)!
          have hv_lt : |t₀| < SH.δ₄ := by rw [abs_of_pos (by linarith [c1.1])]; linarith
          have harg : ((1 / 2 : ℝ) * x₀ + 0, (1 : ℝ) * y₀ + (1 / 4 - (k : ℝ))) = (x₀ / 2, t₀) := by
            exact Prod.ext (by ring) (by linarith [hy0_eq])
          refine hcomp_aff (H := fun q : ℝ × ℝ => SH.G_A q.1 q.2)
            (a := 1 / 2) (s := 1) (c1 := 0) (c2 := 1 / 4 - (k : ℝ)) (by norm_num) one_ne_zero
            (harg ▸ SH.hG_A_cd (x₀ / 2) t₀ hv_lt)
            (harg ▸ hG_A_ne0 (x₀ / 2) t₀ (by rw [abs_of_pos (by linarith [c1.1])]; linarith [c1.1]) hv_lt)
            (harg ▸ SH.hG_A_imm (x₀ / 2) t₀ hv_lt)
            (harg ▸ SH.hG_A_lag (x₀ / 2) t₀ hv_lt) false ?_
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
              p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo SH.δ₀ SH.δ₄ :=
            ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
              (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith, by linarith⟩))
          filter_upwards [hfr_nhds, hopen] with p hfr hp
          simp only [G, hfr, G_t]
          set t := p.2 + 1 / 4 - (k : ℝ)
          have heq1 : (1 / 2 : ℝ) * p.1 + 0 = p.1 / 2 := by ring
          have heq2 : (1 : ℝ) * p.2 + (1 / 4 - (k : ℝ)) = t := by simp [t]; ring
          rw [heq1, heq2, if_neg (not_lt.mpr hp.1.le), if_pos (by linarith [hp.2]), regionAXY]
          by_cases hlt3 : t < SH.δ₃
          · rw [if_pos hlt3]
          · push Not at hlt3
            rw [if_neg (not_lt.mpr hlt3), if_pos (by linarith [hp.2])]
            exact (SH.hG_A_outer (p.1 / 2) t (by rw [abs_of_pos (by linarith [hp.1])]; exact hlt3)
              (by rw [abs_of_pos (by linarith [hp.1])]; exact hp.2)).symm
        · push Not at c2'
          by_cases c3' : t₀ ≤ 1 / 2 - (SH.δ₃ + SH.δ₄) / 2
          · -- Strictly inside (δ₃, 1/2 - δ₃): pure chordXY!
            have hcp := hchord_props (x₀ / 2) t₀ (by linarith) (by linarith)
            have harg : ((1 / 2 : ℝ) * x₀ + 0, (1 : ℝ) * y₀ + (1 / 4 - (k : ℝ))) = (x₀ / 2, t₀) := by
              exact Prod.ext (by ring) (by linarith [hy0_eq])
            refine hcomp_aff (H := fun q : ℝ × ℝ =>
                ((C.α (q.1 + q.2) + C.α (q.1 - q.2)) / 2, (C.α (q.1 + q.2) - C.α (q.1 - q.2)) / 2))
              (a := 1 / 2) (s := 1) (c1 := 0) (c2 := 1 / 4 - (k : ℝ)) (by norm_num) one_ne_zero
              (harg ▸ hcp.1) (harg ▸ hcp.2.1) (harg ▸ hcp.2.2.1) (harg ▸ hcp.2.2.2) false ?_
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
                p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo SH.δ₃ (1 / 2 - SH.δ₃) :=
              ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
                (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith, by linarith⟩))
            filter_upwards [hfr_nhds, hopen] with p hfr hp
            simp only [G, hfr, G_t]
            set t := p.2 + 1 / 4 - (k : ℝ)
            rw [if_neg (by linarith [hp.1]), if_pos (by linarith [hp.2]), regionAXY,
              if_neg (not_lt.mpr hp.1.le), if_pos hp.2.le]
            simp only [chordXY]
            have heq1 : (1 / 2 : ℝ) * p.1 + 0 = p.1 / 2 := by ring
            have heq2 : (1 : ℝ) * p.2 + (1 / 4 - (k : ℝ)) = t := by simp [t]; ring
            rw [heq1, heq2]
          · push Not at c3'
            -- Near 1/2 - δ₃: G_A(x/2 - 1/2, t - 1/2) on (1/2 - δ₄, 1/2 - δ₀/2)!
            have hv_lt : |t₀ - 1 / 2| < SH.δ₄ := by rw [abs_of_neg (by linarith)]; linarith
            have hv_pos : 0 < |t₀ - 1 / 2| := by rw [abs_of_neg (by linarith)]; linarith
            have harg : ((1 / 2 : ℝ) * x₀ + (-1 / 2), (1 : ℝ) * y₀ + (-1 / 4 - (k : ℝ))) =
                (x₀ / 2 - 1 / 2, t₀ - 1 / 2) := by
              exact Prod.ext (by ring) (by linarith [hy0_eq])
            refine hcomp_aff (H := fun q : ℝ × ℝ => SH.G_A q.1 q.2)
              (a := 1 / 2) (s := 1) (c1 := -1 / 2) (c2 := -1 / 4 - (k : ℝ)) (by norm_num) one_ne_zero
              (harg ▸ SH.hG_A_cd (x₀ / 2 - 1 / 2) (t₀ - 1 / 2) hv_lt)
              (harg ▸ hG_A_ne0 (x₀ / 2 - 1 / 2) (t₀ - 1 / 2) hv_pos hv_lt)
              (harg ▸ SH.hG_A_imm (x₀ / 2 - 1 / 2) (t₀ - 1 / 2) hv_lt)
              (harg ▸ SH.hG_A_lag (x₀ / 2 - 1 / 2) (t₀ - 1 / 2) hv_lt) false ?_
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
                p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (1 / 2 - SH.δ₄) (1 / 2 - SH.δ₀) :=
              ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
                (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith, by linarith⟩))
            filter_upwards [hfr_nhds, hopen] with p hfr hp
            simp only [G, hfr, G_t]
            set t := p.2 + 1 / 4 - (k : ℝ)
            have heq1 : (1 / 2 : ℝ) * p.1 + (-1 / 2) = p.1 / 2 - 1 / 2 := by ring
            have heq2 : (1 : ℝ) * p.2 + (-1 / 4 - (k : ℝ)) = t - 1 / 2 := by simp [t]; ring
            rw [heq1, heq2, if_neg (by linarith [hp.1]), if_pos hp.2.le, regionAXY,
              if_neg (by linarith [hp.1])]
            by_cases hle : t ≤ 1 / 2 - SH.δ₃
            · rw [if_pos hle]; exact (G_A_right_eq_chord C SH p.1 t hp.1 hle).symm
            · rw [if_neg hle]
      · push Not at c3
        by_cases c4 : t₀ < 1 / 2 - 3 * SH.δ₀ / 4
        · -- Chart 4: G_A(x/2 - 1/2, t - 1/2) on (1/2 - δ₄, 1/2 - δ₀/2)
          have hv_lt : |t₀ - 1 / 2| < SH.δ₄ := by rw [abs_of_neg (by linarith)]; linarith
          have hv_pos : 0 < |t₀ - 1 / 2| := by rw [abs_of_neg (by linarith)]; linarith
          have harg : ((1 / 2 : ℝ) * x₀ + (-1 / 2), (1 : ℝ) * y₀ + (-1 / 4 - (k : ℝ))) =
              (x₀ / 2 - 1 / 2, t₀ - 1 / 2) := by
            exact Prod.ext (by ring) (by linarith [hy0_eq])
          refine hcomp_aff (H := fun q : ℝ × ℝ => SH.G_A q.1 q.2)
            (a := 1 / 2) (s := 1) (c1 := -1 / 2) (c2 := -1 / 4 - (k : ℝ)) (by norm_num) one_ne_zero
            (harg ▸ SH.hG_A_cd (x₀ / 2 - 1 / 2) (t₀ - 1 / 2) hv_lt)
            (harg ▸ hG_A_ne0 (x₀ / 2 - 1 / 2) (t₀ - 1 / 2) hv_pos hv_lt)
            (harg ▸ SH.hG_A_imm (x₀ / 2 - 1 / 2) (t₀ - 1 / 2) hv_lt)
            (harg ▸ SH.hG_A_lag (x₀ / 2 - 1 / 2) (t₀ - 1 / 2) hv_lt) false ?_
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
              p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (1 / 2 - SH.δ₃) (1 / 2 - SH.δ₀ / 2) :=
            ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
              (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨c3, by linarith⟩))
          filter_upwards [hfr_nhds, hopen] with p hfr hp
          simp only [G, hfr, G_t]
          set t := p.2 + 1 / 4 - (k : ℝ)
          have heq1 : (1 / 2 : ℝ) * p.1 + (-1 / 2) = p.1 / 2 - 1 / 2 := by ring
          have heq2 : (1 : ℝ) * p.2 + (-1 / 4 - (k : ℝ)) = t - 1 / 2 := by simp [t]; ring
          rw [heq1, heq2, if_neg (by linarith [hp.1])]
          by_cases hle0 : t ≤ 1 / 2 - SH.δ₀
          · rw [if_pos hle0, regionAXY, if_neg (by linarith [hp.1]), if_neg (not_le.mpr hp.1)]
          · push Not at hle0
            rw [if_neg (not_le.mpr hle0), if_pos (by linarith [hp.2])]
            exact neck1_eq_G_A_left C SH p.1 t hle0.le hp.2.le
        · push Not at c4
          by_cases c5 : t₀ < 1 / 2 + 3 * SH.δ₀ / 4
          · -- Chart 5: Neck 1 around t = 1/2!
            have hτ : |t₀ - 1 / 2| < SH.δ₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
            have hnp := hneck1_props x₀ (t₀ - 1 / 2) hτ
            have harg : ((1 : ℝ) * x₀ + 0, (1 : ℝ) * y₀ + (-1 / 4 - (k : ℝ))) = (x₀, t₀ - 1 / 2) := by
              exact Prod.ext (by ring) (by linarith [hy0_eq])
            refine hcomp_aff (H := fun q : ℝ × ℝ => neck1XY C SH q.1 q.2)
              (a := 1) (s := 1) (c1 := 0) (c2 := -1 / 4 - (k : ℝ)) one_ne_zero one_ne_zero
              (harg ▸ hnp.1) (harg ▸ hnp.2.1) (harg ▸ hnp.2.2.1) (harg ▸ hnp.2.2.2) false ?_
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
                p.2 + 1 / 4 - (k : ℝ) ∈ Set.Ioo (1 / 2 - SH.δ₀) (1 / 2 + SH.δ₀) :=
              ((continuous_snd.add continuous_const).sub continuous_const).continuousAt.preimage_mem_nhds
                (isOpen_Ioo.mem_nhds (by change y₀ + 1 / 4 - (k : ℝ) ∈ _; rw [hy0_eq]; exact ⟨by linarith, by linarith⟩))
            filter_upwards [hfr_nhds, hopen] with p hfr hp
            simp only [G, hfr, G_t]
            set t := p.2 + 1 / 4 - (k : ℝ)
            have heq1 : (1 : ℝ) * p.1 + 0 = p.1 := by ring
            have heq2 : (1 : ℝ) * p.2 + (-1 / 4 - (k : ℝ)) = t - 1 / 2 := by simp [t]; ring
            rw [heq1, heq2, if_neg (by linarith [hp.1]), if_neg (not_le.mpr hp.1), if_pos hp.2]
          · push Not at c5
            exact G_local_model_B C SH p₀ c1.2 c5

/- ### Property 5: Double-point classification -/

private lemma chordXY_inj {x₁ t₁ x₂ t₂ : ℝ}
    (ht1 : 0 < t₁) (ht1' : t₁ < 1 / 2) (ht2 : 0 < t₂) (ht2' : t₂ < 1 / 2)
    (heq : chordXY C x₁ t₁ = chordXY C x₂ t₂) :
    (∃ m : ℤ, x₂ = x₁ + 2 * (m : ℝ)) ∧ t₁ = t₂ := by
  have h1 : (C.α (x₁ / 2 + t₁) + C.α (x₁ / 2 - t₁)) / 2 =
      (C.α (x₂ / 2 + t₂) + C.α (x₂ / 2 - t₂)) / 2 := congrArg Prod.fst heq
  have h2 : (C.α (x₁ / 2 + t₁) - C.α (x₁ / 2 - t₁)) / 2 =
      (C.α (x₂ / 2 + t₂) - C.α (x₂ / 2 - t₂)) / 2 := congrArg Prod.snd heq
  have hαp : C.α (x₂ / 2 + t₂) = C.α (x₁ / 2 + t₁) := by
    have := congrArg₂ (· + ·) h1 h2; linear_combination -this
  have hαm : C.α (x₂ / 2 - t₂) = C.α (x₁ / 2 - t₁) := by
    have := congrArg₂ (· - ·) h1 h2; linear_combination -this
  obtain ⟨k, hk⟩ := (C.hα_inj _ _).mp hαp
  obtain ⟨l, hl⟩ := (C.hα_inj _ _).mp hαm
  have hdiff : 2 * (t₂ - t₁) = ((k - l : ℤ) : ℝ) := by push_cast; linarith
  have hkl0 : k - l = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((k - l : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    · have : (1 : ℝ) ≤ ((k - l : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith
  have hkl : k = l := sub_eq_zero.mp hkl0
  have ht_eq : t₁ = t₂ := by rw [hkl0] at hdiff; simp at hdiff; linarith
  refine ⟨⟨k, ?_⟩, ht_eq⟩
  linarith

private lemma chord_crossing_witness {w : ℂ} (hw : (ζ (φ := φ)) ^ 2 = w)
    {x₁ t₁ x₂ t₂ : ℝ} (ht1 : 0 < t₁) (ht1' : t₁ < 1 / 2) (ht2 : 0 < t₂) (ht2' : t₂ < 1 / 2)
    (heq : chordXY C x₁ t₁ = rotZ (φ := φ) (chordXY C x₂ t₂)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let f (v : ℂ) := v ^ 2 / ((Real.sqrt 2 : ℂ) * (‖v‖ : ℂ))
    ∃ a b c d : Circle, a ≠ c ∧ b ≠ d ∧
      (e (γ a) + e (γ c)) / 2 = (e (γ b) + e (γ d)) / 2 ∧
      f ((e (γ b) - e (γ d)) / 2) = w * f ((e (γ a) - e (γ c)) / 2) ∧
      ((e (γ b) + e (γ d)) / 2, (e (γ b) - e (γ d)) / 2) = chordXY C x₁ t₁ := by
  let a : Circle := Circle.exp (2 * Real.pi * C.τ (x₂ / 2 + t₂))
  let c : Circle := Circle.exp (2 * Real.pi * C.τ (x₂ / 2 - t₂))
  let b : Circle := Circle.exp (2 * Real.pi * C.τ (x₁ / 2 + t₁))
  let d : Circle := Circle.exp (2 * Real.pi * C.τ (x₁ / 2 - t₁))
  have ha : Complex.orthonormalBasisOneI.repr.symm (γ a) = C.α (x₂ / 2 + t₂) := (C.hα_eq_eγ _).symm
  have hc : Complex.orthonormalBasisOneI.repr.symm (γ c) = C.α (x₂ / 2 - t₂) := (C.hα_eq_eγ _).symm
  have hb : Complex.orthonormalBasisOneI.repr.symm (γ b) = C.α (x₁ / 2 + t₁) := (C.hα_eq_eγ _).symm
  have hd : Complex.orthonormalBasisOneI.repr.symm (γ d) = C.α (x₁ / 2 - t₁) := (C.hα_eq_eγ _).symm
  have hac : a ≠ c := by
    intro h
    have hα : C.α (x₂ / 2 + t₂) = C.α (x₂ / 2 - t₂) := by rw [← ha, ← hc, h]
    obtain ⟨m, hm⟩ := (C.hα_inj _ _).mp hα
    have h2t : 2 * t₂ = (m : ℝ) := by linarith
    have hm1 : 1 ≤ m := Int.add_one_le_of_lt (by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith))
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hbd : b ≠ d := by
    intro h
    have hα : C.α (x₁ / 2 + t₁) = C.α (x₁ / 2 - t₁) := by rw [← hb, ← hd, h]
    obtain ⟨m, hm⟩ := (C.hα_inj _ _).mp hα
    have h2t : 2 * t₁ = (m : ℝ) := by linarith
    have hm1 : 1 ≤ m := Int.add_one_le_of_lt (by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith))
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  refine ⟨a, b, c, d, hac, hbd, ?_, ?_, ?_⟩
  · rw [ha, hc, hb, hd]; exact (congrArg Prod.fst heq).symm
  · dsimp only
    rw [ha, hc, hb, hd]
    have h2 : (C.α (x₁ / 2 + t₁) - C.α (x₁ / 2 - t₁)) / 2 =
        ζ (φ := φ) * ((C.α (x₂ / 2 + t₂) - C.α (x₂ / 2 - t₂)) / 2) := congrArg Prod.snd heq
    rw [h2, mul_pow, norm_mul, norm_ζ, one_mul, hw, mul_div_assoc]
  · rw [hb, hd]; rfl

private lemma shift_UX_t_int (k : ℤ) (u v : ℝ) (hv : |v| ≤ SH.δ₃) :
    SH.U_t (u + k) v = SH.U_t u v + k ∧ SH.X_t (u + k) v = SH.X_t u v :=
  ⟨quasiperiodic_int_shift (f := fun s => SH.U_t s v) (fun s => (SH.hUX_t_per s v hv).1) k u,
   periodic_int_shift (f := fun s => SH.X_t s v) (fun s => (SH.hUX_t_per s v hv).2) k u⟩

private lemma shift_UX_int (k : ℤ) (u v : ℝ) (hv : |v| < SH.TD.PB.δ₀) :
    SH.TD.PB.U (u + k) v = SH.TD.PB.U u v + k ∧ SH.TD.PB.X (u + k) v = SH.TD.PB.X u v :=
  ⟨quasiperiodic_int_shift (f := fun s => SH.TD.PB.U s v) (fun s => (SH.TD.PB.hper s v hv).1) k u,
   periodic_int_shift (f := fun s => SH.TD.PB.X s v) (fun s => (SH.TD.PB.hper s v hv).2.2.2.1) k u⟩

/-- Tubular representation of a point `(x, t)` with `t ∈ [0, 1)` whenever `‖(G_t x t).2‖ ≤ 6 * ε₂`. -/
private inductive TubeClass {γ : Circle → ℝ²} (C : CurveData γ) {φ : ℝ} (SH : SmoothedHalfData C φ)
    (x t : ℝ) (u' : ℝ) (w : ℂ) : Prop
  | neck1 (h1 : 1 / 2 - SH.δ₀ / 2 < t) (h2 : t < 1 / 2 + SH.δ₀ / 2)
      (hu : u' = x / 2 - 1 / 2) (hw : w = neckCurve C.L SH.δ₀ φ (t - 1 / 2))
      (him : w.im < 0) (hrot : 0 < (starRingEnd ℂ (ζ (φ := φ)) * w).im)
      (hnorm : ‖w‖ ≤ SH.ε₁ / 2)
  | neck2 (τ : ℝ) (hτ1 : -(SH.δ₀ / 2) < τ) (hτ2 : τ < SH.δ₀ / 2)
      (ht : t = if 0 ≤ τ then τ else τ + 1)
      (hu : u' = x / 2) (hw : w = -neckCurve C.L SH.δ₀ φ (-τ))
      (him : 0 < w.im) (hrot : (starRingEnd ℂ (ζ (φ := φ)) * w).im < 0)
      (hnorm : ‖w‖ ≤ SH.ε₁ / 2)
  | coneA (u v : ℝ) (hv_ne : v ≠ 0) (hv_lt : |v| < SH.TD.δ_F)
      (hcone : |w.im| ≤ SH.c_ang * |w.re|) (hwre : w.re ≠ 0)
      (hflat : |w.re| ≤ SH.ε₁ → w.im = 0)
      (hsmooth : (|v| ≤ SH.δ₃ ∧ u' = SH.U_t u v ∧ w.re = SH.X_t u v ∧
          ((0 < v ∧ u = x / 2 ∧ t = v) ∨ (v < 0 ∧ u = x / 2 - 1 / 2 ∧ t = 1 / 2 + v))) ∨
        (SH.δ₃ < |v| ∧ SH.ε₂ ≤ |w.re| ∧ u' = SH.TD.PB.U u v ∧ w.re = SH.TD.PB.X u v ∧
          ((0 < v ∧ u = x / 2 ∧ t = v) ∨ (v < 0 ∧ u = x / 2 - 1 / 2 ∧ t = 1 / 2 + v))))
  | coneB (w0 : ℂ) (u v : ℝ) (hw_eq : w = ζ (φ := φ) * w0)
      (hv_ne : v ≠ 0) (hv_lt : |v| < SH.TD.δ_F)
      (hcone : |w0.im| ≤ SH.c_ang * |w0.re|) (hwre : w0.re ≠ 0)
      (hflat : |w0.re| ≤ SH.ε₁ → w0.im = 0)
      (hsmooth : (|v| ≤ SH.δ₃ ∧ u' = SH.U_t u v ∧ w0.re = SH.X_t u v ∧
          ((0 < v ∧ u = x / 2 ∧ 1 - t = v) ∨ (v < 0 ∧ u = x / 2 - 1 / 2 ∧ 1 - t = 1 / 2 + v))) ∨
        (SH.δ₃ < |v| ∧ SH.ε₂ ≤ |w0.re| ∧ u' = SH.TD.PB.U u v ∧ w0.re = SH.TD.PB.X u v ∧
          ((0 < v ∧ u = x / 2 ∧ 1 - t = v) ∨ (v < 0 ∧ u = x / 2 - 1 / 2 ∧ 1 - t = 1 / 2 + v))))

private lemma classify_small_point (hφ0 : 0 < φ) (hφpi : φ < Real.pi)
    (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (hsmall : ‖(G_t C SH x t).2‖ ≤ 6 * SH.ε₂) :
    ∃ u' Q' w, |Q'| < SH.TD.PB.Q₀ / 2 ∧
      G_t C SH x t = (C.tubePsi u' Q', C.T u' * w) ∧
      TubeClass C SH x t u' w := by
  have hδ0 := SH.hδ₀
  have hδ0_lt := SH.hδ₀_lt
  have hδ3 := SH.hδ₃_lt
  have hδ4 := SH.hδ₄_lt
  -- Helper to extract TubeClass.coneA from G_A(u, v) for δ₀/2 ≤ |v| ≤ δ₃
  have hmk_smoothA : ∀ u v, SH.δ₀ / 2 ≤ |v| → |v| ≤ SH.δ₃ →
      ((0 < v ∧ u = x / 2 ∧ t = v) ∨ (v < 0 ∧ u = x / 2 - 1 / 2 ∧ t = 1 / 2 + v)) →
      G_t C SH x t = SH.G_A u v →
      ∃ u' Q' w, |Q'| < SH.TD.PB.Q₀ / 2 ∧
        G_t C SH x t = (C.tubePsi u' Q', C.T u' * w) ∧ TubeClass C SH x t u' w := by
    intro u v hvlo hvhi hcase hGeq
    refine ⟨SH.U_t u v, SH.p_t (SH.U_t u v) (SH.X_t u v) +
        (1 / 2) * C.κ (SH.U_t u v) * C.L * (SH.X_t u v ^ 2 + SH.y_t (SH.U_t u v) (SH.X_t u v) ^ 2),
      (SH.X_t u v : ℂ) + Complex.I * (SH.y_t (SH.U_t u v) (SH.X_t u v) : ℂ),
      SH.hG_A_Q u v hvhi, by rw [hGeq, SH.hG_A_def]; rfl, ?_⟩
    have hvne : v ≠ 0 := by intro h; rw [h, abs_zero] at hvlo; linarith
    have hXne : SH.X_t u v ≠ 0 := by
      have hlb := (SH.hX_t_sign u v hvhi).2.2
      intro h0; rw [h0, abs_zero] at hlb; nlinarith [C.hL]
    have hc := SH.hG_A_cone u v hvhi
    exact TubeClass.coneA u v hvne (hvhi.trans_lt (hδ3.trans_le SH.hδ₄_le))
      (by simpa using hc.1) (by simpa using hXne)
      (fun h => by simpa using (hc.2.1 (by simpa using h)).1)
      (Or.inl ⟨hvhi, rfl, by simp, hcase⟩)
  have hmk_smoothB : ∀ u v, SH.δ₀ / 2 ≤ |v| → |v| ≤ SH.δ₃ →
      ((0 < v ∧ u = x / 2 ∧ 1 - t = v) ∨ (v < 0 ∧ u = x / 2 - 1 / 2 ∧ 1 - t = 1 / 2 + v)) →
      G_t C SH x t = rotZ (φ := φ) (SH.G_A u v) →
      ∃ u' Q' w, |Q'| < SH.TD.PB.Q₀ / 2 ∧
        G_t C SH x t = (C.tubePsi u' Q', C.T u' * w) ∧ TubeClass C SH x t u' w := by
    intro u v hvlo hvhi hcase hGeq
    set w0 : ℂ := (SH.X_t u v : ℂ) + Complex.I * (SH.y_t (SH.U_t u v) (SH.X_t u v) : ℂ)
    refine ⟨SH.U_t u v, SH.p_t (SH.U_t u v) (SH.X_t u v) +
        (1 / 2) * C.κ (SH.U_t u v) * C.L * (SH.X_t u v ^ 2 + SH.y_t (SH.U_t u v) (SH.X_t u v) ^ 2),
      ζ (φ := φ) * w0, SH.hG_A_Q u v hvhi, ?_, ?_⟩
    · rw [hGeq, SH.hG_A_def]; simp only [rotZ, tubeMap]; exact Prod.ext rfl (by ring)
    · have hvne : v ≠ 0 := by intro h; rw [h, abs_zero] at hvlo; linarith
      have hXne : SH.X_t u v ≠ 0 := by
        have hlb := (SH.hX_t_sign u v hvhi).2.2
        intro h0; rw [h0, abs_zero] at hlb; nlinarith [C.hL]
      have hc := SH.hG_A_cone u v hvhi
      exact TubeClass.coneB w0 u v rfl hvne (hvhi.trans_lt (hδ3.trans_le SH.hδ₄_le))
        (by simpa [w0] using hc.1) (by simpa [w0] using hXne)
        (fun h => by simpa [w0] using (hc.2.1 (by simpa [w0] using h)).1)
        (Or.inl ⟨hvhi, rfl, by simp [w0], hcase⟩)
  -- Helper for chordA (t ∈ (δ₃, 1/2 - δ₃)) with small norm
  have hmk_chordA : ∀ (t' : ℝ), SH.δ₃ < t' → t' < 1 / 2 - SH.δ₃ →
      ‖(chordXY C x t').2‖ ≤ 6 * SH.ε₂ →
      ∃ u v u' Q' w0, |Q'| < SH.TD.PB.Q₀ / 2 ∧
        chordXY C x t' = (C.tubePsi u' Q', C.T u' * w0) ∧
        SH.δ₃ < |v| ∧ |v| < SH.TD.δ_F ∧
        |w0.im| ≤ SH.c_ang * |w0.re| ∧ w0.re ≠ 0 ∧ SH.ε₂ ≤ |w0.re| ∧
        u' = SH.TD.PB.U u v ∧ w0.re = SH.TD.PB.X u v ∧
        ((0 < v ∧ u = x / 2 ∧ t' = v) ∨ (v < 0 ∧ u = x / 2 - 1 / 2 ∧ t' = 1 / 2 + v)) := by
    intro t' htlo hthi hsm
    by_cases hhalf : t' ≤ 1 / 4
    · have hcs := SH.hchord_small (x / 2) t' (by rw [abs_of_pos (by linarith)]; exact hhalf) hsm
      have hv0 : |t'| < SH.TD.PB.δ₀ := by linarith [SH.TD.hδ_F_le, SH.TD.PB.hδ₀]
      have hmap := SH.TD.PB.hMap_eq (x / 2) t' hv0
      set w0 : ℂ := (SH.TD.PB.X (x / 2) t' : ℂ) + Complex.I * (SH.TD.PB.Y (x / 2) t' : ℂ)
      have hXge : SH.ε₂ ≤ |SH.TD.PB.X (x / 2) t'| :=
        hcs.2.2.2 (by rw [abs_of_pos (by linarith)]; exact htlo.le)
      have hXne : SH.TD.PB.X (x / 2) t' ≠ 0 := by intro h0; rw [h0, abs_zero] at hXge; linarith [SH.hε₁, SH.hε₂_eq]
      refine ⟨x / 2, t', SH.TD.PB.U (x / 2) t', SH.TD.PB.Q (x / 2) t', w0,
        SH.TD.PB.hQ_lt (x / 2) t' hv0, ?_, by rw [abs_of_pos (by linarith)]; exact htlo,
        hcs.1, by simpa [w0] using hcs.2.2.1, by simpa [w0] using hXne, by simpa [w0] using hXge,
        rfl, by simp [w0], Or.inl ⟨by linarith, rfl, rfl⟩⟩
      simp only [chordXY]; rw [← hmap]; simp only [tubeMap, SH.TD.PB.hQ_eq]; rfl
    · push Not at hhalf
      have hv_eq : |t' - 1 / 2| ≤ 1 / 4 := by rw [abs_of_neg (by linarith)]; linarith
      have hchord_shift : ((C.α ((x / 2 - 1 / 2) + (t' - 1 / 2)) - C.α ((x / 2 - 1 / 2) - (t' - 1 / 2))) / 2) =
          (chordXY C x t').2 := by
        simp only [chordXY]
        have ha : (x / 2 - 1 / 2) + (t' - 1 / 2) + 1 = x / 2 + t' := by ring
        have hb : (x / 2 - 1 / 2) - (t' - 1 / 2) = x / 2 - t' := by ring
        rw [← ha, C.hα_per, hb]
      have hcs := SH.hchord_small (x / 2 - 1 / 2) (t' - 1 / 2) hv_eq (by rwa [hchord_shift])
      have hv0 : |t' - 1 / 2| < SH.TD.PB.δ₀ := by linarith [SH.TD.hδ_F_le, SH.TD.PB.hδ₀]
      have hmap := SH.TD.PB.hMap_eq (x / 2 - 1 / 2) (t' - 1 / 2) hv0
      have hmap_eq : ((C.α ((x / 2 - 1 / 2) + (t' - 1 / 2)) + C.α ((x / 2 - 1 / 2) - (t' - 1 / 2))) / 2,
          (C.α ((x / 2 - 1 / 2) + (t' - 1 / 2)) - C.α ((x / 2 - 1 / 2) - (t' - 1 / 2))) / 2) =
          chordXY C x t' := by
        simp only [chordXY]
        have ha : (x / 2 - 1 / 2) + (t' - 1 / 2) + 1 = x / 2 + t' := by ring
        have hb : (x / 2 - 1 / 2) - (t' - 1 / 2) = x / 2 - t' := by ring
        rw [← ha, C.hα_per, hb]
      set w0 : ℂ := (SH.TD.PB.X (x / 2 - 1 / 2) (t' - 1 / 2) : ℂ) +
        Complex.I * (SH.TD.PB.Y (x / 2 - 1 / 2) (t' - 1 / 2) : ℂ)
      have hXge : SH.ε₂ ≤ |SH.TD.PB.X (x / 2 - 1 / 2) (t' - 1 / 2)| :=
        hcs.2.2.2 (by rw [abs_of_neg (by linarith)]; linarith)
      have hXne : SH.TD.PB.X (x / 2 - 1 / 2) (t' - 1 / 2) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hXge; linarith [SH.hε₁, SH.hε₂_eq]
      refine ⟨x / 2 - 1 / 2, t' - 1 / 2, SH.TD.PB.U (x / 2 - 1 / 2) (t' - 1 / 2),
        SH.TD.PB.Q (x / 2 - 1 / 2) (t' - 1 / 2), w0,
        SH.TD.PB.hQ_lt _ _ hv0, ?_, by rw [abs_of_neg (by linarith)]; linarith,
        hcs.1, by simpa [w0] using hcs.2.2.1, by simpa [w0] using hXne, by simpa [w0] using hXge,
        rfl, by simp [w0], Or.inr ⟨by linarith, rfl, by ring⟩⟩
      rw [← hmap_eq, ← hmap]; simp only [tubeMap, SH.TD.PB.hQ_eq]; rfl
  -- Now split t ∈ [0, 1) into the 6 regions!
  by_cases h1 : t < SH.δ₀ / 2
  · -- Neck 2 (τ = t ∈ [0, δ₀/2))
    have hGt : G_t C SH x t = neck2XY C SH x t := by unfold G_t; rw [if_pos (by linarith)]
    set w := -neckCurve C.L SH.δ₀ φ (-t)
    have hsec := neckCurve_open_sector C.hL hδ0 hφ0 hφpi (by linarith) (by linarith : -t < SH.δ₀ / 2)
    have hsq : w.re ^ 2 + w.im ^ 2 = (neckRad C.L SH.δ₀ (-t)) ^ 2 := by
      have : Complex.normSq w = (neckRad C.L SH.δ₀ (-t)) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]; simp [w, norm_neckCurve C.hL hδ0]
      simpa [Complex.normSq_apply, sq] using this
    refine ⟨x / 2, (1 / 2) * C.κ (x / 2) * C.L * (neckRad C.L SH.δ₀ (-t)) ^ 2, w,
      SH.hneck_Q (x / 2) (-t) (by rw [abs_neg, abs_of_nonneg ht0]; linarith), ?_, ?_⟩
    · rw [hGt]; simp only [neck2XY, tubeMap, zero_add]
      exact Prod.ext (congrArg (C.tubePsi _) (by rw [← hsq]))
        (congrArg (C.T _ * ·) (by change ((w.re : ℂ) + Complex.I * (w.im : ℂ)) = w; rw [mul_comm Complex.I]; exact Complex.re_add_im w))
    · refine TubeClass.neck2 t (by linarith) h1 (by rw [if_pos ht0]) rfl rfl ?_ ?_ ?_
      · simp only [w, Complex.neg_im]; linarith [hsec.1]
      · simp only [w, ζ, mul_neg, Complex.neg_im]; linarith [hsec.2]
      · simp only [w, norm_neg, norm_neckCurve C.hL hδ0]
        exact (neckRad_le C.hL hδ0 (by rw [abs_neg, abs_of_nonneg ht0]; linarith)).trans SH.hLδ₀_le
  · push Not at h1
    by_cases h2 : t ≤ SH.δ₃
    · apply hmk_smoothA (x / 2) t (by rw [abs_of_pos (by linarith)]; exact h1)
        (by rw [abs_of_pos (by linarith)]; exact h2) (Or.inl ⟨by linarith, rfl, rfl⟩)
      unfold G_t
      by_cases hlt0 : t < SH.δ₀
      · rw [if_pos hlt0]; exact neck2_eq_G_A_right C SH x t h1 hlt0.le
      · rw [if_neg hlt0, if_pos (by linarith), regionAXY]
        by_cases hlt3 : t < SH.δ₃
        · rw [if_pos hlt3]
        · push Not at hlt3
          have heq : t = SH.δ₃ := le_antisymm h2 hlt3
          subst heq
          rw [if_neg (lt_irrefl _), if_pos (by linarith)]
          exact (SH.hG_A_outer (x / 2) SH.δ₃ (by rw [abs_of_pos (by linarith)])
            (by rw [abs_of_pos (by linarith)]; exact hδ3)).symm
    · push Not at h2
      by_cases h3 : t < 1 / 2 - SH.δ₃
      · have hGt : G_t C SH x t = chordXY C x t := by
          unfold G_t; rw [if_neg (by linarith), if_pos (by linarith), regionAXY,
            if_neg (not_lt.mpr h2.le), if_pos h3.le]
        rw [hGt] at hsmall ⊢
        obtain ⟨u, v, u', Q', w0, hQ', hmap, hv3, hvF, hcone, hwre, hε2, hu', hre, hcase⟩ :=
          hmk_chordA t h2 h3 hsmall
        exact ⟨u', Q', w0, hQ', hmap, TubeClass.coneA u v
          (by intro h0; rw [h0, abs_zero] at hv3; linarith) hvF hcone hwre
          (fun h => absurd (hε2.trans h) (by linarith [SH.hε₁, SH.hε₂_eq]))
          (Or.inr ⟨hv3, hε2, hu', hre, hcase⟩)⟩
      · push Not at h3
        by_cases h4 : t ≤ 1 / 2 - SH.δ₀ / 2
        · apply hmk_smoothA (x / 2 - 1 / 2) (t - 1 / 2)
            (by rw [abs_of_neg (by linarith)]; linarith)
            (by rw [abs_of_neg (by linarith)]; linarith) (Or.inr ⟨by linarith, rfl, by ring⟩)
          unfold G_t
          rw [if_neg (by linarith)]
          by_cases hle0 : t ≤ 1 / 2 - SH.δ₀
          · rw [if_pos hle0, regionAXY, if_neg (by linarith)]
            by_cases hle3 : t ≤ 1 / 2 - SH.δ₃
            · have heq : t = 1 / 2 - SH.δ₃ := le_antisymm hle3 h3
              subst heq
              rw [if_pos le_rfl]
              exact (G_A_right_eq_chord C SH x (1 / 2 - SH.δ₃) (by linarith) le_rfl).symm
            · rw [if_neg hle3]
          · push Not at hle0
            rw [if_neg (not_le.mpr hle0), if_pos (by linarith)]
            exact neck1_eq_G_A_left C SH x t hle0.le h4
        · push Not at h4
          by_cases h5 : t < 1 / 2 + SH.δ₀ / 2
          · -- Neck 1 (τ = t - 1/2 ∈ (-δ₀/2, δ₀/2))
            have hGt : G_t C SH x t = neck1XY C SH x (t - 1 / 2) := by
              unfold G_t; rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
            set w := neckCurve C.L SH.δ₀ φ (t - 1 / 2)
            have hsec := neckCurve_open_sector (τ := t - 1 / 2) C.hL hδ0 hφ0 hφpi (by linarith) (by linarith)
            have hsq : w.re ^ 2 + w.im ^ 2 = (neckRad C.L SH.δ₀ (t - 1 / 2)) ^ 2 := by
              have : Complex.normSq w = (neckRad C.L SH.δ₀ (t - 1 / 2)) ^ 2 := by
                rw [Complex.normSq_eq_norm_sq]; simp [w, norm_neckCurve C.hL hδ0]
              simpa [Complex.normSq_apply, sq] using this
            refine ⟨x / 2 - 1 / 2, (1 / 2) * C.κ (x / 2 - 1 / 2) * C.L *
                (neckRad C.L SH.δ₀ (t - 1 / 2)) ^ 2, w,
              SH.hneck_Q (x / 2 - 1 / 2) (t - 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩), ?_, ?_⟩
            · rw [hGt]; simp only [neck1XY, tubeMap, zero_add]
              exact Prod.ext (congrArg (C.tubePsi _) (by rw [← hsq]))
                (congrArg (C.T _ * ·) (by change ((w.re : ℂ) + Complex.I * (w.im : ℂ)) = w; rw [mul_comm Complex.I]; exact Complex.re_add_im w))
            · exact TubeClass.neck1 h4 h5 rfl rfl hsec.1 hsec.2
                (by simp only [w, norm_neckCurve C.hL hδ0]
                    exact (neckRad_le C.hL hδ0 (abs_le.mpr ⟨by linarith, by linarith⟩)).trans SH.hLδ₀_le)
          · push Not at h5
            by_cases h6 : t ≤ 1 / 2 + SH.δ₃
            · apply hmk_smoothB (x / 2 - 1 / 2) (1 / 2 - t)
                (by rw [abs_of_neg (by linarith)]; linarith)
                (by rw [abs_of_neg (by linarith)]; linarith) (Or.inr ⟨by linarith, rfl, by ring⟩)
              unfold G_t
              rw [if_neg (by linarith), if_neg (by linarith)]
              by_cases hlt0 : t < 1 / 2 + SH.δ₀
              · rw [if_pos hlt0]; exact neck1_eq_rotZ_G_A_right C SH x t h5 hlt0.le
              · push Not at hlt0
                rw [if_neg (not_lt.mpr hlt0), if_pos (by linarith), regionAXY, if_neg (by linarith)]
                by_cases hle3 : 1 - t ≤ 1 / 2 - SH.δ₃
                · have heq : t = 1 / 2 + SH.δ₃ := by linarith
                  subst heq
                  rw [if_pos (by linarith)]
                  have hsub : 1 - (1 / 2 + SH.δ₃) = 1 / 2 - SH.δ₃ := by ring
                  have hsub2 : 1 / 2 - (1 / 2 + SH.δ₃) = (1 / 2 - SH.δ₃) - 1 / 2 := by ring
                  rw [hsub, hsub2, G_A_right_eq_chord C SH x (1 / 2 - SH.δ₃) (by linarith) le_rfl]
                · rw [if_neg hle3]
                  have hsub : (1 - t) - 1 / 2 = 1 / 2 - t := by ring
                  rw [hsub]
            · push Not at h6
              by_cases h7 : t < 1 - SH.δ₃
              · have hGt : G_t C SH x t = rotZ (φ := φ) (chordXY C x (1 - t)) := by
                  unfold G_t; rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
                    if_pos (by linarith), regionAXY, if_neg (by linarith), if_pos (by linarith)]
                rw [hGt] at hsmall ⊢
                have hsm' : ‖(chordXY C x (1 - t)).2‖ ≤ 6 * SH.ε₂ := by
                  simpa [rotZ, norm_mul, norm_ζ] using hsmall
                obtain ⟨u, v, u', Q', w0, hQ', hmap, hv3, hvF, hcone, hwre, hε2, hu', hre, hcase⟩ :=
                  hmk_chordA (1 - t) (by linarith) (by linarith) hsm'
                refine ⟨u', Q', ζ (φ := φ) * w0, hQ', ?_, TubeClass.coneB w0 u v rfl
                  (by intro h0; rw [h0, abs_zero] at hv3; linarith) hvF hcone hwre
                  (fun h => absurd (hε2.trans h) (by linarith [SH.hε₁, SH.hε₂_eq]))
                  (Or.inr ⟨hv3, hε2, hu', hre, hcase⟩)⟩
                rw [hmap]; simp only [rotZ]; exact Prod.ext rfl (by ring)
              · push Not at h7
                by_cases h8 : t ≤ 1 - SH.δ₀ / 2
                · apply hmk_smoothB (x / 2) (1 - t)
                    (by rw [abs_of_pos (by linarith)]; linarith)
                    (by rw [abs_of_pos (by linarith)]; linarith) (Or.inl ⟨by linarith, rfl, rfl⟩)
                  unfold G_t
                  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
                  by_cases hle0 : t ≤ 1 - SH.δ₀
                  · rw [if_pos hle0, regionAXY]
                    by_cases hlt3 : 1 - t < SH.δ₃
                    · rw [if_pos hlt3]
                    · push Not at hlt3
                      have heq : 1 - t = SH.δ₃ := le_antisymm (by linarith) hlt3
                      rw [heq, if_neg (lt_irrefl _), if_pos (by linarith)]
                      rw [SH.hG_A_outer (x / 2) SH.δ₃ (by rw [abs_of_pos (by linarith)])
                        (by rw [abs_of_pos (by linarith)]; exact hδ3)]
                      rfl
                  · push Not at hle0
                    rw [if_neg (not_le.mpr hle0)]
                    exact neck2_eq_rotZ_G_A_left C SH x t hle0.le h8
                · push Not at h8
                  -- Neck 2 left half (τ = t - 1 ∈ (-δ₀/2, 0))
                  have hGt : G_t C SH x t = neck2XY C SH x (t - 1) := by
                    unfold G_t; rw [if_neg (by linarith), if_neg (by linarith),
                      if_neg (by linarith), if_neg (by linarith)]
                  set w := -neckCurve C.L SH.δ₀ φ (-(t - 1))
                  have hsec := neckCurve_open_sector (τ := -(t - 1)) C.hL hδ0 hφ0 hφpi (by linarith) (by linarith)
                  have hsq : w.re ^ 2 + w.im ^ 2 = (neckRad C.L SH.δ₀ (-(t - 1))) ^ 2 := by
                    have : Complex.normSq w = (neckRad C.L SH.δ₀ (-(t - 1))) ^ 2 := by
                      rw [Complex.normSq_eq_norm_sq]; simp [w, norm_neckCurve C.hL hδ0]
                    simpa [Complex.normSq_apply, sq] using this
                  refine ⟨x / 2, (1 / 2) * C.κ (x / 2) * C.L *
                      (neckRad C.L SH.δ₀ (-(t - 1))) ^ 2, w,
                    SH.hneck_Q (x / 2) (-(t - 1)) (by rw [abs_of_pos (by linarith)]; linarith), ?_, ?_⟩
                  · rw [hGt]; simp only [neck2XY, tubeMap, zero_add]
                    exact Prod.ext (congrArg (C.tubePsi _) (by rw [← hsq]))
                      (congrArg (C.T _ * ·) (by change ((w.re : ℂ) + Complex.I * (w.im : ℂ)) = w; rw [mul_comm Complex.I]; exact Complex.re_add_im w))
                  · refine TubeClass.neck2 (t - 1) (by linarith) (by linarith)
                      (by rw [if_neg (by linarith)]; ring) rfl rfl ?_ ?_ ?_
                    · simp only [w, Complex.neg_im]; linarith [hsec.1]
                    · simp only [w, ζ, mul_neg, Complex.neg_im]; linarith [hsec.2]
                    · simp only [w, norm_neg, norm_neckCurve C.hL hδ0]
                      exact (neckRad_le C.hL hδ0 (by rw [abs_of_pos (by linarith)]; linarith)).trans SH.hLδ₀_le

private lemma coneA_match_same {x₁ t₁ x₂ t₂ u₁' u₂' : ℝ} {w : ℂ} {k : ℤ}
    (hu_shift : u₁' = u₂' + (k : ℝ))
    (h1 : ∃ u₁ v₁, v₁ ≠ 0 ∧ |v₁| < SH.TD.δ_F ∧
      ((|v₁| ≤ SH.δ₃ ∧ u₁' = SH.U_t u₁ v₁ ∧ w.re = SH.X_t u₁ v₁ ∧
          ((0 < v₁ ∧ u₁ = x₁ / 2 ∧ t₁ = v₁) ∨ (v₁ < 0 ∧ u₁ = x₁ / 2 - 1 / 2 ∧ t₁ = 1 / 2 + v₁))) ∨
        (SH.δ₃ < |v₁| ∧ SH.ε₂ ≤ |w.re| ∧ u₁' = SH.TD.PB.U u₁ v₁ ∧ w.re = SH.TD.PB.X u₁ v₁ ∧
          ((0 < v₁ ∧ u₁ = x₁ / 2 ∧ t₁ = v₁) ∨ (v₁ < 0 ∧ u₁ = x₁ / 2 - 1 / 2 ∧ t₁ = 1 / 2 + v₁)))))
    (h2 : ∃ u₂ v₂, v₂ ≠ 0 ∧ |v₂| < SH.TD.δ_F ∧
      ((|v₂| ≤ SH.δ₃ ∧ u₂' = SH.U_t u₂ v₂ ∧ w.re = SH.X_t u₂ v₂ ∧
          ((0 < v₂ ∧ u₂ = x₂ / 2 ∧ t₂ = v₂) ∨ (v₂ < 0 ∧ u₂ = x₂ / 2 - 1 / 2 ∧ t₂ = 1 / 2 + v₂))) ∨
        (SH.δ₃ < |v₂| ∧ SH.ε₂ ≤ |w.re| ∧ u₂' = SH.TD.PB.U u₂ v₂ ∧ w.re = SH.TD.PB.X u₂ v₂ ∧
          ((0 < v₂ ∧ u₂ = x₂ / 2 ∧ t₂ = v₂) ∨ (v₂ < 0 ∧ u₂ = x₂ / 2 - 1 / 2 ∧ t₂ = 1 / 2 + v₂))))) :
    (∃ m : ℤ, x₂ = x₁ + 2 * (m : ℝ)) ∧ t₁ = t₂ := by
  obtain ⟨u₁, v₁, _, hv1F, hs1⟩ := h1
  obtain ⟨u₂, v₂, _, hv2F, hs2⟩ := h2
  have hfinish : ∀ (hu : u₁ = u₂ + (k : ℝ)) (hv : v₁ = v₂)
      (hc1 : (0 < v₁ ∧ u₁ = x₁ / 2 ∧ t₁ = v₁) ∨ (v₁ < 0 ∧ u₁ = x₁ / 2 - 1 / 2 ∧ t₁ = 1 / 2 + v₁))
      (hc2 : (0 < v₂ ∧ u₂ = x₂ / 2 ∧ t₂ = v₂) ∨ (v₂ < 0 ∧ u₂ = x₂ / 2 - 1 / 2 ∧ t₂ = 1 / 2 + v₂)),
      (∃ m : ℤ, x₂ = x₁ + 2 * (m : ℝ)) ∧ t₁ = t₂ := by
    intro hu hv hc1 hc2
    subst hv
    rcases hc1 with ⟨hvpos, hu1, ht1⟩ | ⟨hvneg, hu1, ht1⟩ <;>
    rcases hc2 with ⟨hvpos2, hu2, ht2⟩ | ⟨hvneg2, hu2, ht2⟩
    · exact ⟨⟨-k, by push_cast; linarith⟩, by linarith⟩
    · linarith
    · linarith
    · exact ⟨⟨-k, by push_cast; linarith⟩, by linarith⟩
  have hsmooth_vs_outer : ∀ (ua va ub vb : ℝ) (ua' ub' : ℝ) (l : ℤ),
      ua' = ub' + (l : ℝ) → |va| ≤ SH.δ₃ → SH.δ₃ < |vb| → |vb| < SH.TD.δ_F →
      ua' = SH.U_t ua va → w.re = SH.X_t ua va →
      SH.ε₂ ≤ |w.re| → ub' = SH.TD.PB.U ub vb → w.re = SH.TD.PB.X ub vb → False := by
    intro ua va ub vb ua' ub' l hul hva hvb hvbF hua hXa hε2 hub hXb
    have hout := SH.hUX_t_outer ua va hva (hXa ▸ hε2)
    have hvb0 : |vb| < SH.TD.PB.δ₀ := by linarith [SH.TD.hδ_F_le, SH.TD.PB.hδ₀]
    have hsh := shift_UX_int C SH l ub vb hvb0
    have hpr := SH.TD.hUX_inj ua va (ub + (l : ℝ)) vb
      (hva.trans (SH.hδ₃_lt.le.trans SH.hδ₄_le)) hvbF.le
      (by rw [hsh.1, ← hout.1, ← hua, ← hub, hul])
      (by rw [hsh.2, ← hout.2, ← hXa, ← hXb])
    rw [hpr.2] at hva
    linarith
  rcases hs1 with ⟨hv1, hu1, hX1, hc1⟩ | ⟨hv1, hε1, hu1, hX1, hc1⟩ <;>
  rcases hs2 with ⟨hv2, hu2, hX2, hc2⟩ | ⟨hv2, hε2, hu2, hX2, hc2⟩
  · have hsh := shift_UX_t_int C SH k u₂ v₂ hv2
    have hpr := SH.hUX_t_inj u₁ v₁ (u₂ + (k : ℝ)) v₂ hv1 hv2
      (by rw [hsh.1, ← hu1, ← hu2, hu_shift]) (by rw [hsh.2, ← hX1, ← hX2])
    exact hfinish hpr.1 hpr.2 hc1 hc2
  · exact (hsmooth_vs_outer u₁ v₁ u₂ v₂ u₁' u₂' k hu_shift hv1 hv2 hv2F hu1 hX1 hε2 hu2 hX2).elim
  · exact (hsmooth_vs_outer u₂ v₂ u₁ v₁ u₂' u₁' (-k) (by push_cast; linarith) hv2 hv1 hv1F
      hu2 hX2 hε1 hu1 hX1).elim
  · have hv20 : |v₂| < SH.TD.PB.δ₀ := by linarith [SH.TD.hδ_F_le, SH.TD.PB.hδ₀]
    have hsh := shift_UX_int C SH k u₂ v₂ hv20
    have hpr := SH.TD.hUX_inj u₁ v₁ (u₂ + (k : ℝ)) v₂ hv1F.le hv2F.le
      (by rw [hsh.1, ← hu1, ← hu2, hu_shift]) (by rw [hsh.2, ← hX1, ← hX2])
    exact hfinish hpr.1 hpr.2 hc1 hc2

private lemma G_double_points {w : ℂ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi)
    (hw : (ζ (φ := φ)) ^ 2 = w) (p q : ℝ × ℝ) (heq : G C SH p = G C SH q) :
    (∃ m n : ℤ, q.1 = p.1 + 2 * (m : ℝ) ∧ q.2 = p.2 + (n : ℝ)) ∨
    ∃ a b c d : Circle, a ≠ c ∧ b ≠ d ∧
      (Complex.orthonormalBasisOneI.repr.symm (γ a) + Complex.orthonormalBasisOneI.repr.symm (γ c)) / 2 =
        (Complex.orthonormalBasisOneI.repr.symm (γ b) + Complex.orthonormalBasisOneI.repr.symm (γ d)) / 2 ∧
      ((Complex.orthonormalBasisOneI.repr.symm (γ b) - Complex.orthonormalBasisOneI.repr.symm (γ d)) / 2) ^ 2 /
        ((Real.sqrt 2 : ℂ) * (‖(Complex.orthonormalBasisOneI.repr.symm (γ b) -
          Complex.orthonormalBasisOneI.repr.symm (γ d)) / 2‖ : ℂ)) =
        w * (((Complex.orthonormalBasisOneI.repr.symm (γ a) - Complex.orthonormalBasisOneI.repr.symm (γ c)) / 2) ^ 2 /
          ((Real.sqrt 2 : ℂ) * (‖(Complex.orthonormalBasisOneI.repr.symm (γ a) -
            Complex.orthonormalBasisOneI.repr.symm (γ c)) / 2‖ : ℂ))) ∧
      ((Complex.orthonormalBasisOneI.repr.symm (γ b) + Complex.orthonormalBasisOneI.repr.symm (γ d)) / 2,
       (Complex.orthonormalBasisOneI.repr.symm (γ b) - Complex.orthonormalBasisOneI.repr.symm (γ d)) / 2) = G C SH p := by
  set t₁ := Int.fract (p.2 + 1 / 4)
  set t₂ := Int.fract (q.2 + 1 / 4)
  have ht1_0 : 0 ≤ t₁ := Int.fract_nonneg _
  have ht1_1 : t₁ < 1 := Int.fract_lt_one _
  have ht2_0 : 0 ≤ t₂ := Int.fract_nonneg _
  have ht2_1 : t₂ < 1 := Int.fract_lt_one _
  have hGt_eq : G_t C SH p.1 t₁ = G_t C SH q.1 t₂ := heq
  have hper_of : (∃ m : ℤ, q.1 = p.1 + 2 * (m : ℝ)) → t₁ = t₂ →
      ∃ m n : ℤ, q.1 = p.1 + 2 * (m : ℝ) ∧ q.2 = p.2 + (n : ℝ) := by
    rintro ⟨m, hm⟩ ht
    refine ⟨m, ⌊q.2 + 1 / 4⌋ - ⌊p.2 + 1 / 4⌋, hm, ?_⟩
    unfold t₁ t₂ Int.fract at ht
    push_cast; linarith
  by_cases hsmall : ‖(G_t C SH p.1 t₁).2‖ ≤ 6 * SH.ε₂
  · left
    have hsmall2 : ‖(G_t C SH q.1 t₂).2‖ ≤ 6 * SH.ε₂ := by rwa [← hGt_eq]
    obtain ⟨u₁', Q₁', w₁, hQ1, hmap1, hcl1⟩ := classify_small_point C SH hφ0 hφpi p.1 t₁ ht1_0 ht1_1 hsmall
    obtain ⟨u₂', Q₂', w₂, hQ2, hmap2, hcl2⟩ := classify_small_point C SH hφ0 hφpi q.1 t₂ ht2_0 ht2_1 hsmall2
    have hpair_eq : (C.tubePsi u₁' Q₁', C.T u₁' * w₁) = (C.tubePsi u₂' Q₂', C.T u₂' * w₂) := by
      rw [← hmap1, ← hmap2, hGt_eq]
    have hpsi_eq : C.tubePsi u₁' Q₁' = C.tubePsi u₂' Q₂' := congrArg Prod.fst hpair_eq
    have hinj := SH.TD.PB.hPsi_inj u₁' Q₁' u₂' Q₂' (hQ1.le.trans (by linarith [SH.TD.PB.hQ₀]))
      (hQ2.le.trans (by linarith [SH.TD.PB.hQ₀])) hpsi_eq
    obtain ⟨⟨k, hk⟩, _⟩ := hinj
    have hT_shift : ∀ (m : ℤ) (u : ℝ), C.T (u + m) = C.T u :=
      fun m u => periodic_int_shift C.T_per m u
    have hTeq : C.T u₁' = C.T u₂' := by rw [hk, hT_shift]
    have hweq : w₁ = w₂ := by
      have h2 := congrArg Prod.snd hpair_eq
      rw [hTeq] at h2
      have hTne : C.T u₂' ≠ 0 := by intro h0; have := C.norm_T u₂'; simp [h0] at this
      exact mul_left_cancel₀ hTne h2
    subst hweq
    have hζim : 0 < (ζ (φ := φ)).im := by
      simp only [ζ, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi
    cases hcl1 with
    | neck1 h1a h1b hu1 hw1 him1 hrot1 hnorm1 =>
      cases hcl2 with
      | neck1 h2a h2b hu2 hw2 _ _ _ =>
        have hτeq := neckCurve_injective C.hL SH.hδ₀ hφ0 hφpi (hw1.symm.trans hw2)
        apply hper_of ⟨-k, by push_cast; linarith⟩ (by linarith)
      | neck2 _ _ _ _ _ _ him2 _ _ => linarith
      | coneA _ _ _ _ _ _ hflat2 _ =>
        have hre : |w₁.re| ≤ SH.ε₁ := (Complex.abs_re_le_norm w₁).trans (hnorm1.trans (by linarith [SH.hε₁]))
        linarith [hflat2 hre]
      | coneB w0 _ _ hw_eq _ _ _ _ hflat2 _ =>
        have hnorm0 : ‖w0‖ ≤ SH.ε₁ / 2 := by
          have : ‖w₁‖ = ‖w0‖ := by rw [hw_eq, norm_mul, norm_ζ, one_mul]
          linarith
        have hre : |w0.re| ≤ SH.ε₁ := (Complex.abs_re_le_norm w0).trans (hnorm0.trans (by linarith [SH.hε₁]))
        have him0 : w0.im = 0 := hflat2 hre
        have hprod : starRingEnd ℂ (ζ (φ := φ)) * w₁ = w0 := by
          rw [hw_eq, ← mul_assoc, conj_ζ_mul_ζ, one_mul]
        rw [hprod, him0] at hrot1; linarith
    | neck2 τ₁ h1a h1b ht1 hu1 hw1 him1 hrot1 hnorm1 =>
      cases hcl2 with
      | neck1 _ _ _ _ him2 _ _ => linarith
      | neck2 τ₂ h2a h2b ht2 hu2 hw2 _ _ _ =>
        have hτeq : τ₁ = τ₂ := by
          have h1 := neg_inj.mp (hw1.symm.trans hw2)
          have h2 := neckCurve_injective C.hL SH.hδ₀ hφ0 hφpi h1
          linarith
        apply hper_of ⟨-k, by push_cast; linarith⟩ (by rw [ht1, ht2, hτeq])
      | coneA _ _ _ _ _ _ hflat2 _ =>
        have hre : |w₁.re| ≤ SH.ε₁ := (Complex.abs_re_le_norm w₁).trans (hnorm1.trans (by linarith [SH.hε₁]))
        linarith [hflat2 hre]
      | coneB w0 _ _ hw_eq _ _ _ _ hflat2 _ =>
        have hnorm0 : ‖w0‖ ≤ SH.ε₁ / 2 := by
          have : ‖w₁‖ = ‖w0‖ := by rw [hw_eq, norm_mul, norm_ζ, one_mul]
          linarith
        have hre : |w0.re| ≤ SH.ε₁ := (Complex.abs_re_le_norm w0).trans (hnorm0.trans (by linarith [SH.hε₁]))
        have him0 : w0.im = 0 := hflat2 hre
        have hprod : starRingEnd ℂ (ζ (φ := φ)) * w₁ = w0 := by
          rw [hw_eq, ← mul_assoc, conj_ζ_mul_ζ, one_mul]
        rw [hprod, him0] at hrot1; linarith
    | coneA u₁ v₁ hv1ne hv1F hcone1 hwre1 hflat1 hs1 =>
      cases hcl2 with
      | neck1 _ _ _ _ him2 _ hnorm2 =>
        have hre : |w₁.re| ≤ SH.ε₁ := (Complex.abs_re_le_norm w₁).trans (hnorm2.trans (by linarith [SH.hε₁]))
        linarith [hflat1 hre]
      | neck2 _ _ _ _ _ _ him2 _ hnorm2 =>
        have hre : |w₁.re| ≤ SH.ε₁ := (Complex.abs_re_le_norm w₁).trans (hnorm2.trans (by linarith [SH.hε₁]))
        linarith [hflat1 hre]
      | coneA u₂ v₂ hv2ne hv2F _ _ _ hs2 =>
        have hcm := coneA_match_same C SH hk ⟨u₁, v₁, hv1ne, hv1F, hs1⟩ ⟨u₂, v₂, hv2ne, hv2F, hs2⟩
        exact hper_of hcm.1 hcm.2
      | coneB w0 _ _ hw_eq _ _ hcone2 hwre2 _ _ =>
        exfalso
        have hne := cone_disjoint_rot (norm_ζ (φ := φ)) hζim SH.hc_ang0.le SH.hc_ang1 SH.hc_ang2
          hwre1 hwre2 hcone1 hcone2
        have hreim1 : (w₁.re : ℂ) + Complex.I * (w₁.im : ℂ) = w₁ := by
          rw [mul_comm Complex.I]; exact Complex.re_add_im w₁
        have hreim2 : (w0.re : ℂ) + Complex.I * (w0.im : ℂ) = w0 := by
          rw [mul_comm Complex.I]; exact Complex.re_add_im w0
        rw [hreim1, hreim2] at hne
        exact hne hw_eq
    | coneB w0₁ u₁ v₁ hw_eq1 hv1ne hv1F hcone1 hwre1 hflat1 hs1 =>
      cases hcl2 with
      | neck1 _ _ _ _ _ hrot2 hnorm2 =>
        have hnorm0 : ‖w0₁‖ ≤ SH.ε₁ / 2 := by
          have : ‖w₁‖ = ‖w0₁‖ := by rw [hw_eq1, norm_mul, norm_ζ, one_mul]
          linarith
        have hre : |w0₁.re| ≤ SH.ε₁ := (Complex.abs_re_le_norm w0₁).trans (hnorm0.trans (by linarith [SH.hε₁]))
        have him0 : w0₁.im = 0 := hflat1 hre
        have hprod : starRingEnd ℂ (ζ (φ := φ)) * w₁ = w0₁ := by
          rw [hw_eq1, ← mul_assoc, conj_ζ_mul_ζ, one_mul]
        rw [hprod, him0] at hrot2; linarith
      | neck2 _ _ _ _ _ _ _ hrot2 hnorm2 =>
        have hnorm0 : ‖w0₁‖ ≤ SH.ε₁ / 2 := by
          have : ‖w₁‖ = ‖w0₁‖ := by rw [hw_eq1, norm_mul, norm_ζ, one_mul]
          linarith
        have hre : |w0₁.re| ≤ SH.ε₁ := (Complex.abs_re_le_norm w0₁).trans (hnorm0.trans (by linarith [SH.hε₁]))
        have him0 : w0₁.im = 0 := hflat1 hre
        have hprod : starRingEnd ℂ (ζ (φ := φ)) * w₁ = w0₁ := by
          rw [hw_eq1, ← mul_assoc, conj_ζ_mul_ζ, one_mul]
        rw [hprod, him0] at hrot2; linarith
      | coneA _ _ _ _ hcone2 hwre2 _ _ =>
        exfalso
        have hne := cone_disjoint_rot (norm_ζ (φ := φ)) hζim SH.hc_ang0.le SH.hc_ang1 SH.hc_ang2
          hwre2 hwre1 hcone2 hcone1
        have hreim1 : (w₁.re : ℂ) + Complex.I * (w₁.im : ℂ) = w₁ := by
          rw [mul_comm Complex.I]; exact Complex.re_add_im w₁
        have hreim2 : (w0₁.re : ℂ) + Complex.I * (w0₁.im : ℂ) = w0₁ := by
          rw [mul_comm Complex.I]; exact Complex.re_add_im w0₁
        rw [hreim1, hreim2] at hne
        exact hne hw_eq1
      | coneB w0₂ u₂ v₂ hw_eq2 hv2ne hv2F _ _ _ hs2 =>
        have hw0_eq : w0₁ = w0₂ := by
          have hζne : ζ (φ := φ) ≠ 0 := by intro h0; have := norm_ζ (φ := φ); simp [h0] at this
          exact mul_left_cancel₀ hζne (hw_eq1.symm.trans hw_eq2)
        subst hw0_eq
        have hcm := coneA_match_same C SH (t₁ := 1 - t₁) (t₂ := 1 - t₂) hk
          ⟨u₁, v₁, hv1ne, hv1F, hs1⟩ ⟨u₂, v₂, hv2ne, hv2F, hs2⟩
        exact hper_of hcm.1 (by linarith [hcm.2])
  · -- Large norm: 6 * ε₂ < ‖(G_t p.1 t₁).2‖ = ‖(G_t q.1 t₂).2‖!
    -- Therefore BOTH (p.1, t₁) and (q.1, t₂) MUST lie in untouched chordA or chordB!
    push Not at hsmall
    have hlarge_chord : ∀ x t, 0 ≤ t → t < 1 → 6 * SH.ε₂ < ‖(G_t C SH x t).2‖ →
        (SH.δ₃ < t ∧ t < 1 / 2 - SH.δ₃ ∧ G_t C SH x t = chordXY C x t) ∨
        (1 / 2 + SH.δ₃ < t ∧ t < 1 - SH.δ₃ ∧ G_t C SH x t = rotZ (φ := φ) (chordXY C x (1 - t))) := by
      intro x t ht0 ht1 hlg
      have hδ0 := SH.hδ₀; have hδ0_lt := SH.hδ₀_lt; have hδ3 := SH.hδ₃_lt; have hδ4 := SH.hδ₄_lt
      have hneck_le : ∀ τ, |τ| ≤ SH.δ₀ → ‖neckCurve C.L SH.δ₀ φ τ‖ ≤ 6 * SH.ε₂ := fun τ hτ => by
        rw [norm_neckCurve C.hL hδ0]
        exact (neckRad_le C.hL hδ0 hτ).trans (SH.hLδ₀_le.trans (by linarith [SH.hε₁, SH.hε₂_eq]))
      unfold G_t at hlg ⊢
      by_cases c1 : t < SH.δ₀
      · rw [if_pos c1] at hlg
        exfalso
        have h2 : ‖(neck2XY C SH x t).2‖ = ‖neckCurve C.L SH.δ₀ φ (-t)‖ := by
          simp only [neck2XY, tubeMap, norm_mul, C.norm_T, one_mul]
          have : ((-neckCurve C.L SH.δ₀ φ (-t)).re : ℂ) +
              Complex.I * ((-neckCurve C.L SH.δ₀ φ (-t)).im : ℂ) = -neckCurve C.L SH.δ₀ φ (-t) := by
            rw [mul_comm Complex.I]; exact Complex.re_add_im _
          rw [this, norm_neg]
        rw [h2] at hlg; linarith [hneck_le (-t) (by rw [abs_neg, abs_of_nonneg ht0]; exact c1.le)]
      · push Not at c1
        by_cases c2 : t ≤ 1 / 2 - SH.δ₀
        · rw [if_neg (not_lt.mpr c1), if_pos c2] at hlg ⊢
          unfold regionAXY at hlg ⊢
          by_cases c2a : t < SH.δ₃
          · rw [if_pos c2a] at hlg
            have hb := (SH.hG_A_cone (x / 2) t (by rw [abs_of_pos (by linarith)]; exact c2a.le)).2.2
            linarith
          · push Not at c2a
            by_cases c2b : t ≤ 1 / 2 - SH.δ₃
            · rw [if_neg (not_lt.mpr c2a), if_pos c2b] at hlg ⊢
              have hlt1 : SH.δ₃ < t := by
                rcases lt_or_eq_of_le c2a with h | h
                · exact h
                · exfalso; subst h
                  have houter := SH.hG_A_outer (x / 2) SH.δ₃ (by rw [abs_of_pos (by linarith)])
                    (by rw [abs_of_pos (by linarith)]; exact hδ3)
                  have hb := (SH.hG_A_cone (x / 2) SH.δ₃ (by rw [abs_of_pos (by linarith)])).2.2
                  change ‖(chordXY C x SH.δ₃).2‖ > 6 * SH.ε₂ at hlg
                  have : chordXY C x SH.δ₃ = SH.G_A (x / 2) SH.δ₃ := houter.symm
                  rw [this] at hlg; linarith
              have hlt2 : t < 1 / 2 - SH.δ₃ := by
                rcases lt_or_eq_of_le c2b with h | h
                · exact h
                · exfalso; subst h
                  have houter := G_A_right_eq_chord C SH x (1 / 2 - SH.δ₃) (by linarith) le_rfl
                  have hb := (SH.hG_A_cone (x / 2 - 1 / 2) ((1 / 2 - SH.δ₃) - 1 / 2)
                    (by rw [abs_of_neg (by linarith)]; linarith)).2.2
                  rw [← houter] at hlg; linarith
              exact Or.inl ⟨hlt1, hlt2, rfl⟩
            · push Not at c2b
              rw [if_neg (not_lt.mpr c2a), if_neg (not_le.mpr c2b)] at hlg
              have hb := (SH.hG_A_cone (x / 2 - 1 / 2) (t - 1 / 2)
                (by rw [abs_of_neg (by linarith)]; linarith)).2.2
              linarith
        · push Not at c2
          by_cases c3 : t < 1 / 2 + SH.δ₀
          · rw [if_neg (not_lt.mpr c1), if_neg (not_le.mpr c2), if_pos c3] at hlg
            exfalso
            have h2 : ‖(neck1XY C SH x (t - 1 / 2)).2‖ = ‖neckCurve C.L SH.δ₀ φ (t - 1 / 2)‖ := by
              simp only [neck1XY, tubeMap, norm_mul, C.norm_T, one_mul]
              have : ((neckCurve C.L SH.δ₀ φ (t - 1 / 2)).re : ℂ) +
                  Complex.I * ((neckCurve C.L SH.δ₀ φ (t - 1 / 2)).im : ℂ) =
                  neckCurve C.L SH.δ₀ φ (t - 1 / 2) := by
                rw [mul_comm Complex.I]; exact Complex.re_add_im _
              rw [this]
            rw [h2] at hlg; linarith [hneck_le (t - 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)]
          · push Not at c3
            by_cases c4 : t ≤ 1 - SH.δ₀
            · rw [if_neg (not_lt.mpr c1), if_neg (not_le.mpr c2), if_neg (not_lt.mpr c3),
                if_pos c4] at hlg ⊢
              have hlg' : 6 * SH.ε₂ < ‖(regionAXY C SH x (1 - t)).2‖ := by
                simpa [rotZ, norm_mul, norm_ζ] using hlg
              unfold regionAXY at hlg' ⊢
              by_cases c4a : 1 - t < SH.δ₃
              · rw [if_pos c4a] at hlg'
                have hb := (SH.hG_A_cone (x / 2) (1 - t) (by rw [abs_of_pos (by linarith)]; exact c4a.le)).2.2
                linarith
              · push Not at c4a
                by_cases c4b : 1 - t ≤ 1 / 2 - SH.δ₃
                · rw [if_neg (not_lt.mpr c4a), if_pos c4b] at hlg' ⊢
                  have hlt1 : 1 / 2 + SH.δ₃ < t := by
                    rcases lt_or_eq_of_le c4b with h | h
                    · linarith
                    · exfalso
                      have houter := G_A_right_eq_chord C SH x (1 - t) (by linarith) c4b
                      have hb := (SH.hG_A_cone (x / 2 - 1 / 2) ((1 - t) - 1 / 2)
                        (by rw [abs_of_neg (by linarith)]; linarith)).2.2
                      rw [← houter] at hlg'; linarith
                  have hlt2 : t < 1 - SH.δ₃ := by
                    rcases lt_or_eq_of_le c4a with h | h
                    · linarith
                    · exfalso
                      have houter := SH.hG_A_outer (x / 2) (1 - t) (by rw [abs_of_pos (by linarith)]; exact c4a)
                        (by rw [abs_of_pos (by linarith)]; linarith)
                      have hb := (SH.hG_A_cone (x / 2) (1 - t) (by rw [abs_of_pos (by linarith)]; linarith)).2.2
                      have : chordXY C x (1 - t) = SH.G_A (x / 2) (1 - t) := houter.symm
                      rw [this] at hlg'; linarith
                  exact Or.inr ⟨hlt1, hlt2, rfl⟩
                · push Not at c4b
                  rw [if_neg (not_lt.mpr c4a), if_neg (not_le.mpr c4b)] at hlg'
                  have hb := (SH.hG_A_cone (x / 2 - 1 / 2) ((1 - t) - 1 / 2)
                    (by rw [abs_of_neg (by linarith)]; linarith)).2.2
                  linarith
            · push Not at c4
              rw [if_neg (not_lt.mpr c1), if_neg (not_le.mpr c2), if_neg (not_lt.mpr c3),
                if_neg (not_le.mpr c4)] at hlg
              exfalso
              have h2 : ‖(neck2XY C SH x (t - 1)).2‖ = ‖neckCurve C.L SH.δ₀ φ (-(t - 1))‖ := by
                simp only [neck2XY, tubeMap, norm_mul, C.norm_T, one_mul]
                have : ((-neckCurve C.L SH.δ₀ φ (-(t - 1))).re : ℂ) +
                    Complex.I * ((-neckCurve C.L SH.δ₀ φ (-(t - 1))).im : ℂ) =
                    -neckCurve C.L SH.δ₀ φ (-(t - 1)) := by
                  rw [mul_comm Complex.I]; exact Complex.re_add_im _
                rw [this, norm_neg]
              rw [h2] at hlg; linarith [hneck_le (-(t - 1)) (by rw [abs_of_pos (by linarith)]; linarith)]
    have h1 := hlarge_chord p.1 t₁ ht1_0 ht1_1 hsmall
    have h2 := hlarge_chord q.1 t₂ ht2_0 ht2_1 (hGt_eq ▸ hsmall)
    rcases h1 with ⟨ha1, hb1, heq1⟩ | ⟨ha1, hb1, heq1⟩ <;>
    rcases h2 with ⟨ha2, hb2, heq2⟩ | ⟨ha2, hb2, heq2⟩
    · left
      have hc := chordXY_inj C (by linarith [SH.hδ₀, SH.hδ₀_lt]) (by linarith [SH.hδ₀, SH.hδ₀_lt])
        (by linarith [SH.hδ₀, SH.hδ₀_lt]) (by linarith [SH.hδ₀, SH.hδ₀_lt])
        (heq1.symm.trans (hGt_eq.trans heq2))
      exact hper_of hc.1 hc.2
    · right
      have hwit := chord_crossing_witness C hw
        (by linarith [SH.hδ₀, SH.hδ₀_lt]) (by linarith [SH.hδ₀, SH.hδ₀_lt])
        (by linarith [SH.hδ₀, SH.hδ₀_lt]) (by linarith [SH.hδ₀, SH.hδ₀_lt])
        (heq1.symm.trans (hGt_eq.trans heq2))
      simpa only [G, ← heq1] using hwit
    · right
      have hwit := chord_crossing_witness C hw
        (by linarith [SH.hδ₀, SH.hδ₀_lt]) (by linarith [SH.hδ₀, SH.hδ₀_lt])
        (by linarith [SH.hδ₀, SH.hδ₀_lt]) (by linarith [SH.hδ₀, SH.hδ₀_lt])
        (heq2.symm.trans (hGt_eq.symm.trans heq1))
      have h2' : chordXY C q.1 t₂ = G C SH p := heq2.symm.trans hGt_eq.symm
      simpa only [← h2'] using hwit
    · left
      have hrot_eq : chordXY C p.1 (1 - t₁) = chordXY C q.1 (1 - t₂) :=
        (rotZ_cle (φ := φ)).injective (heq1.symm.trans (hGt_eq.trans heq2))
      have hc := chordXY_inj C (by linarith [SH.hδ₀, SH.hδ₀_lt]) (by linarith [SH.hδ₀, SH.hδ₀_lt])
        (by linarith [SH.hδ₀, SH.hδ₀_lt]) (by linarith [SH.hδ₀, SH.hδ₀_lt]) hrot_eq
      exact hper_of hc.1 (by linarith [hc.2])

end GlobalTorus

end CurveData

end InscribedRectH1

theorem InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_case1Proof :
    OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H1 := by
  intro γ hγ w hw hw1
  obtain ⟨ζ, φ, hφ0, hφpi, hζeq, _, hζsq, _⟩ := InscribedRectH1.exists_unit_sqrt hw hw1
  obtain ⟨C⟩ := InscribedRectH1.exists_curveData γ hγ
  obtain ⟨SH⟩ := C.exists_smoothedHalfData hφ0 hφpi
  refine ⟨InscribedRectH1.CurveData.GlobalTorus.G C SH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    exact (InscribedRectH1.CurveData.GlobalTorus.G_local_model C SH hφ0 hφpi p).1
  · intro p
    exact (InscribedRectH1.CurveData.GlobalTorus.G_local_model C SH hφ0 hφpi p).2.1
  · intro x y
    exact InscribedRectH1.CurveData.GlobalTorus.G_periods C SH x y
  · intro p
    exact (InscribedRectH1.CurveData.GlobalTorus.G_local_model C SH hφ0 hφpi p).2.2.1
  · intro p q heq
    have hw' : (InscribedRectH1.CurveData.GlobalTorus.ζ (φ := φ)) ^ 2 = w := by
      simpa [InscribedRectH1.CurveData.GlobalTorus.ζ, hζeq] using hζsq
    exact InscribedRectH1.CurveData.GlobalTorus.G_double_points C SH hφ0 hφpi hw' p q heq
  · intro p
    exact (InscribedRectH1.CurveData.GlobalTorus.G_local_model C SH hφ0 hφpi p).2.2.2




-- Step InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1.R1.H1.R1.H2
-- Credit: @YevhenDiachenko0
-- Proof: write f as z^2 times the real function (sqrt 2 |z|)^(-1) and compute its real derivative;
-- with u = z/|z| one gets Df(a) = (2ua - u^2 <u,a>)/sqrt 2, and a direct computation using
-- |u| = 1 shows that Df preserves Im(conj a * b).

open Complex ContDiff

namespace OMA.P_InscribedSquareR1H1R1H1R1H2

lemma f_eq : (fun z : ℂ => z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))) =
    (id * id * ⇑ofRealCLM ∘ (fun y : ℝ => y⁻¹) ∘ fun y : ℂ => Real.sqrt 2 * Real.sqrt (‖y‖ ^ 2)) := by
  funext z
  simp only [Pi.mul_apply, id, Function.comp_apply, ofRealCLM_apply]
  rw [Real.sqrt_sq (norm_nonneg z), div_eq_mul_inv, pow_two]
  push_cast
  ring

lemma f_eq' : (fun z : ℂ => z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))) =
    fun z : ℂ => z ^ 2 * ofRealCLM ((Real.sqrt 2 * ‖z‖)⁻¹) := by
  funext z
  simp only [ofRealCLM_apply]
  rw [div_eq_mul_inv]
  push_cast
  ring

lemma fderiv_f (z : ℂ) (hz : z ≠ 0) (a : ℂ) :
    fderiv ℝ (fun z : ℂ => z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))) z a =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (2 * (z / (‖z‖ : ℂ)) * a - (z / (‖z‖ : ℂ)) ^ 2 *
        (((z / (‖z‖ : ℂ)).re * a.re + (z / (‖z‖ : ℂ)).im * a.im : ℝ) : ℂ)) := by
  have hn : ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := (h1.sqrt hn).const_mul (Real.sqrt 2)
  have hc : Real.sqrt 2 * Real.sqrt (‖z‖ ^ 2) ≠ 0 := by positivity
  have h3 := (hasDerivAt_inv hc).comp_hasFDerivAt z h2
  have h4 := (ofRealCLM.hasFDerivAt).comp z h3
  have h5 := ((hasFDerivAt_id z).mul (hasFDerivAt_id z)).mul h4
  rw [f_eq, h5.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ofRealCLM_apply, Pi.mul_apply, id,
    Function.comp_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg z),
    Complex.inner, nsmul_eq_mul, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  have hr : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hz
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hr' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
  have hs' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  push_cast
  field_simp
  ring

lemma key (u a b : ℂ) (hu : u.re ^ 2 + u.im ^ 2 = 1) (k : ℝ) (hk : k ^ 2 = 1 / 2) :
    (starRingEnd ℂ ((k : ℂ) * (2 * u * a - u ^ 2 * ((u.re * a.re + u.im * a.im : ℝ) : ℂ))) *
      ((k : ℂ) * (2 * u * b - u ^ 2 * ((u.re * b.re + u.im * b.im : ℝ) : ℂ)))).im =
      (starRingEnd ℂ a * b).im := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, pow_two, map_mul, map_sub]
  norm_num
  linear_combination
    ((4 * (u.re ^ 2 + u.im ^ 2) - 2 * (u.re ^ 2 + u.im ^ 2) ^ 2) * (a.re * b.im - a.im * b.re)) * hk +
    (-((u.re ^ 2 + u.im ^ 2) - 1) * (a.re * b.im - a.im * b.re)) * hu

theorem h2 : OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H2
  intro f z hz
  simp only [f]
  have hr : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hz
  have hc : Real.sqrt 2 * ‖z‖ ≠ 0 := by positivity
  refine ⟨?_, fun a b => ?_⟩
  · rw [f_eq']
    exact (contDiffAt_id.pow 2).mul (ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul (contDiffAt_norm ℝ hz)).inv hc))
  · rw [fderiv_f z hz a, fderiv_f z hz b]
    apply key
    · rw [Complex.div_ofReal_re, Complex.div_ofReal_im, div_pow, div_pow, ← add_div,
        div_eq_one_iff_eq (pow_ne_zero 2 hr), Complex.sq_norm, Complex.normSq_apply]
      ring
    · rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

end OMA.P_InscribedSquareR1H1R1H1R1H2

theorem InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_case2Proof : OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H2 :=
  OMA.P_InscribedSquareR1H1R1H1R1H2.h2


theorem OMA.solution : OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1.H1 :=
  OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.main InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_case1Proof InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_case2Proof
