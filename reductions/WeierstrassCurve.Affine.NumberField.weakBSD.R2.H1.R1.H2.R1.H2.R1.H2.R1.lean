import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Zero symmetry and a bound for logarithmic derivatives

Separate the reflected zero multiplicities of the regular Fourier factor from
an estimate for the sum of its two logarithmic derivatives. The first removes
the poles in that sum. A sublinear bound on arbitrarily large circles then
forces it to be constant, by the Cauchy estimate. The real theta profile fixes
the phase in the resulting exponential reflection formula.
-/

-- Credit: @theopavlove

open Complex MeasureTheory Set Filter Metric
open scoped FourierTransform Real RealInnerProductSpace ComplexConjugate Topology

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H2_R1

private theorem constant_of_circles (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (bound : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ ρ > R, ∀ w : ℂ, ‖w‖ = ρ → ‖g w‖ ≤ ε * ρ) : ∀ z, g z = g 0 := by
  have hd (z : ℂ) : deriv g z = 0 := by
    by_contra hz
    have hpos : 0 < ‖deriv g z‖ := norm_pos_iff.mpr hz
    obtain ⟨ρ, hρ, hbound⟩ := bound (‖deriv g z‖ / 4) (by positivity)
      (2 * ‖z‖ + 1) (by positivity)
    have hhalf : 0 < ρ / 2 := by linarith [norm_nonneg z]
    have hball {w : ℂ} (hw : ‖w‖ < ρ) : ‖g w‖ ≤ ‖deriv g z‖ / 4 * ρ := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := ρ)) hg.diffContOnCl
      · intro v hv
        exact hbound v (by simpa only [Metric.mem_sphere, dist_zero_right] using
          Metric.frontier_ball_subset_sphere hv)
      · exact subset_closure (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    have hsphere (w : ℂ) (hw : w ∈ sphere z (ρ / 2)) :
        ‖g w‖ ≤ ‖deriv g z‖ / 4 * ρ := by
      apply hball
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      have hnorm : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - z) z
      linarith
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf hg.diffContOnCl hsphere
    rw [le_div_iff₀ hhalf] at h
    nlinarith [mul_pos hpos hhalf]
  exact fun z ↦ is_const_of_deriv_eq_zero hg hd z 0

private theorem reflected_quotient {F : ℂ → ℂ} (entire : ∀ z, AnalyticAt ℂ F z)
    (h₀ : F 0 ≠ 0)
    (orders : ∀ z : ℂ, meromorphicOrderAt (fun w : ℂ => F (-w)) z = meromorphicOrderAt F z) :
    ∃ Q : ℂ → ℂ, (∀ z, AnalyticAt ℂ Q z) ∧ (∀ z, Q z ≠ 0) ∧
      ∀ z, F (-z) = Q z * F z := by
  let G : ℂ → ℂ := fun z ↦ F (-z)
  have hG (z : ℂ) : AnalyticAt ℂ G z := (entire (-z)).comp (by fun_prop)
  have hFmer : Meromorphic F := fun z ↦ (entire z).meromorphicAt
  have hGmer : Meromorphic G := fun z ↦ (hG z).meromorphicAt
  have h0 : meromorphicOrderAt F 0 = 0 :=
    (entire 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h₀
  have hfin : ∀ z, meromorphicOrderAt F z ≠ ⊤ :=
    hFmer.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨0, by simp [h0]⟩
  let Q := toMeromorphicNFOn (G / F) univ
  have hdiv : MeromorphicOn (G / F) univ := (hGmer.div hFmer).meromorphicOn
  have hNF (z : ℂ) : MeromorphicNFAt Q z :=
    meromorphicNFOn_toMeromorphicNFOn _ _ (mem_univ z)
  have horder (z : ℂ) : meromorphicOrderAt Q z = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hdiv (mem_univ z),
      meromorphicOrderAt_div (hGmer z) (hFmer z)]
    change meromorphicOrderAt G z - meromorphicOrderAt F z = 0
    rw [orders z]
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hfin z)
    rw [← hm]
    simp
  have ha (z : ℂ) : AnalyticAt ℂ Q z :=
    (hNF z).meromorphicOrderAt_nonneg_iff_analyticAt.mp (ge_of_eq (horder z))
  refine ⟨Q, ha, fun z ↦ (hNF z).meromorphicOrderAt_eq_zero_iff.mp (horder z), ?_⟩
  have hQeq (z : ℂ) (hz : F z ≠ 0) : Q z = G z / F z := by
    dsimp only [Q]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hdiv (mem_univ z)]
    exact congrFun (toMeromorphicNFAt_eq_self.mpr ((hG z).div (entire z) hz).meromorphicNFAt) z
  have he : (Q * F) =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [(entire 0).continuousAt.eventually_ne h₀] with z hz
    change Q z * F z = G z
    rw [hQeq z hz, div_mul_cancel₀ _ hz]
  have hf : Q * F = G := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ ↦ (ha z).mul (entire z)) (fun z _ ↦ hG z) he
  exact fun z ↦ congrFun hf.symm z

private theorem exp_reflection {F Q : ℂ → ℂ}
    (hF : ∀ z, AnalyticAt ℂ F z) (hQ : ∀ z, AnalyticAt ℂ Q z)
    (h₀ : F 0 ≠ 0) (hQnz : ∀ z, Q z ≠ 0) (hfac : ∀ z, F (-z) = Q z * F z)
    (bound : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → ∃ ρ > R,
      ∀ z : ℂ, ‖z‖ = ρ → F z ≠ 0 ∧ F (-z) ≠ 0 ∧
        ‖deriv F z / F z + deriv F (-z) / F (-z)‖ ≤ ε * ρ) :
    ∀ z : ℂ, F (-z) = Complex.exp ((-2 * (deriv F 0 / F 0)) * z) * F z := by
  let H : ℂ → ℂ := fun z ↦ deriv Q z / Q z
  have hH (z : ℂ) : AnalyticAt ℂ H z := (hQ z).deriv.div (hQ z) (hQnz z)
  have hder (z : ℂ) : deriv F (-z) * (-1) = deriv Q z * F z + Q z * deriv F z := by
    have h := ((hF (-z)).differentiableAt.hasDerivAt.comp z (hasDerivAt_neg z)).deriv
    change deriv (fun w ↦ F (-w)) z = _ at h
    rw [show (fun w ↦ F (-w)) = (fun w ↦ Q w * F w) from funext hfac] at h
    exact h.symm.trans (((hQ z).differentiableAt.hasDerivAt.mul
      (hF z).differentiableAt.hasDerivAt).deriv)
  have hlog (z : ℂ) (hz : F z ≠ 0) :
      deriv F z / F z + deriv F (-z) / F (-z) = -H z := by
    dsimp [H]
    rw [hfac z]
    field_simp [hz, hQnz z]
    linear_combination -(hder z)
  have heq : ∀ z, H z = H 0 := constant_of_circles H (fun z ↦ (hH z).differentiableAt) (by
    intro ε hε R hR
    obtain ⟨ρ, hρ, hr⟩ := bound ε hε R hR
    refine ⟨ρ, hρ, fun z hz ↦ ?_⟩
    obtain ⟨hn, _, hb⟩ := hr z hz
    simpa only [hlog z hn, norm_neg] using hb)
  have hvalue : H 0 = -2 * (deriv F 0 / F 0) := by
    have h := hlog 0 h₀
    rw [neg_zero] at h
    linear_combination h
  let c := H 0
  let U : ℂ → ℂ := fun z ↦ Complex.exp (-c * z) * Q z
  have hU (z : ℂ) : HasDerivAt U 0 z := by
    have hd : deriv Q z = c * Q z := (div_eq_iff (hQnz z)).mp (heq z)
    have hu := (((hasDerivAt_id z).const_mul (-c)).cexp).mul (hQ z).differentiableAt.hasDerivAt
    have he : Complex.exp (-c * z) * (-c * 1) * Q z +
        Complex.exp (-c * z) * deriv Q z = 0 := by
      rw [hd]
      ring
    simp only [id_eq, he] at hu
    change HasDerivAt ((fun w : ℂ ↦ Complex.exp (-c * w)) * Q) 0 z
    exact hu
  have h1 : Q 0 = 1 := by
    have h := hfac 0
    rw [neg_zero] at h
    apply mul_right_cancel₀ h₀
    simpa only [one_mul] using h.symm
  have hconst (z : ℂ) : U z = 1 := by
    have h := is_const_of_deriv_eq_zero (fun w ↦ (hU w).differentiableAt)
      (fun w ↦ (hU w).deriv) z 0
    simpa only [U, mul_zero, Complex.exp_zero, one_mul, h1] using h
  intro z
  have hQexp : Q z = Complex.exp (c * z) := by
    have h := congrArg (fun t : ℂ ↦ Complex.exp (c * z) * t) (hconst z)
    simpa only [U, mul_one, ← mul_assoc, ← Complex.exp_add,
      neg_mul, add_neg_cancel, Complex.exp_zero, one_mul] using h
  rw [hfac, hQexp, show c = _ from hvalue]

-- The next two lemmas adapt the reality and slope arguments in Cameron-Lyons's parent reduction.
private theorem hermitian {p : ℝ → ℂ} (hp : ∀ t, conj (p t) = p t) (y : ℝ) :
    𝓕 p (-y) = conj (𝓕 p y) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul, inner_neg_right, map_mul, hp, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

private theorem real_part_zero {p : ℝ → ℂ} {F : ℂ → ℂ} {r : ℕ}
    (hF : DifferentiableAt ℂ F 0)
    (model : ∀ y : ℝ, 𝓕 p y = (y : ℂ)^r * F y) (hp : ∀ t, conj (p t) = p t) :
    (deriv F 0 / F 0).re = 0 := by
  have evenN (y : ℝ) : ‖F (-(y : ℂ))‖ = ‖F (y : ℂ)‖ := by
    by_cases z : y = 0
    · simp [z]
    have h := congrArg (fun x : ℂ => ‖x‖) (hermitian hp y)
    rw [model, model, Complex.ofReal_neg, Complex.norm_conj, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_neg] at h
    exact mul_left_cancel₀ (pow_ne_zero r (norm_ne_zero_iff.mpr (by exact_mod_cast z))) h
  let s := fun t : ℝ => ‖F (t : ℂ)‖^2
  let d := 2 * inner ℝ (F 0) (deriv F 0)
  have hC : HasDerivAt F (deriv F 0) ((0 : ℝ) : ℂ) := by simpa using hF.hasDerivAt
  have ds : HasDerivAt s d 0 := by simpa [s, d] using hC.comp_ofReal.norm_sq
  have dm : HasDerivAt s d (-(0 : ℝ)) := by simpa using ds
  have negs : (s ∘ Neg.neg) = s := funext (fun t => by simp [s, evenN])
  have dn := dm.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [negs] at dn
  have z := ds.unique dn
  dsimp [d] at z
  change 2 * (deriv F 0 * conj (F 0)).re = _ at z
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at z
  rw [Complex.div_re, ← add_div]
  apply div_eq_zero_iff.mpr
  left
  linarith

/-- The zero multiplicities of the regular Fourier factor are invariant by reflection. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∀ (r : ℕ) (F : ℂ → ℂ), (∀ z, AnalyticAt ℂ F z) → F 0 ≠ 0 →
      (∀ y : ℝ, 𝓕 p y = (y : ℂ)^r * F y) →
      ∀ z : ℂ, meromorphicOrderAt (fun w : ℂ => F (-w)) z = meromorphicOrderAt F z

/-- The sum of logarithmic derivatives has sublinear growth on cofinally many
zero-free circles. This does not assert cancellation of its poles. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∀ (r : ℕ) (F : ℂ → ℂ), (∀ z, AnalyticAt ℂ F z) → F 0 ≠ 0 →
      (∀ y : ℝ, 𝓕 p y = (y : ℂ)^r * F y) →
      ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → ∃ ρ > R,
        ∀ z : ℂ, ‖z‖ = ρ → F z ≠ 0 ∧ F (-z) ≠ 0 ∧
          ‖deriv F z / F z + deriv F (-z) / F (-z)‖ ≤ ε * ρ

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro hzeros hgrow K _ _ _ E _ d W U p hi r F hF h₀ model b J k _ hk
  obtain ⟨Q, hQ, hQnz, hfac⟩ := reflected_quotient hF h₀ (hzeros K E hi r F hF h₀ model)
  have href := exp_reflection hF hQ h₀ hQnz hfac (hgrow K E hi r F hF h₀ model)
  have hp (t : ℝ) : conj (p t) = p t := by
    simp only [p, U, map_mul, Complex.conj_ofReal, Complex.conj_tsum, map_intCast]
  have hreal := real_part_zero (hF 0).differentiableAt model hp
  have hb : (b : ℂ) * Complex.I = deriv F 0 / F 0 := by
    simpa [b, hreal] using Complex.re_add_im (deriv F 0 / F 0)
  have hev (z : ℂ) : J (-z) = J z := by
    dsimp only [J]
    rw [href, hb, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hd : iteratedDeriv k (fun z : ℂ ↦ J (-z)) 0 = iteratedDeriv k J 0 :=
    congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv k f 0) (funext hev)
  rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, hk.neg_one_pow] at hd
  linear_combination -hd / 2

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H2_R1
