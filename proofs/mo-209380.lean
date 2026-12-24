import OMAStatements.S_mo_209380
import Mathlib

open OMA.S_mo_209380 Set MeasureTheory
open scoped ContDiff

namespace OMA.P_mo_209380

noncomputable def b : ContDiffBump (0 : ℝ) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def a (x : ℝ) : ℝ := x * b x

lemma smoothB : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
lemma smoothA : ContDiff ℝ ∞ a := contDiff_id.mul smoothB
lemma smoothD {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp h).2

lemma suppA : tsupport a ⊆ Metric.closedBall 0 1 := by
  exact tsupport_mul_subset_right.trans (by rw [b.tsupport_eq]; rfl)

lemma suppB : tsupport (b : ℝ → ℝ) ⊆ Metric.closedBall 0 1 := by
  rw [b.tsupport_eq]; rfl

lemma zeroOut {g : ℝ → ℝ} (h : tsupport g ⊆ Metric.closedBall 0 1)
    {x : ℝ} (hx : 1 < |x|) : g x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have hh := h hm
  apply not_le.mpr hx
  simpa [Metric.mem_closedBall, Real.dist_eq] using hh

lemma parityD {g : ℝ → ℝ} {s : ℝ} (h : ∀ x, g (-x) = s * g x) (x : ℝ) :
    deriv g (-x) = -s * deriv g x := by
  have he : (fun t => g (-t)) = (fun t => s * g t) := funext h
  have hh := congrFun (congrArg deriv he) x
  rw [deriv_comp_neg, deriv_const_mul_field] at hh
  linarith

lemma parityA (x : ℝ) : a (-x) = -1 * a x := by simp [a, b.neg]
lemma parityB (x : ℝ) : b (-x) = 1 * b x := by simp [b.neg]

noncomputable def P (g h : ℝ → ℝ) (z : ℝ × ℝ) := g z.1 * h z.2
noncomputable def S (n : ℝ) (g : ℝ → ℝ) (x : ℝ) := g (n*x)

lemma smoothP {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (P g h) := (hg.comp contDiff_fst).mul (hh.comp contDiff_snd)

lemma smoothS (n : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (S n g) := hg.comp (contDiff_const.mul contDiff_id)

lemma dxP (g h : ℝ → ℝ) : dx (P g h) = P (deriv g) h := by
  funext z
  change deriv (fun t : ℝ => g t * h z.2) z.1 = deriv g z.1 * h z.2
  exact deriv_mul_const_field _
lemma dyP (g h : ℝ → ℝ) : dy (P g h) = P g (deriv h) := by
  funext z
  change deriv (fun t : ℝ => g z.1 * h t) z.2 = g z.1 * deriv h z.2
  exact deriv_const_mul_field _

lemma derivS (n : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    deriv (S n g) = fun x => n * S n (deriv g) x := by
  funext x
  change deriv (fun t => g (n*t)) x = n * deriv g (n*x)
  have hh := ((hg.differentiable (by simp) (n*x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul n)).deriv
  simpa [Function.comp_def, mul_comm] using hh

lemma derivSS (n : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    deriv (deriv (S n g)) = fun x => n^2 * S n (deriv (deriv g)) x := by
  rw [derivS n hg]
  funext x
  rw [deriv_const_mul_field, derivS n (smoothD hg)]
  ring

noncomputable def U := P a b
noncomputable def F (z : ℝ × ℝ) : ℝ :=
  -(P (deriv (deriv a)) b z + P a (deriv (deriv (b : ℝ → ℝ))) z)

lemma oddInt (g : ℝ × ℝ → ℝ) (h : ∀ z, g (-z) = -g z) :
    ∫ z, g z ∂planar = 0 := by
  have he := Measure.integral_comp_smul planar g (-1)
  simp only [neg_one_smul, h, integral_neg, Module.finrank_prod, Module.finrank_self] at he
  norm_num at he
  linarith

lemma Uodd (z : ℝ × ℝ) : U (-z) = -U z := by
  simp [U, P, parityA, parityB]

lemma Fodd (z : ℝ × ℝ) : F (-z) = -F z := by
  have ha := parityD (parityD parityA) z.1
  have hb := parityD (parityD parityB) z.2
  simp [F, P, parityA, parityB, ha, hb]
  ring

lemma gradZero (n : ℝ) (hn : 2 ≤ n) (z : ℝ × ℝ) (hz : z ∉ disk) :
    1 < |n*z.1| ∨ 1 < |n*z.2| := by
  by_contra! h
  simp only [abs_mul, abs_of_nonneg (by linarith : 0 ≤ n)] at h
  have hx : |z.1| ≤ 1/2 := by nlinarith [mul_nonneg (show 0 ≤ n-2 by linarith) (abs_nonneg z.1)]
  have hy : |z.2| ≤ 1/2 := by nlinarith [mul_nonneg (show 0 ≤ n-2 by linarith) (abs_nonneg z.2)]
  apply hz
  change z.1^2 + z.2^2 < 1
  nlinarith [sq_abs z.1, sq_abs z.2, abs_nonneg z.1, abs_nonneg z.2]

lemma integralScale (n : ℝ) (hn : 0 < n) (g : ℝ × ℝ → ℝ) :
    (∫ z, g (n • z) ∂planar) = (n^2)⁻¹ * ∫ z, g z ∂planar := by
  rw [Measure.integral_comp_smul_of_nonneg planar g n (hR := hn.le)]
  norm_num [Module.finrank_prod, smul_eq_mul]

end OMA.P_mo_209380

open OMA.P_mo_209380

theorem OMA.solution : type_of% @OMA.S_mo_209380.main := by
  intro C hC
  let K := ∫ z, |F z| ∂planar
  have hK : 0 ≤ K := integral_nonneg fun _ => abs_nonneg _
  let n := C*K + 2
  have hn : 2 ≤ n := by dsimp [n]; nlinarith
  have hp : 0 < n := by linarith
  let u := P (S n a) (S n b)
  let f : ℝ × ℝ → ℝ := fun z => n^2 * F (n • z)
  have hf : ContDiff ℝ ∞ F := ( (smoothP (smoothD (smoothD smoothA)) smoothB).add
      (smoothP smoothA (smoothD (smoothD smoothB)))).neg
  have huout : ∀ z ∉ disk, u z = 0 := by
    intro z hz
    rcases gradZero n hn z hz with h|h
    · simp [u, P, S, zeroOut suppA h]
    · simp [u, P, S, zeroOut suppB h]
  have hfout : ∀ z ∉ disk, f z = 0 := by
    intro z hz
    rcases gradZero n hn z hz with h|h
    · simp [f, F, P, smul_eq_mul, zeroOut suppA h,
        zeroOut (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans suppA)) h]
    · simp [f, F, P, smul_eq_mul, zeroOut suppB h,
        zeroOut (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans suppB)) h]
  refine ⟨u, f, smoothP (smoothS n smoothA) (smoothS n smoothB),
    contDiff_const.mul (hf.comp (contDiff_id.const_smul n)), ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [u, f, laplacian, dxP, dyP, derivSS n smoothA, derivSS n smoothB, P, S, F,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro z hz
    simp only [u, dxP, dyP, derivS n smoothA, derivS n smoothB, P, S]
    rcases gradZero n hn z hz with h|h
    · simp [zeroOut suppA h, zeroOut (tsupport_deriv_subset.trans suppA) h]
    · simp [zeroOut suppB h, zeroOut (tsupport_deriv_subset.trans suppB) h]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero huout]
    change (∫ z, U (n • z) ∂planar) = 0
    rw [integralScale n hp U, oddInt U Uodd, mul_zero]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hfout]
    dsimp [f]
    rw [integral_const_mul, integralScale n hp F, oddInt F Fodd]
    ring
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hfout z hz, abs_zero])]
    have hB : b 0 = 1 := b.one_of_mem_closedBall (by norm_num [b])
    have hA : deriv a 0 = 1 := by
      change deriv (fun x : ℝ => id x * b x) 0 = 1
      rw [deriv_fun_mul differentiableAt_id (smoothB.differentiable (by simp) _)]
      simp [hB]
    simp only [f, abs_mul, abs_of_nonneg (sq_nonneg n), integral_const_mul,
      integralScale n hp (fun z => |F z|), u, dxP, derivS n smoothA, P, S, mul_zero, hA, hB,
      mul_one, abs_of_pos hp]
    change C * (n^2 * ((n^2)⁻¹ * K)) < n
    have hcanc : n^2 * ((n^2)⁻¹ * K) = K := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), one_mul]
    rw [hcanc]
    dsimp [n]
    linarith
