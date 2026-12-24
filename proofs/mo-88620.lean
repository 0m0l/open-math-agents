import OMAStatements.S_mo_88620
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
namespace OMA.S_mo_88620
open NormedSpace

noncomputable local instance pNR {n : ℕ} : NormedRing (Mat n) := matNormedRing
noncomputable local instance pNA {n : ℕ} : NormedAlgebra ℝ (Mat n) := matNormedAlgebra

theorem exp_unitary {n : ℕ} {X : Mat n} (hX : X.conjTranspose = -X) :
    exp X ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change exp X * (exp X).conjTranspose = 1
  rw [← Matrix.exp_conjTranspose, hX, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp X))

theorem det_exp_skew {n : ℕ} {X : Mat n} (hX : X.conjTranspose = -X) :
    (exp X).det = Complex.exp X.trace := by
  have hH : (Complex.I • X).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hX, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]
  set U : Mat n := (hH.eigenvectorUnitary : Mat n) with hUdef
  set d : Fin n → ℂ := fun j => -Complex.I * (hH.eigenvalues j : ℂ) with hd
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hU
  have uU : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse hU)
  have hsp := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  have hXeq : X = U * Matrix.diagonal d * U⁻¹ := by
    have : X = (-Complex.I) • (Complex.I • X) := by
      rw [smul_smul]; simp
    have hD : Matrix.diagonal d =
        (-Complex.I) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      rw [← Matrix.diagonal_smul]
      congr 1
    rw [this, hsp, hinv, hD, Matrix.mul_smul, Matrix.smul_mul]
  have htr : X.trace = ∑ j, d j := by
    rw [hXeq, Matrix.trace_mul_cycle, hinv, hU, one_mul, Matrix.trace_diagonal]
  rw [hXeq, Matrix.exp_conj _ _ uU, Matrix.det_conj uU, Matrix.exp_diagonal,
    Matrix.det_diagonal, ← hXeq, htr, Complex.exp_sum]
  congr 1
  funext j
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

theorem exp_SU {n : ℕ} {X : Mat n} (hX : X ∈ su n) : exp X ∈ SU n := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨exp_unitary hX.1, ?_⟩
  rw [det_exp_skew hX.1, hX.2, Complex.exp_zero]

theorem su_smul {n : ℕ} {X : Mat n} (hX : X ∈ su n) (r : ℝ) : r • X ∈ su n := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, hX.1, smul_neg]
    simp
  · rw [Matrix.trace_smul, hX.2, smul_zero]

section Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mvt {f f' : ℝ → E} {a b K : ℝ} (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hK : ∀ t ∈ Set.Icc a b, ‖f' t‖ ≤ K) {x y : ℝ} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) : ‖f y - f x‖ ≤ K * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt) hK (convex_Icc a b) hx hy
  rwa [Real.norm_eq_abs] at this

theorem bdd {g : ℝ → E} (hg : Continuous g) (a b : ℝ) :
    ∃ K, ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ K :=
  isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn

end Analysis

section Errors
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [ProperSpace 𝔸]

theorem exp_cont : Continuous (fun p : ℝ × 𝔸 => exp (p.1 • p.2)) :=
  continuous_iff_continuousAt.2 fun x =>
    (exp_analytic (𝕂 := ℝ) (x.1 • x.2)).continuousAt.comp (f := fun p : ℝ × 𝔸 => p.1 • p.2)
      (continuous_fst.smul continuous_snd).continuousAt

theorem exp_bound (R : ℝ) : ∃ cE, 0 ≤ cE ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ X : 𝔸, ‖X‖ ≤ R →
    ‖exp (s • X)‖ ≤ cE := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:𝔸) R)).exists_bound_of_continuousOn
    (exp_cont (𝔸 := 𝔸)).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s hs X hX => ?_⟩
  have := hK (s, X) ⟨hs, by simpa using hX⟩
  exact this.trans (le_max_left _ _)

/-- `u ↦ exp (u X) Y0` moves at most linearly. -/
theorem exp_move {R cE : ℝ} (hcE : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ X : 𝔸, ‖X‖ ≤ R → ‖exp (s • X)‖ ≤ cE)
    {X : 𝔸} (hX : ‖X‖ ≤ R) (Y0 : 𝔸) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖exp (s • X) * Y0 - Y0‖ ≤ R * cE * ‖Y0‖ * s := by
  have hd : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun u : ℝ => exp (u • X) * Y0)
      (X * exp (u • X) * Y0) u := fun u _ => (hasDerivAt_exp_smul_const' X u).mul_const Y0
  have hb : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖X * exp (u • X) * Y0‖ ≤ R * cE * ‖Y0‖ := by
    intro u hu
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul hX (hcE u hu X hX) (norm_nonneg _) ((norm_nonneg _).trans hX)
  have := mvt hd hb ⟨le_rfl, zero_le_one⟩ hs
  simpa [abs_of_nonneg hs.1] using this

set_option maxHeartbeats 1600000 in
theorem errors (A : ℝ → 𝔸 → 𝔸) (Y : ℝ → 𝔸) (t0 : ℝ)
    (hA : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2))
    (hY : ∀ t, HasDerivAt Y (A t (Y t) * Y t) t) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h, 0 ≤ h → h ≤ δ →
      ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ ≤ C * h ^ 2 ∧
      ‖Y (t0 + h) - exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0‖
        ≤ C * h ^ 3 := by
  -- regularity of the solution and of the coefficient along it
  set B : ℝ → 𝔸 := fun t => A t (Y t) with hBdef
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => (hY t).continuousAt
  have hYdiff : Differentiable ℝ Y := fun t => (hY t).differentiableAt
  have hdY : deriv Y = fun t => B t * Y t := funext fun t => (hY t).deriv
  have hBc : Continuous B := hA.continuous.comp (continuous_id.prodMk hYc)
  have Y1 : ContDiff ℝ 1 Y := contDiff_one_iff_deriv.2 ⟨hYdiff, by rw [hdY]; exact hBc.mul hYc⟩
  have B1 : ContDiff ℝ 1 B := (hA.of_le (by norm_num)).comp (contDiff_id.prodMk Y1)
  have Y2 : ContDiff ℝ 2 Y := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hYdiff, by simp, by rw [hdY]; exact B1.mul Y1⟩
  have B2 : ContDiff ℝ 2 B := hA.comp (contDiff_id.prodMk Y2)
  obtain ⟨hBdiff, -, hB'1⟩ :=
    contDiff_succ_iff_deriv.1
      (show ContDiff ℝ (1 + 1) B by rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]; exact B2)
  set B' := deriv B with hB'def
  have hB : ∀ t, HasDerivAt B (B' t) t := fun t => (hBdiff t).hasDerivAt
  have hB'diff : Differentiable ℝ B' := hB'1.differentiable (by norm_num)
  have hB'' : ∀ t, HasDerivAt B' (deriv B' t) t := fun t => (hB'diff t).hasDerivAt
  have hB''c : Continuous (deriv B') := hB'1.continuous_deriv le_rfl
  have hBY : ∀ t, HasDerivAt (fun t => B t * Y t) (B' t * Y t + B t * (B t * Y t)) t :=
    fun t => (hB t).mul (hY t)
  -- bounds on [t0, t0 + 1]
  have t0I : t0 ∈ Set.Icc t0 (t0 + 1) := ⟨le_rfl, by linarith⟩
  obtain ⟨cY, hcY⟩ := bdd hYc t0 (t0 + 1)
  obtain ⟨cV, hcV⟩ := bdd (hBc.mul hYc) t0 (t0 + 1)
  obtain ⟨cD, hcD⟩ := bdd ((hB'diff.continuous.mul hYc).add (hBc.mul (hBc.mul hYc))) t0 (t0 + 1)
  obtain ⟨Λ, hΛ⟩ := bdd hB''c t0 (t0 + 1)
  have cY0 : 0 ≤ cY := (norm_nonneg _).trans (hcY t0 t0I)
  have cV0 : 0 ≤ cV := (norm_nonneg _).trans (hcV t0 t0I)
  have cD0 : 0 ≤ cD := (norm_nonneg _).trans (hcD t0 t0I)
  have Λ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ t0 t0I)
  have Ymove : ∀ t ∈ Set.Icc t0 (t0 + 1), ‖Y t - Y t0‖ ≤ cV * (t - t0) := by
    intro t ht
    have := mvt (f := Y) (fun t _ => hY t) hcV t0I ht
    rwa [abs_of_nonneg (by linarith [ht.1])] at this
  have BYmove : ∀ t ∈ Set.Icc t0 (t0 + 1), ‖B t * Y t - B t0 * Y t0‖ ≤ cD * (t - t0) := by
    intro t ht
    have := mvt (fun t _ => hBY t) hcD t0I ht
    rwa [abs_of_nonneg (by linarith [ht.1])] at this
  -- Lipschitz bound for A near (t0, Y t0)
  set F : ℝ × 𝔸 → 𝔸 := fun p => A p.1 p.2 with hFdef
  have hFd : Differentiable ℝ F := hA.differentiable (by norm_num)
  have hFc : Continuous (fun p => fderiv ℝ F p) := hA.continuous_fderiv (by norm_num)
  obtain ⟨L0, hL0⟩ := IsCompact.exists_bound_of_continuousOn (f := fun p => fderiv ℝ F p)
    (isCompact_closedBall ((t0, Y t0) : ℝ × 𝔸) 1) hFc.continuousOn
  set L := max L0 0 with hLdef
  have L0' : 0 ≤ L := le_max_right _ _
  have hLip : ∀ p ∈ Metric.closedBall ((t0, Y t0) : ℝ × 𝔸) 1,
      ∀ q ∈ Metric.closedBall ((t0, Y t0) : ℝ × 𝔸) 1, ‖F q - F p‖ ≤ L * ‖q - p‖ :=
    fun p hp q hq => Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hFd x)
      (fun x hx => (hL0 x hx).trans (le_max_left _ _)) (convex_closedBall _ _) hp hq
  -- exponential bounds
  set k1 := A t0 (Y t0) with hk1
  set R := ‖k1‖ + L with hR
  have hk1R : ‖k1‖ ≤ R := by linarith
  obtain ⟨cE, cE0, hcE⟩ := exp_bound (𝔸 := 𝔸) R
  have R0 : 0 ≤ R := by positivity
  set P := R * cE * ‖Y t0‖ with hP
  have P0 : 0 ≤ P := by positivity
  set δ := 1 / (1 + P + cV) with hδ
  have δ0 : 0 < δ := by positivity
  have hsmall : ∀ h, 0 ≤ h → h ≤ δ → h ≤ 1 ∧ P * h ≤ 1 ∧ cV * h ≤ 1 := by
    intro h h0 hh
    have : h * (1 + P + cV) ≤ 1 := by
      rw [hδ, le_div_iff₀ (by positivity)] at hh; linarith
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg P0 h0, mul_nonneg cV0 h0]
  -- Lie-Euler local error
  set cEu := cD + ‖k1‖ * P with hcEu
  have cEu0 : 0 ≤ cEu := by positivity
  have euler : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Y (t0 + s) - exp (s • k1) * Y t0‖ ≤ cEu * s ^ 2 := by
    intro s hs
    have hd : ∀ u ∈ Set.Icc (0:ℝ) s, HasDerivAt (fun u => Y (t0 + u) - exp (u • k1) * Y t0)
        (B (t0 + u) * Y (t0 + u) - k1 * exp (u • k1) * Y t0) u := fun u _ =>
      ((hY (t0 + u)).comp_const_add t0 u).sub ((hasDerivAt_exp_smul_const' k1 u).mul_const (Y t0))
    have hb : ∀ u ∈ Set.Icc (0:ℝ) s,
        ‖B (t0 + u) * Y (t0 + u) - k1 * exp (u • k1) * Y t0‖ ≤ cEu * s := by
      intro u hu
      have hu1 : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans hs.2⟩
      have e1 := BYmove (t0 + u) ⟨by linarith [hu.1], by linarith [hu1.2]⟩
      have e2 := exp_move hcE hk1R (Y t0) hu1
      have eq : B (t0 + u) * Y (t0 + u) - k1 * exp (u • k1) * Y t0 =
          (B (t0 + u) * Y (t0 + u) - B t0 * Y t0) - k1 * (exp (u • k1) * Y t0 - Y t0) := by
        rw [mul_sub, ← mul_assoc]; simp only [hk1, hBdef]; abel
      rw [eq]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add e1 ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left e2
        (norm_nonneg _)))).trans ?_
      simp only [add_sub_cancel_left] at *
      nlinarith [mul_le_mul_of_nonneg_left hu.2 cD0,
        mul_le_mul_of_nonneg_left hu.2 (mul_nonneg (norm_nonneg k1) P0)]
    have := mvt hd hb ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    simp only [add_zero, zero_smul, exp_zero, one_mul, sub_self, sub_zero,
      abs_of_nonneg hs.1] at this
    nlinarith [this]
  -- exponential midpoint local error
  have hLipA : ∀ a b : ℝ, ∀ X Z : 𝔸,
      ((a, X) : ℝ × 𝔸) ∈ Metric.closedBall ((t0, Y t0) : ℝ × 𝔸) 1 →
      ((b, Z) : ℝ × 𝔸) ∈ Metric.closedBall ((t0, Y t0) : ℝ × 𝔸) 1 →
      ‖A b Z - A a X‖ ≤ L * ‖((b, Z) : ℝ × 𝔸) - (a, X)‖ :=
    fun a b X Z hp hq => hLip _ hp _ hq
  set c2 := cD + L * (1 + P) * ‖Y t0‖ + R * P with hc2
  have c20 : 0 ≤ c2 := by positivity
  set c3 := R * c2 + Λ * cY + L * cEu * cY + ‖B' t0‖ * cV with hc3
  have c30 : 0 ≤ c3 := by positivity
  refine ⟨cEu + c3, δ, δ0, fun h h0 hh => ?_⟩
  obtain ⟨h1, hPh, hVh⟩ := hsmall h h0 hh
  have hh2 : h / 2 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhI : h ∈ Set.Icc (0:ℝ) 1 := ⟨h0, h1⟩
  have c30h : 0 ≤ c3 * h ^ 2 := by positivity
  refine ⟨(euler h hhI).trans (by nlinarith only [c30h]), ?_⟩
  have hYh0 : ‖exp ((h / 2) • k1) * Y t0 - Y t0‖ ≤ R * cE * ‖Y t0‖ * (h / 2) :=
    exp_move hcE hk1R (Y t0) hh2
  rw [← hP] at hYh0
  have eu2 := euler (h / 2) hh2
  generalize hYhdef : exp ((h / 2) • k1) * Y t0 = Yh at hYh0 eu2 ⊢
  have p0 : ((t0, Y t0) : ℝ × 𝔸) ∈ Metric.closedBall ((t0, Y t0) : ℝ × 𝔸) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have Ph2 : P * (h / 2) = P * h / 2 := by ring
  have Vh2 : cV * (h / 2) = cV * h / 2 := by ring
  have PhN : 0 ≤ P * h := mul_nonneg P0 h0
  have hd1 : ‖(t0 + h / 2) - t0‖ = h / 2 := by
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh2.1]
  have p1 : ((t0 + h / 2, Yh) : ℝ × 𝔸) ∈ Metric.closedBall ((t0, Y t0) : ℝ × 𝔸) 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, norm_prod_le_iff]
    exact ⟨by rw [hd1]; linarith, by linarith only [hYh0, Ph2, hPh]⟩
  have Yhalf := Ymove (t0 + h / 2) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel_left] at Yhalf
  have p2 : ((t0 + h / 2, Y (t0 + h / 2)) : ℝ × 𝔸) ∈
      Metric.closedBall ((t0, Y t0) : ℝ × 𝔸) 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, norm_prod_le_iff]
    exact ⟨by rw [hd1]; linarith, by linarith only [Yhalf, Vh2, hVh]⟩
  generalize hMdef : A (t0 + h / 2) Yh = M
  have hMk : ‖M - k1‖ ≤ L * ((1 + P) * h) := by
    rw [← hMdef]
    refine (hLipA _ _ _ _ p0 p1).trans (mul_le_mul_of_nonneg_left ?_ L0')
    rw [Prod.mk_sub_mk, norm_prod_le_iff]
    have e : (1 + P) * h = h + P * h := by ring
    exact ⟨by rw [hd1]; linarith, by linarith only [hYh0, Ph2, PhN, e, h0]⟩
  have hMR : ‖M‖ ≤ R := by
    have hd : ‖((t0 + h / 2, Yh) : ℝ × 𝔸) - (t0, Y t0)‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact p1
    have : ‖M - k1‖ ≤ L := by
      rw [← hMdef]
      exact (hLipA _ _ _ _ p0 p1).trans (by nlinarith only [hd, L0'])
    calc ‖M‖ = ‖k1 + (M - k1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖k1‖ + ‖M - k1‖ := norm_add_le _ _
      _ ≤ R := by rw [hR]; linarith only [this]
  have hBM : ‖A (t0 + h / 2) (Y (t0 + h / 2)) - M‖ ≤ L * (cEu * (h / 2) ^ 2) := by
    rw [← hMdef]
    refine (hLipA _ _ _ _ p1 p2).trans (mul_le_mul_of_nonneg_left ?_ L0')
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]
    exact max_le (by positivity) eu2
  -- the error e and its derivative
  have hde : ∀ u ∈ Set.Icc (0:ℝ) h, HasDerivAt (fun u => Y (t0 + u) - exp (u • M) * Y t0)
      (B (t0 + u) * Y (t0 + u) - M * exp (u • M) * Y t0) u := fun u _ =>
    ((hY (t0 + u)).comp_const_add t0 u).sub ((hasDerivAt_exp_smul_const' M u).mul_const (Y t0))
  have he' : ∀ u ∈ Set.Icc (0:ℝ) h,
      ‖B (t0 + u) * Y (t0 + u) - M * exp (u • M) * Y t0‖ ≤ c2 * h := by
    intro u hu
    have hu1 : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans h1⟩
    have e1 := BYmove (t0 + u) ⟨by linarith [hu.1], by linarith [hu1.2]⟩
    rw [add_sub_cancel_left] at e1
    have e3 := exp_move hcE hMR (Y t0) hu1
    have eq : B (t0 + u) * Y (t0 + u) - M * exp (u • M) * Y t0 =
        (B (t0 + u) * Y (t0 + u) - B t0 * Y t0) + (k1 - M) * Y t0
          - M * (exp (u • M) * Y t0 - Y t0) := by
      rw [mul_sub, ← mul_assoc, sub_mul]; simp only [hk1, hBdef]; abel
    rw [eq]
    have e2 : ‖(k1 - M) * Y t0‖ ≤ L * ((1 + P) * h) * ‖Y t0‖ := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_sub_rev]; exact hMk
    have e4 : ‖M * (exp (u • M) * Y t0 - Y t0)‖ ≤ R * P * h := by
      refine (norm_mul_le _ _).trans ((mul_le_mul hMR e3 (norm_nonneg _) R0).trans ?_)
      rw [hP]
      have hRP : 0 ≤ R * (R * cE * ‖Y t0‖) := by positivity
      calc R * (R * cE * ‖Y t0‖ * u) = (R * (R * cE * ‖Y t0‖)) * u := by ring
        _ ≤ (R * (R * cE * ‖Y t0‖)) * h := mul_le_mul_of_nonneg_left hu.2 hRP
    have f1 : cD * u ≤ cD * h := mul_le_mul_of_nonneg_left hu.2 cD0
    have f2 : L * ((1 + P) * h) * ‖Y t0‖ = L * (1 + P) * ‖Y t0‖ * h := by ring
    have f3 : c2 * h = cD * h + L * (1 + P) * ‖Y t0‖ * h + R * P * h := by rw [hc2]; ring
    calc _ ≤ ‖B (t0 + u) * Y (t0 + u) - B t0 * Y t0 + (k1 - M) * Y t0‖
          + ‖M * (exp (u • M) * Y t0 - Y t0)‖ := norm_sub_le _ _
      _ ≤ ‖B (t0 + u) * Y (t0 + u) - B t0 * Y t0‖ + ‖(k1 - M) * Y t0‖
          + ‖M * (exp (u • M) * Y t0 - Y t0)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ c2 * h := by linarith only [e1, e2, e4, f1, f2, f3]
  have he : ∀ u ∈ Set.Icc (0:ℝ) h, ‖Y (t0 + u) - exp (u • M) * Y t0‖ ≤ c2 * h * h := by
    intro u hu
    have := mvt hde he' ⟨le_rfl, h0⟩ hu
    simp only [add_zero, zero_smul, exp_zero, one_mul, sub_self, sub_zero,
      abs_of_nonneg hu.1] at this
    exact this.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  -- the corrected error q
  set W := B' t0 * Y t0 with hW
  have hdq : ∀ u ∈ Set.Icc (0:ℝ) h,
      HasDerivAt (fun u => (Y (t0 + u) - exp (u • M) * Y t0) - (u ^ 2 / 2 - u * (h / 2)) • W)
        ((B (t0 + u) * Y (t0 + u) - M * exp (u • M) * Y t0) - (u - h / 2) • W) u := by
    intro u hu
    have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u * (h / 2)) (u - h / 2) u := by
      have := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_id u).mul_const (h / 2))
      refine this.congr_deriv ?_
      simp
    exact (hde u hu).sub (hp.smul_const W)
  have hG : ∀ u ∈ Set.Icc (0:ℝ) h,
      ‖B (t0 + u) - B (t0 + h / 2) - (u - h / 2) • B' t0‖ ≤ Λ * h * h := by
    intro u hu
    have hd : ∀ t ∈ Set.Icc t0 (t0 + h), HasDerivAt (fun t => B t - (t - t0) • B' t0)
        (B' t - B' t0) t := by
      intro t _
      have := (hB t).sub (((hasDerivAt_id t).sub_const t0).smul_const (B' t0))
      exact this.congr_deriv (by simp)
    have hb : ∀ t ∈ Set.Icc t0 (t0 + h), ‖B' t - B' t0‖ ≤ Λ * h := by
      intro t ht
      have htI : t ∈ Set.Icc t0 (t0 + 1) := ⟨ht.1, by linarith [ht.2]⟩
      have := mvt (fun t _ => hB'' t) hΛ t0I htI
      rw [abs_of_nonneg (by linarith [ht.1])] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) Λ0)
    have m1 : t0 + h / 2 ∈ Set.Icc t0 (t0 + h) :=
      ⟨by linarith only [h0], by linarith only [h0]⟩
    have m2 : t0 + u ∈ Set.Icc t0 (t0 + h) :=
      ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
    have := mvt hd hb m1 m2
    have eq : B (t0 + u) - (t0 + u - t0) • B' t0 - (B (t0 + h / 2) - (t0 + h / 2 - t0) • B' t0)
        = B (t0 + u) - B (t0 + h / 2) - (u - h / 2) • B' t0 := by
      simp only [add_sub_cancel_left, sub_smul]; abel
    rw [eq] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hq' : ∀ u ∈ Set.Icc (0:ℝ) h,
      ‖(B (t0 + u) * Y (t0 + u) - M * exp (u • M) * Y t0) - (u - h / 2) • W‖ ≤ c3 * h ^ 2 := by
    intro u hu
    have hu1 : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans h1⟩
    have huI : t0 + u ∈ Set.Icc t0 (t0 + 1) := ⟨by linarith [hu.1], by linarith [hu1.2]⟩
    have eq : (B (t0 + u) * Y (t0 + u) - M * exp (u • M) * Y t0) - (u - h / 2) • W =
        M * (Y (t0 + u) - exp (u • M) * Y t0)
          + (B (t0 + u) - B (t0 + h / 2) - (u - h / 2) • B' t0) * Y (t0 + u)
          + (B (t0 + h / 2) - M) * Y (t0 + u)
          + (u - h / 2) • (B' t0 * (Y (t0 + u) - Y t0)) := by
      simp only [hW, mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_assoc]; abel
    rw [eq]
    have b1 : ‖M * (Y (t0 + u) - exp (u • M) * Y t0)‖ ≤ R * (c2 * h * h) :=
      (norm_mul_le _ _).trans (mul_le_mul hMR (he u hu) (norm_nonneg _) R0)
    have b2 : ‖(B (t0 + u) - B (t0 + h / 2) - (u - h / 2) • B' t0) * Y (t0 + u)‖
        ≤ Λ * h * h * cY :=
      (norm_mul_le _ _).trans (mul_le_mul (hG u hu) (hcY _ huI) (norm_nonneg _) (by positivity))
    have b3 : ‖(B (t0 + h / 2) - M) * Y (t0 + u)‖ ≤ L * (cEu * (h / 2) ^ 2) * cY :=
      (norm_mul_le _ _).trans (mul_le_mul hBM (hcY _ huI) (norm_nonneg _) (by positivity))
    have b4 : ‖(u - h / 2) • (B' t0 * (Y (t0 + u) - Y t0))‖ ≤ h * (‖B' t0‖ * (cV * h)) := by
      rw [norm_smul]
      refine mul_le_mul ?_ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
        (norm_nonneg _) h0
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2]
      · have := Ymove (t0 + u) huI
        rw [add_sub_cancel_left] at this
        exact this.trans (mul_le_mul_of_nonneg_left hu.2 cV0)
    have g1 : R * (c2 * h * h) = R * c2 * h ^ 2 := by ring
    have g2 : Λ * h * h * cY = Λ * cY * h ^ 2 := by ring
    have g3 : L * (cEu * (h / 2) ^ 2) * cY ≤ L * cEu * cY * h ^ 2 := by
      have : (h / 2) ^ 2 ≤ h ^ 2 := by nlinarith only [h0]
      calc L * (cEu * (h / 2) ^ 2) * cY = L * cEu * cY * (h / 2) ^ 2 := by ring
        _ ≤ L * cEu * cY * h ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    have g4 : h * (‖B' t0‖ * (cV * h)) = ‖B' t0‖ * cV * h ^ 2 := by ring
    have g5 : c3 * h ^ 2 = R * c2 * h ^ 2 + Λ * cY * h ^ 2 + L * cEu * cY * h ^ 2
        + ‖B' t0‖ * cV * h ^ 2 := by rw [hc3]; ring
    have n1 := norm_add_le (M * (Y (t0 + u) - exp (u • M) * Y t0))
      ((B (t0 + u) - B (t0 + h / 2) - (u - h / 2) • B' t0) * Y (t0 + u))
    have n2 := norm_add_le (M * (Y (t0 + u) - exp (u • M) * Y t0)
      + (B (t0 + u) - B (t0 + h / 2) - (u - h / 2) • B' t0) * Y (t0 + u))
      ((B (t0 + h / 2) - M) * Y (t0 + u))
    have n3 := norm_add_le (M * (Y (t0 + u) - exp (u • M) * Y t0)
      + (B (t0 + u) - B (t0 + h / 2) - (u - h / 2) • B' t0) * Y (t0 + u)
      + (B (t0 + h / 2) - M) * Y (t0 + u)) ((u - h / 2) • (B' t0 * (Y (t0 + u) - Y t0)))
    linarith only [n1, n2, n3, b1, b2, b3, b4, g1, g2, g3, g4, g5]
  have := mvt hdq hq' ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩
  have e0 : (h ^ 2 / 2 - h * (h / 2)) = 0 := by ring
  simp only [add_zero, zero_smul, exp_zero, one_mul, sub_self, sub_zero, abs_of_nonneg h0,
    e0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at this
  have fin : c3 * h ^ 2 * h = c3 * h ^ 3 := by ring
  have h3 : 0 ≤ cEu * h ^ 3 := by positivity
  have fin2 : (cEu + c3) * h ^ 3 = cEu * h ^ 3 + c3 * h ^ 3 := by ring
  linarith only [this, fin, fin2, h3]

end Errors

end OMA.S_mo_88620

open OMA.S_mo_88620 NormedSpace

noncomputable local instance sNR {n : ℕ} : NormedRing (Mat n) := matNormedRing
noncomputable local instance sNA {n : ℕ} : NormedAlgebra ℝ (Mat n) := matNormedAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_88620.main := by
  intro n A Y t0 hA hsu hY hY0
  have : ProperSpace (Mat n) := FiniteDimensional.proper ℝ (Mat n)
  have hk : A t0 (Y t0) ∈ su n := hsu t0 (Y t0) hY0
  have hY0' : Y t0 ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := hY0
  have mulSU : ∀ X, X ∈ su n → exp X * Y t0 ∈ SU n := fun X hX =>
    Submonoid.mul_mem _ (exp_SU hX) hY0'
  have hhalf : ∀ h : ℝ, half A t0 (Y t0) h ∈ SU n := fun h => mulSU _ (su_smul hk (h / 2))
  refine ⟨fun h => ⟨mulSU _ (su_smul hk h), hhalf h,
    mulSU _ (su_smul (hsu _ _ (hhalf h)) h)⟩, ?_⟩
  obtain ⟨C, δ, δ0, hb⟩ := errors A Y t0 hA hY
  have est : ∀ h, 0 ≤ h → h ≤ δ →
      |‖high A t0 (Y t0) h - low A t0 (Y t0) h‖ - ‖Y (t0 + h) - low A t0 (Y t0) h‖| ≤ C * h ^ 3 := by
    intro h h0 hh
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
    exact (hb h h0 hh).2
  refine ⟨C, δ, δ0, fun h h0 hh => ⟨(hb h h0 hh).1, (hb h h0 hh).2, est h h0 hh⟩, ?_⟩
  intro tol H htol hH
  set ε := min δ (min 1 (tol / (2 * (|C| + 1)))) with hε
  have ε0 : 0 < ε := lt_min δ0 (lt_min one_pos (by positivity))
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos ε0 hH) (by norm_num : (1/2:ℝ) < 1)
  refine ⟨j, ?_⟩
  set h := H / 2 ^ j with hhdef
  have hform : h = H * (1/2) ^ j := by rw [hhdef, one_div, inv_pow, div_eq_mul_inv]
  have h0 : 0 ≤ h := by positivity
  have hlt : h < ε := by
    rw [hform]
    have := (lt_div_iff₀ hH).mp hj
    linarith
  have hδ : h ≤ δ := hlt.le.trans (min_le_left _ _)
  have h1 : h ≤ 1 := hlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htol' : h ≤ tol / (2 * (|C| + 1)) :=
    hlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC : 2 * (|C| + 1) * h ≤ tol := by
    rw [le_div_iff₀ (by positivity)] at htol'; linarith
  have b2 : C * h ^ 2 ≤ |C| * h := by
    have : h ^ 2 ≤ h := by nlinarith
    calc C * h ^ 2 ≤ |C| * h ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * h := mul_le_mul_of_nonneg_left this (abs_nonneg C)
  have b3 : C * h ^ 3 ≤ |C| * h := by
    have : h ^ 3 ≤ h := by nlinarith [pow_le_one₀ h0 h1 (n := 2)]
    calc C * h ^ 3 ≤ |C| * h ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * h := mul_le_mul_of_nonneg_left this (abs_nonneg C)
  obtain ⟨e1, e2⟩ := hb h h0 hδ
  have e1' : ‖Y (t0 + h) - low A t0 (Y t0) h‖ ≤ C * h ^ 2 := e1
  have e2' : ‖Y (t0 + h) - high A t0 (Y t0) h‖ ≤ C * h ^ 3 := e2
  have tri := norm_sub_le (Y (t0 + h) - low A t0 (Y t0) h) (Y (t0 + h) - high A t0 (Y t0) h)
  have eqn : (Y (t0 + h) - low A t0 (Y t0) h) - (Y (t0 + h) - high A t0 (Y t0) h) =
      high A t0 (Y t0) h - low A t0 (Y t0) h := by abel
  rw [eqn] at tri
  have hCh : 0 ≤ |C| * h := by positivity
  have hC' : 2 * (|C| + 1) * h = 2 * (|C| * h) + 2 * h := by ring
  constructor
  · linarith only [tri, e1', e2', b2, b3, hC, hC', h0]
  · linarith only [e1', b2, hC, hC', h0, hCh]
