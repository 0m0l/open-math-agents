import OMAStatements.S_mo_429261
-- Upstream: lefttosolve statements/mo-429261.lean (declaration OMA.S_mo_429261.main)
-- Credit: @TataSatyaPratheek

noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
open scoped NNReal BoundedContinuousFunction

namespace OMA.D429261

/-- Integrals of a function dominated by a multiple of `cosh (L t)`. -/
lemma abs_integral_le_cosh {g : ℝ → ℝ} (hg : Continuous g) {c L : ℝ} (hL : 0 < L)
    (hb : ∀ t, |g t| ≤ c * Real.cosh (L * t)) (s : ℝ) :
    |∫ t in (0:ℝ)..s, g t| ≤ c * Real.cosh (L * s) / L := by
  have hc : 0 ≤ c := by
    have h := (abs_nonneg _).trans (hb 0)
    simpa using h
  have hprim : ∀ x, HasDerivAt (fun t => c * Real.sinh (L * t) / L) (c * Real.cosh (L * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => L * t) L x := by
      simpa using (hasDerivAt_id x).const_mul L
    have h2 := (Real.hasDerivAt_sinh (L * x)).comp x h1
    have h3 := (h2.const_mul c).div_const L
    have e : c * (Real.cosh (L * x) * L) / L = c * Real.cosh (L * x) := by
      field_simp
    rw [e] at h3
    exact h3
  have hint : ∫ t in (0:ℝ)..s, c * Real.cosh (L * t) = c * Real.sinh (L * s) / L := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hprim x)]
    · simp
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hsinh : |c * Real.sinh (L * s) / L| ≤ c * Real.cosh (L * s) / L := by
    rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hL]
    gcongr
    rw [Real.abs_sinh, ← Real.cosh_abs (L * s)]
    exact (Real.sinh_lt_cosh _).le
  have hgi : IntervalIntegrable (fun t => c * Real.cosh (L * t)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rcases le_total 0 s with hs | hs
  · have h := intervalIntegral.norm_integral_le_of_norm_le hs
      (f := g) (Eventually.of_forall (fun t _ => by rw [Real.norm_eq_abs]; exact hb t)) hgi
    rw [Real.norm_eq_abs] at h
    exact h.trans (by rw [hint]; exact (le_abs_self _).trans hsinh)
  · have hgi' : IntervalIntegrable (fun t => c * Real.cosh (L * t)) volume s 0 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h := intervalIntegral.norm_integral_le_of_norm_le hs
      (f := g) (Eventually.of_forall (fun t _ => by rw [Real.norm_eq_abs]; exact hb t)) hgi'
    rw [Real.norm_eq_abs] at h
    rw [intervalIntegral.integral_symm, abs_neg]
    refine h.trans ?_
    rw [intervalIntegral.integral_symm, hint]
    exact (neg_le_abs _).trans hsinh

variable (d : ℕ) (G : ℝ → ℝ)

/-- The averaged right-hand side `t ↦ ½ ∫₀¹ σ^(d-1) G(V(tσ²)) dσ`. -/
def Fop (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ σ in (0:ℝ)..1, σ ^ (d - 1) * G (V (t * σ ^ 2))

variable {d G}

lemma Fop_continuous {V : ℝ → ℝ} (hG : Continuous G) (hV : Continuous V) :
    Continuous (Fop d G V) := by
  unfold Fop
  refine continuous_const.mul ?_
  have h : Continuous (fun p : ℝ × ℝ => p.2 ^ (d - 1) * G (V (p.1 * p.2 ^ 2))) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t σ => σ ^ (d - 1) * G (V (t * σ ^ 2))) h 0 1

lemma Fop_abs_le {V : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |G x| ≤ M) (t : ℝ) :
    |Fop d G V t| ≤ M / 2 := by
  unfold Fop
  have h : ‖∫ σ in (0:ℝ)..1, σ ^ (d - 1) * G (V (t * σ ^ 2))‖ ≤ M * |1 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    rw [Set.uIoc_of_le zero_le_one] at hσ
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hσ.1]
    calc σ ^ (d - 1) * |G (V (t * σ ^ 2))| ≤ 1 * M :=
          mul_le_mul (pow_le_one₀ hσ.1.le hσ.2) (hM _) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  rw [Real.norm_eq_abs] at h
  norm_num at h
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith

lemma Fop_sub_le {V₁ V₂ : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) (hV1 : Continuous V₁)
    (hV2 : Continuous V₂) {t B : ℝ} (hB : ∀ τ, |τ| ≤ |t| → |V₁ τ - V₂ τ| ≤ B) :
    |Fop d G V₁ t - Fop d G V₂ t| ≤ K * B / 2 := by
  have hGc := hG.continuous
  unfold Fop
  rw [← mul_sub, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h : ‖∫ σ in (0:ℝ)..1, (σ ^ (d - 1) * G (V₁ (t * σ ^ 2)) -
      σ ^ (d - 1) * G (V₂ (t * σ ^ 2)))‖ ≤ (K * B) * |1 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    rw [Set.uIoc_of_le zero_le_one] at hσ
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hσ.1]
    have h1 : |G (V₁ (t * σ ^ 2)) - G (V₂ (t * σ ^ 2))| ≤
        K * |V₁ (t * σ ^ 2) - V₂ (t * σ ^ 2)| := by
      have := hG.dist_le_mul (V₁ (t * σ ^ 2)) (V₂ (t * σ ^ 2))
      simpa [Real.dist_eq] using this
    have h2 : |t * σ ^ 2| ≤ |t| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      have : σ ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
      nlinarith [abs_nonneg t]
    have h3 := hB _ h2
    calc σ ^ (d - 1) * |G (V₁ (t * σ ^ 2)) - G (V₂ (t * σ ^ 2))| ≤ 1 * (K * B) :=
          mul_le_mul (pow_le_one₀ hσ.1.le hσ.2)
            (h1.trans (mul_le_mul_of_nonneg_left h3 K.2)) (abs_nonneg _) zero_le_one
      _ = K * B := one_mul _
  rw [Real.norm_eq_abs] at h
  norm_num at h
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith

/-- Weighted function attached to a bounded continuous function. -/
def Vof (L : ℝ) (W : ℝ →ᵇ ℝ) : ℝ → ℝ := fun s => Real.cosh (L * s) * W s

lemma Vof_continuous (L : ℝ) (W : ℝ →ᵇ ℝ) : Continuous (Vof L W) := by
  unfold Vof; fun_prop

variable (d G) in
/-- The fixed-point map, before packaging. -/
def PhiFun (a L : ℝ) (W : ℝ →ᵇ ℝ) : ℝ → ℝ :=
  fun s => (a + ∫ t in (0:ℝ)..s, Fop d G (Vof L W) t) / Real.cosh (L * s)

lemma PhiFun_continuous (hG : Continuous G) (a L : ℝ) (W : ℝ →ᵇ ℝ) :
    Continuous (PhiFun d G a L W) := by
  unfold PhiFun
  have hF := Fop_continuous (d := d) hG (Vof_continuous L W)
  have hP : Continuous fun s => ∫ t in (0:ℝ)..s, Fop d G (Vof L W) t :=
    intervalIntegral.continuous_primitive (fun _ _ => hF.intervalIntegrable _ _) 0
  exact (continuous_const.add hP).div (by fun_prop) (fun s => (Real.cosh_pos _).ne')

lemma PhiFun_bound {M : ℝ} (hM : ∀ x, |G x| ≤ M) (hG : Continuous G) (a : ℝ) {L : ℝ}
    (hL : 0 < L) (W : ℝ →ᵇ ℝ) (s : ℝ) :
    ‖PhiFun d G a L W s‖ ≤ |a| + M / 2 / L := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hF := Fop_continuous (d := d) hG (Vof_continuous L W)
  have hI := abs_integral_le_cosh hF (c := M / 2) hL (fun t => by
    have h1 := Fop_abs_le (d := d) (V := Vof L W) hM t
    have h2 := Real.one_le_cosh (L * t)
    nlinarith) s
  have hc := Real.one_le_cosh (L * s)
  unfold PhiFun
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos _), div_le_iff₀ (Real.cosh_pos _)]
  have h3 : |a + ∫ t in (0:ℝ)..s, Fop d G (Vof L W) t| ≤
      |a| + M / 2 * Real.cosh (L * s) / L := (abs_add_le _ _).trans (by linarith)
  have h4 : |a| ≤ |a| * Real.cosh (L * s) := by nlinarith [abs_nonneg a]
  have h5 : M / 2 * Real.cosh (L * s) / L = M / 2 / L * Real.cosh (L * s) := by ring
  nlinarith

variable (d G) in
/-- The fixed-point map on bounded continuous functions. -/
def Phi {M : ℝ} (hM : ∀ x, |G x| ≤ M) (hG : Continuous G) (a : ℝ) {L : ℝ} (hL : 0 < L)
    (W : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (PhiFun d G a L W)
    (PhiFun_continuous hG a L W) _ (PhiFun_bound hM hG a hL W)

lemma Phi_contracting {M : ℝ} (hM : ∀ x, |G x| ≤ M) {K : ℝ≥0} (hK : LipschitzWith K G)
    (a : ℝ) :
    ContractingWith (2⁻¹) (Phi d G hM hK.continuous a (L := K + 1) (by positivity)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun W₁ W₂ => ?_⟩
  set L : ℝ := K + 1 with hLdef
  have hL : 0 < L := by positivity
  have hGc := hK.continuous
  set D := dist W₁ W₂
  have hD : 0 ≤ D := dist_nonneg
  rw [NNReal.coe_inv, NNReal.coe_ofNat]
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun s => ?_
  simp only [Phi, BoundedContinuousFunction.coe_ofNormedAddCommGroup, PhiFun, Real.dist_eq]
  have hF1 := Fop_continuous (d := d) hGc (Vof_continuous L W₁)
  have hF2 := Fop_continuous (d := d) hGc (Vof_continuous L W₂)
  rw [← sub_div, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hF1.intervalIntegrable _ _) (hF2.intervalIntegrable _ _), abs_div,
    abs_of_pos (Real.cosh_pos _), div_le_iff₀ (Real.cosh_pos _)]
  have hb : ∀ t, |Fop d G (Vof L W₁) t - Fop d G (Vof L W₂) t| ≤
      (K * D / 2) * Real.cosh (L * t) := by
    intro t
    have := Fop_sub_le (d := d) hK (Vof_continuous L W₁) (Vof_continuous L W₂)
      (t := t) (B := D * Real.cosh (L * t)) (fun τ hτ => by
        unfold Vof
        rw [← mul_sub, abs_mul, abs_of_pos (Real.cosh_pos _)]
        have h1 : Real.cosh (L * τ) ≤ Real.cosh (L * t) := by
          rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_pos hL]
          exact mul_le_mul_of_nonneg_left hτ hL.le
        have h2 : |W₁ τ - W₂ τ| ≤ D := by
          rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist τ
        have h3 := Real.cosh_pos (L * τ)
        nlinarith [abs_nonneg (W₁ τ - W₂ τ)])
    calc _ ≤ K * (D * Real.cosh (L * t)) / 2 := this
      _ = (K * D / 2) * Real.cosh (L * t) := by ring
  have hI := abs_integral_le_cosh (hF1.sub hF2) hL hb s
  have hKL : (K : ℝ) / L ≤ 1 := by
    rw [div_le_one hL]; linarith
  have hc := Real.cosh_pos (L * s)
  calc |∫ t in (0:ℝ)..s, (Fop d G (Vof L W₁) t - Fop d G (Vof L W₂) t)|
      ≤ K * D / 2 * Real.cosh (L * s) / L := hI
    _ = (K / L) * (D / 2 * Real.cosh (L * s)) := by field_simp
    _ ≤ 1 * (D / 2 * Real.cosh (L * s)) := by gcongr
    _ = 2⁻¹ * D * Real.cosh (L * s) := by ring

/-- Global solution of the integral equation `V s = a + ∫₀ˢ Fop V`. -/
theorem exists_integral_solution {M : ℝ} (hM : ∀ x, |G x| ≤ M) {K : ℝ≥0}
    (hK : LipschitzWith K G) (a : ℝ) :
    ∃ V : ℝ → ℝ, Continuous V ∧ ∀ s, V s = a + ∫ t in (0:ℝ)..s, Fop d G V t := by
  have hc := Phi_contracting (d := d) hM hK a
  set W := ContractingWith.fixedPoint _ hc
  have hW : Phi d G hM hK.continuous a (L := K + 1) (by positivity) W = W :=
    ContractingWith.fixedPoint_isFixedPt _
  refine ⟨Vof ((K : ℝ) + 1) W, Vof_continuous _ W, fun s => ?_⟩
  have h := congrArg (fun f : ℝ →ᵇ ℝ => f s) hW
  simp only [Phi, BoundedContinuousFunction.coe_ofNormedAddCommGroup, PhiFun] at h
  have hcs := (Real.cosh_pos (((K : ℝ) + 1) * s)).ne'
  show Real.cosh (((K : ℝ) + 1) * s) * W s = _
  rw [← h]
  field_simp


/-! ## Regularity of the integral solution and the radial ODE -/

section Regular

variable {a : ℝ} {V : ℝ → ℝ}

/-- Derivative of the averaged right-hand side. -/
def F2op (d : ℕ) (G V : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ σ in (0:ℝ)..1,
    σ ^ (d - 1) * (σ ^ 2 * (deriv G (V (s * σ ^ 2)) * Fop d G V (s * σ ^ 2)))

lemma sol_hasDerivAt (hGc : Continuous G) (hV : Continuous V)
    (hsol : ∀ s, V s = a + ∫ t in (0:ℝ)..s, Fop d G V t) (s : ℝ) :
    HasDerivAt V (Fop d G V s) s := by
  have hF := Fop_continuous (d := d) hGc hV
  exact ((hF.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add a).congr_of_eventuallyEq
    (Eventually.of_forall hsol)

lemma Fop_hasDerivAt (hG : ContDiff ℝ 1 G) {M M1 : ℝ} (hM : ∀ x, |G x| ≤ M)
    (hM1 : ∀ x, |deriv G x| ≤ M1) (hV : Continuous V)
    (hVd : ∀ s, HasDerivAt V (Fop d G V s) s) (s : ℝ) :
    HasDerivAt (Fop d G V) (F2op d G V s) s := by
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hF := Fop_continuous (d := d) hGc hV
  unfold F2op
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun x σ => σ ^ (d - 1) * G (V (x * σ ^ 2)))
    (F' := fun x σ => σ ^ (d - 1) * (σ ^ 2 * (deriv G (V (x * σ ^ 2)) * Fop d G V (x * σ ^ 2))))
    (x₀ := s) (s := Set.univ) (bound := fun _ => M1 * (M / 2)) Filter.univ_mem
    (Eventually.of_forall fun x => (Continuous.aestronglyMeasurable (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun σ hσ x _ => by
      rw [Set.uIoc_of_le zero_le_one] at hσ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hσ.1]
      have h1 : σ ^ (d - 1) ≤ 1 := pow_le_one₀ hσ.1.le hσ.2
      have h2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.1.le hσ.2
      have h3 := hM1 (V (x * σ ^ 2))
      have h4 := Fop_abs_le (d := d) (V := V) hM (x * σ ^ 2)
      have h5 : 0 ≤ σ ^ (d - 1) := pow_nonneg hσ.1.le _
      have h6 : 0 ≤ σ ^ 2 := by positivity
      have h7 : |deriv G (V (x * σ ^ 2))| * |Fop d G V (x * σ ^ 2)| ≤ M1 * (M / 2) :=
        mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
      have h8 : 0 ≤ |deriv G (V (x * σ ^ 2))| * |Fop d G V (x * σ ^ 2)| := by positivity
      calc σ ^ (d - 1) * (σ ^ 2 * (|deriv G (V (x * σ ^ 2))| * |Fop d G V (x * σ ^ 2)|))
          ≤ 1 * (1 * (M1 * (M / 2))) := by gcongr
        _ = M1 * (M / 2) := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun σ _ x _ => by
      have h1 : HasDerivAt (fun x => x * σ ^ 2) (σ ^ 2) x := by
        simpa using (hasDerivAt_id x).mul_const (σ ^ 2)
      have h2 := (hVd (x * σ ^ 2)).comp x h1
      have h3 := (hGd (V (x * σ ^ 2))).hasDerivAt.comp x h2
      have h4 := h3.const_mul (σ ^ (d - 1))
      exact h4.congr_deriv (by ring))
  have := key.2.const_mul (1 / 2)
  exact this

lemma F2op_continuous (hG : ContDiff ℝ 1 G) (hV : Continuous V) :
    Continuous (F2op d G V) := by
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hF := Fop_continuous (d := d) hGc hV
  unfold F2op
  refine continuous_const.mul ?_
  have h : Continuous (fun p : ℝ × ℝ => p.2 ^ (d - 1) * (p.2 ^ 2 *
      (deriv G (V (p.1 * p.2 ^ 2)) * Fop d G V (p.1 * p.2 ^ 2)))) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t σ => σ ^ (d - 1) * (σ ^ 2 *
      (deriv G (V (t * σ ^ 2)) * Fop d G V (t * σ ^ 2)))) h 0 1

/-- The radial ODE `4 s F' + 2 d F = G(V)`, by integration by parts. -/
lemma radial_identity (hd : 1 ≤ d) (hG : ContDiff ℝ 1 G) (hV : Continuous V)
    (hVd : ∀ s, HasDerivAt V (Fop d G V s) s) (s : ℝ) :
    4 * s * F2op d G V s + 2 * d * Fop d G V s = G (V s) := by
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hF := Fop_continuous (d := d) hGc hV
  have hv : ∀ σ ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun σ => G (V (s * σ ^ 2)))
      (deriv G (V (s * σ ^ 2)) * (Fop d G V (s * σ ^ 2) * (s * (2 * σ)))) σ := by
    intro σ _
    have h1 : HasDerivAt (fun σ => s * σ ^ 2) (s * (2 * σ)) σ := by
      simpa using (hasDerivAt_pow 2 σ).const_mul s
    have h2 := (hVd (s * σ ^ 2)).comp σ h1
    exact (hGd (V (s * σ ^ 2))).hasDerivAt.comp σ h2
  have hu : ∀ σ ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun σ : ℝ => σ ^ d)
      ((d : ℝ) * σ ^ (d - 1)) σ := fun σ _ => by
    simpa using hasDerivAt_pow d σ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hd0 : d ≠ 0 := by omega
  simp only [one_pow, mul_one, one_mul, zero_pow hd0, zero_mul, sub_zero] at hibp
  have e1 : ∫ σ in (0:ℝ)..1, σ ^ d *
      (deriv G (V (s * σ ^ 2)) * (Fop d G V (s * σ ^ 2) * (s * (2 * σ)))) =
      4 * s * F2op d G V s := by
    unfold F2op
    rw [show 4 * s * ((1 / 2) * ∫ σ in (0:ℝ)..1, σ ^ (d - 1) * (σ ^ 2 *
        (deriv G (V (s * σ ^ 2)) * Fop d G V (s * σ ^ 2)))) =
        ∫ σ in (0:ℝ)..1, (2 * s) * (σ ^ (d - 1) * (σ ^ 2 *
        (deriv G (V (s * σ ^ 2)) * Fop d G V (s * σ ^ 2)))) by
      rw [intervalIntegral.integral_const_mul]; ring]
    congr 1
    funext σ
    have : σ ^ d = σ ^ (d - 1) * σ := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [this]; ring
  have e2 : ∫ σ in (0:ℝ)..1, (d : ℝ) * σ ^ (d - 1) * G (V (s * σ ^ 2)) =
      2 * d * Fop d G V s := by
    unfold Fop
    rw [show 2 * (d : ℝ) * ((1 / 2) * ∫ σ in (0:ℝ)..1, σ ^ (d - 1) * G (V (s * σ ^ 2))) =
        (d : ℝ) * ∫ σ in (0:ℝ)..1, σ ^ (d - 1) * G (V (s * σ ^ 2)) by ring,
      ← intervalIntegral.integral_const_mul]
    congr 1
    funext σ
    ring
  rw [e1, e2] at hibp
  linarith

/-- Primitive of `-G`. -/
def Pot (G : ℝ → ℝ) (u : ℝ) : ℝ := -∫ t in (0:ℝ)..u, G t

lemma energy_le (hd : 1 ≤ d) (hG : ContDiff ℝ 1 G) {M M1 : ℝ} (hM : ∀ x, |G x| ≤ M)
    (hM1 : ∀ x, |deriv G x| ≤ M1) (hV : Continuous V)
    (hsol : ∀ s, V s = a + ∫ t in (0:ℝ)..s, Fop d G V t) {s : ℝ} (hs : 0 ≤ s) :
    Pot G (V s) ≤ Pot G a := by
  have hGc : Continuous G := hG.continuous
  have hVd := sol_hasDerivAt hGc hV hsol
  have hFd := Fop_hasDerivAt hG hM hM1 hV hVd
  have hP : ∀ u, HasDerivAt (Pot G) (-G u) u := fun u =>
    (hGc.integral_hasStrictDerivAt 0 u).hasDerivAt.neg
  set F := Fop d G V
  set E : ℝ → ℝ := fun s => 2 * s * F s ^ 2 + Pot G (V s)
  have hE : ∀ s, HasDerivAt E ((2 - 2 * d) * F s ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun s => 2 * s * F s ^ 2)
        (2 * F s ^ 2 + 2 * s * (2 * F s * F2op d G V s)) s := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2:ℝ)
      have hb : HasDerivAt (fun s => F s ^ 2) (2 * F s * F2op d G V s) s := by
        exact ((hFd s).pow 2).congr_deriv (by norm_num <;> ring)
      exact ha.mul hb
    have h2 := (hP (V s)).comp s (hVd s)
    have h3 := h1.add h2
    have hid := radial_identity hd hG hV hVd s
    exact h3.congr_deriv (by linear_combination (F s) * hid)
  have hanti : Antitone E := antitone_of_deriv_nonpos (fun s => (hE s).differentiableAt)
    (fun s => by
      rw [(hE s).deriv]
      have : (2 - 2 * (d : ℝ)) ≤ 0 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _))
  have h0 : E 0 = Pot G a := by
    simp only [E, mul_zero, zero_mul, zero_add]
    rw [hsol 0, intervalIntegral.integral_same, add_zero]
  have hEs := hanti hs
  rw [h0] at hEs
  have : 0 ≤ 2 * s * F s ^ 2 := by positivity
  simp only [E] at hEs
  linarith

/-- The solution is `C²`. -/
lemma sol_contDiff (hG : ContDiff ℝ 1 G) {M M1 : ℝ} (hM : ∀ x, |G x| ≤ M)
    (hM1 : ∀ x, |deriv G x| ≤ M1) (hV : Continuous V)
    (hsol : ∀ s, V s = a + ∫ t in (0:ℝ)..s, Fop d G V t) : ContDiff ℝ 2 V := by
  have hGc : Continuous G := hG.continuous
  have hVd := sol_hasDerivAt hGc hV hsol
  have hFd := Fop_hasDerivAt hG hM hM1 hV hVd
  have hdV : deriv V = Fop d G V := funext fun s => (hVd s).deriv
  have hdF : deriv (Fop d G V) = F2op d G V := funext fun s => (hFd s).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (hVd s).differentiableAt, by simp, ?_⟩
  rw [hdV, contDiff_one_iff_deriv, hdF]
  exact ⟨fun s => (hFd s).differentiableAt, F2op_continuous hG hV⟩

end Regular

/-! ## The Laplacian of a function of `‖x‖²` -/

lemma laplacian_radial {n : ℕ} {V F F2 : ℝ → ℝ} (hV : ∀ s, HasDerivAt V (F s) s)
    (hF : ∀ s, HasDerivAt F (F2 s) s) (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) => V (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * F2 (‖x‖ ^ 2) + 2 * n * F (‖x‖ ^ 2) := by
  have h1 : ∀ y : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => V (‖y‖ ^ 2))
        ((2 * F (‖y‖ ^ 2)) • innerSL ℝ y) y := by
    intro y
    have := (hV (‖y‖ ^ 2)).comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    refine this.congr_fderiv ?_
    ext v
    simp [nsmul_eq_mul]
    try ring
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => V (‖y‖ ^ 2)) =
      fun y => (2 * F (‖y‖ ^ 2)) • innerSL ℝ y := funext fun y => (h1 y).fderiv
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => 2 * F (‖y‖ ^ 2))
      ((2:ℝ) • (F2 (‖x‖ ^ 2) • (2 • innerSL ℝ x))) x :=
    ((hF (‖x‖ ^ 2)).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul
      (2:ℝ)
  have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => innerSL ℝ y) (innerSL ℝ) x :=
    (innerSL ℝ).hasFDerivAt
  have h2 := hc.fun_smul hl
  have key : ∀ e : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => V (‖y‖ ^ 2))) x e e =
        2 * F (‖x‖ ^ 2) * ‖e‖ ^ 2 + 4 * F2 (‖x‖ ^ 2) * (inner ℝ x e) ^ 2 := by
    intro e
    rw [hfd, h2.fderiv]
    have hee : (innerSL ℝ e) e = ‖e‖ ^ 2 := real_inner_self_eq_norm_sq e
    simp [nsmul_eq_mul]
    rw [hee]
    try ring
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, key]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hn : ∀ i, ‖b i‖ ^ 2 = 1 := fun i => by rw [b.orthonormal.1 i]; norm_num
  have hs : ∑ i, (inner ℝ x (b i)) ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    congr 1; funext i; rw [real_inner_comm (b i) x]; ring
  simp only [hn, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  ring


/-! ## The critical nonlinearity and the final construction -/

/-- The nonlinearity `β u - u^p`. -/
def gfun (β p : ℝ) (u : ℝ) : ℝ := β * u - u ^ p

/-- A primitive of `-gfun` on `(0, ∞)`. -/
def Gam (β p : ℝ) (u : ℝ) : ℝ := -(β * u ^ 2 / 2) + u ^ (p + 1) / (p + 1)

lemma Gam_hasDerivAt {β p : ℝ} (hp : 0 < p + 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (Gam β p) (-gfun β p u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ (p + 1)) ((p + 1) * u ^ (p + 1 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have h3 := ((h2.const_mul β).div_const 2).neg.add (h1.div_const (p + 1))
  have e : -(β * (2 * u) / 2) + (p + 1) * u ^ (p + 1 - 1) / (p + 1) = -gfun β p u := by
    rw [add_sub_cancel_right]
    unfold gfun
    field_simp
    ring
  rw [e] at h3
  exact h3

lemma gfun_contDiffAt {β p : ℝ} {u : ℝ} (hu : 0 < u) : ContDiffAt ℝ 1 (gfun β p) u := by
  unfold gfun
  exact (contDiffAt_const.mul contDiffAt_id).sub (Real.contDiffAt_rpow_const_of_ne hu.ne')

theorem main_construction (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 u ∧
      (∀ x, 0 < u x) ∧
      (∀ x, -Laplacian.laplacian u x + β * u x =
        Real.rpow (u x) (((d : ℝ) + 2) / ((d : ℝ) - 2))) ∧
      ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
        ∃ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), u (x + t • v) ≠ u x := by
  set p : ℝ := ((d : ℝ) + 2) / ((d : ℝ) - 2) with hpdef
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 < p := by
    rw [hpdef, one_lt_div (by linarith)]
    linarith
  set q : ℝ := p - 1 with hqdef
  have hq : 0 < q := by linarith
  have hpq : p = q + 1 := by ring
  set a : ℝ := (β / 2) ^ q⁻¹ with hadef
  set C : ℝ := (β * (p + 1) / 2) ^ q⁻¹ with hCdef
  set c : ℝ := a / 2 with hcdef
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hc : 0 < c := by positivity
  have haq : a ^ q = β / 2 := Real.rpow_inv_rpow (by positivity) hq.ne'
  have hCq : C ^ q = β * (p + 1) / 2 := Real.rpow_inv_rpow (by positivity) hq.ne'
  have hca : c < a := by linarith
  have haC : a < C := by
    have : a ^ q < C ^ q := by rw [haq, hCq]; nlinarith
    exact (Real.rpow_lt_rpow_iff ha.le hC.le hq).1 this
  have hpow : ∀ u : ℝ, 0 < u → u ^ p = u ^ q * u := fun u hu => by
    rw [hpq, Real.rpow_add hu, Real.rpow_one]
  have hpow2 : ∀ u : ℝ, 0 < u → u ^ (p + 1) = u ^ q * u ^ 2 := fun u hu => by
    rw [show p + 1 = q + 2 by ring, Real.rpow_add hu, Real.rpow_two]
  have hp0 : 0 < p + 1 := by linarith
  -- values of the primitive
  have hk : β / 2 / (p + 1) < β / 4 := by
    rw [div_lt_iff₀ hp0]; nlinarith
  have hk0 : 0 < β / 2 / (p + 1) := by positivity
  have hGa : Gam β p a = a ^ 2 * (-(β / 2) + β / 2 / (p + 1)) := by
    unfold Gam; rw [hpow2 a ha, haq]; ring
  have hGC : Gam β p C = 0 := by
    unfold Gam; rw [hpow2 C hC, hCq]; field_simp; ring
  have hGc : -(β * c ^ 2 / 2) ≤ Gam β p c := by
    unfold Gam
    have : 0 ≤ c ^ (p + 1) / (p + 1) := by
      have := Real.rpow_nonneg hc.le (p + 1)
      positivity
    linarith
  have ha2 : 0 < a ^ 2 := by positivity
  have hGac : Gam β p a < Gam β p c := by
    have : Gam β p a < -(β * c ^ 2 / 2) := by
      rw [hGa, hcdef]; nlinarith
    linarith
  have hGaC : Gam β p a < Gam β p C := by
    rw [hGa, hGC]; nlinarith
  -- the truncated nonlinearity
  let χ : ContDiffBump ((c + C) / 2) :=
    ⟨(C - c) / 2, (C - c) / 2 + c / 2, by linarith, by linarith⟩
  set G : ℝ → ℝ := fun u => χ u * gfun β p u with hGdef
  have hχ1 : ∀ u ∈ Icc c C, χ u = 1 := fun u hu => by
    apply χ.one_of_mem_closedBall
    have hr : χ.rIn = (C - c) / 2 := rfl
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hr]
    constructor <;> linarith [hu.1, hu.2]
  have hχ0 : ∀ u, u ≤ c / 2 → χ u = 0 := fun u hu => by
    apply Function.notMem_support.1
    rw [χ.support_eq, Metric.mem_ball, Real.dist_eq, not_lt]
    show (C - c) / 2 + c / 2 ≤ _
    rw [abs_of_neg (by linarith)]
    linarith
  have hGeq : ∀ u ∈ Icc c C, G u = gfun β p u := fun u hu => by
    simp only [hGdef, hχ1 u hu, one_mul]
  have hGsm : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro u
    rcases lt_or_ge 0 u with hu | hu
    · exact χ.contDiff.contDiffAt.mul (gfun_contDiffAt hu)
    · have : G =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show u < c / 2 by linarith)] with v hv
        simp only [hGdef, hχ0 v hv.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hGcs : HasCompactSupport G := χ.hasCompactSupport.mul_right
  obtain ⟨M, hM⟩ := hGcs.exists_bound_of_continuous hGsm.continuous
  obtain ⟨M1, hM1⟩ := hGcs.deriv.exists_bound_of_continuous (hGsm.continuous_deriv le_rfl)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGcs hGsm (by norm_num)
  have hM' : ∀ x, |G x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact hM x
  have hM1' : ∀ x, |deriv G x| ≤ M1 := fun x => by rw [← Real.norm_eq_abs]; exact hM1 x
  -- the radial profile
  obtain ⟨V, hVc, hsol⟩ := exists_integral_solution (d := d) hM' hK a
  have hV0 : V 0 = a := by rw [hsol 0, intervalIntegral.integral_same, add_zero]
  have hd1 : 1 ≤ d := by omega
  have hE : ∀ s, 0 ≤ s → Pot G (V s) ≤ Pot G a := fun s hs =>
    energy_le hd1 hGsm hM' hM1' hVc hsol hs
  have hPot : ∀ x y, x ∈ Icc c C → y ∈ Icc c C →
      Pot G y - Pot G x = Gam β p y - Gam β p x := by
    intro x y hx hy
    have hsub : Set.uIcc y x ⊆ Icc c C := Set.uIcc_subset_Icc hy hx
    unfold Pot
    rw [neg_sub_neg, intervalIntegral.integral_interval_sub_left
      (hGsm.continuous.intervalIntegrable _ _) (hGsm.continuous.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_congr (g := gfun β p) (fun u hu => hGeq u (hsub hu))]
    have hgc : ContinuousOn (fun u => -gfun β p u) (Set.uIcc y x) := fun u hu =>
      (gfun_contDiffAt (β := β) (p := p) (hc.trans_le (hsub hu).1)).continuousAt.neg.continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Gam β p)
      (f' := fun u => -gfun β p u)
      (fun u hu => Gam_hasDerivAt hp0 (hc.trans_le (hsub hu).1)) hgc.intervalIntegrable
    rw [intervalIntegral.integral_neg] at hint
    linarith
  have hrange : ∀ s, 0 ≤ s → c < V s ∧ V s < C := by
    intro s hs
    constructor
    · by_contra h
      push_neg at h
      obtain ⟨s', hs', hVs'⟩ := intermediate_value_Icc' hs hVc.continuousOn
        ⟨h, by rw [hV0]; exact hca.le⟩
      have h1 := hE s' hs'.1
      rw [hVs'] at h1
      have h2 := hPot a c ⟨hca.le, haC.le⟩ ⟨le_rfl, by linarith⟩
      linarith
    · by_contra h
      push_neg at h
      obtain ⟨s', hs', hVs'⟩ := intermediate_value_Icc hs hVc.continuousOn
        ⟨by rw [hV0]; exact haC.le, h⟩
      have h1 := hE s' hs'.1
      rw [hVs'] at h1
      have h2 := hPot a C ⟨hca.le, haC.le⟩ ⟨by linarith, le_rfl⟩
      linarith
  have hVd := sol_hasDerivAt hGsm.continuous hVc hsol
  have hFd := Fop_hasDerivAt hGsm hM' hM1' hVc hVd
  have hV2 := sol_contDiff hGsm hM' hM1' hVc hsol
  refine ⟨fun x => V (‖x‖ ^ 2), hV2.comp (contDiff_norm_sq ℝ), fun x => ?_, fun x => ?_,
    fun v hv => ?_⟩
  · exact hc.trans (hrange _ (by positivity)).1
  · rw [laplacian_radial hVd hFd x]
    have hid := radial_identity hd1 hGsm hVc hVd (‖x‖ ^ 2)
    have hr := hrange (‖x‖ ^ 2) (by positivity)
    have hGV : G (V (‖x‖ ^ 2)) = gfun β p (V (‖x‖ ^ 2)) := hGeq _ ⟨hr.1.le, hr.2.le⟩
    show -(4 * ‖x‖ ^ 2 * F2op d G V (‖x‖ ^ 2) + 2 * d * Fop d G V (‖x‖ ^ 2)) +
      β * V (‖x‖ ^ 2) = V (‖x‖ ^ 2) ^ p
    rw [hid, hGV]
    unfold gfun
    ring
  · by_contra hcon
    push_neg at hcon
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hconst : ∀ s, 0 ≤ s → V s = a := by
      intro s hs
      have h1 := hcon 0 (Real.sqrt s / ‖v‖)
      have hn : ‖(Real.sqrt s / ‖v‖) • v‖ ^ 2 = s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ hv'.ne', Real.sq_sqrt hs]
      simp only [zero_add, norm_zero] at h1
      rw [hn] at h1
      rw [h1]
      simpa using hV0
    have h1 : HasDerivWithinAt V 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) a).congr_of_mem (fun y hy => hconst y hy)
        (Set.mem_Ici.2 (le_refl (0:ℝ)))
    have h2 := (hVd 0).hasDerivWithinAt (s := Ici 0)
    have h3 := (uniqueDiffWithinAt_Ici 0).eq_deriv _ h2 h1
    have hid := radial_identity hd1 hGsm hVc hVd 0
    rw [h3, hV0, hGeq a ⟨hca.le, haC.le⟩] at hid
    unfold gfun at hid
    rw [hpow a ha, haq] at hid
    nlinarith

end OMA.D429261

theorem OMA.solution : type_of% @OMA.S_mo_429261.main :=
  fun d hd β hβ => OMA.D429261.main_construction d hd β hβ
