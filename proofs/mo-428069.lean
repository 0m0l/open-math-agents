import OMAStatements.S_mo_428069
import Mathlib

open MeasureTheory Complex Real OMA.S_mo_428069

private lemma det_one_add_vecMulVec {d : ℕ} (a b : Fin d → ℝ) :
    Matrix.det (1 + Matrix.of (fun i j => a i * b j)) = 1 + ∑ i : Fin d, a i * b i := by
  let A : Matrix (Fin d) (Fin 1) ℝ := fun i _ => a i
  let B : Matrix (Fin 1) (Fin d) ℝ := fun _ j => b j
  have hAB : A * B = Matrix.of (fun i j => a i * b j) := by
    ext i j; change ∑ x : Fin 1, A i x * B x j = a i * b j; simp [A, B]
  rw [← hAB, Matrix.det_one_add_mul_comm]
  rw [Matrix.det_fin_one]
  change 1 + ∑ x : Fin d, B 0 x * A x 0 = 1 + ∑ i : Fin d, a i * b i
  simp [A, B, mul_comm]

private lemma boost11_det_eq_one (η : ℝ) :
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      !![Real.cosh η, Real.sinh η; Real.sinh η, Real.cosh η]
    L.det = 1 := by
  intro L
  rw [Matrix.det_fin_two]
  have h := Real.cosh_sq_sub_sinh_sq η
  simpa [L, pow_two] using h

private lemma boost11_eq_mulVec (η : ℝ) (x : Fin 2 → ℝ) :
    boost11 η x =
      (!![Real.cosh η, Real.sinh η; Real.sinh η, Real.cosh η]).mulVec x := by
  ext i
  fin_cases i <;> simp [boost11, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma boost11_inv (η : ℝ) (x : Fin 2 → ℝ) :
    boost11 (-η) (boost11 η x) = x := by
  have hc := Real.cosh_sq_sub_sinh_sq η
  ext i
  fin_cases i
  · simp [boost11, Real.cosh_neg, Real.sinh_neg]; linear_combination x 0 * hc
  · simp [boost11, Real.cosh_neg, Real.sinh_neg]; linear_combination x 1 * hc

private lemma boost_param_deriv (η m : ℝ) (hm : 0 < m) (ξ : ℝ) :
    let φ : ℝ → ℝ := fun t => Real.sinh η * Real.sqrt (t ^ 2 + m ^ 2) + Real.cosh η * t
    let d : ℝ := Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.sinh η * ξ
    0 < d ∧
    Real.sqrt ((φ ξ) ^ 2 + m ^ 2) = d ∧
    HasDerivAt φ (d / Real.sqrt (ξ ^ 2 + m ^ 2)) ξ := by
  intro φ d
  have hs_pos : 0 < ξ ^ 2 + m ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (ξ ^ 2 + m ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hcs : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  have hcosh_pos : 0 < Real.cosh η := Real.cosh_pos η
  have hsq_abs : |ξ| < Real.sqrt (ξ ^ 2 + m ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ξ) (by nlinarith)
  have hcs_abs : |Real.sinh η| < Real.cosh η := by
    rw [abs_lt]; constructor <;> nlinarith [hcs, hcosh_pos, sq_nonneg (Real.cosh η + Real.sinh η),
      sq_nonneg (Real.cosh η - Real.sinh η)]
  have hd_pos : 0 < d := by
    have h1 : |Real.sinh η * ξ| ≤ |Real.sinh η| * |ξ| := by rw [abs_mul]
    have h2 : |Real.sinh η| * |ξ| < Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) := by
      calc |Real.sinh η| * |ξ| ≤ Real.cosh η * |ξ| :=
            mul_le_mul_of_nonneg_right hcs_abs.le (abs_nonneg _)
        _ < Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) :=
            mul_lt_mul_of_pos_left hsq_abs hcosh_pos
    linarith [neg_abs_le (Real.sinh η * ξ)]
  have hsq_phi : Real.sqrt ((φ ξ) ^ 2 + m ^ 2) = d := by
    have hsq_eq : (φ ξ) ^ 2 + m ^ 2 = d ^ 2 := by
      have hsq2 : Real.sqrt (ξ ^ 2 + m ^ 2) ^ 2 = ξ ^ 2 + m ^ 2 := Real.sq_sqrt hs_pos.le
      dsimp only [φ, d]
      nlinarith [hsq2, hcs]
    rw [hsq_eq, Real.sqrt_sq hd_pos.le]
  have hder_sq : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + m ^ 2))
      (ξ / Real.sqrt (ξ ^ 2 + m ^ 2)) ξ := by
    have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + m ^ 2) (2 * ξ) ξ := by
      simpa using (hasDerivAt_pow 2 ξ).add_const (m ^ 2)
    convert hinner.sqrt hs_pos.ne' using 1
    field_simp
  have hder_phi : HasDerivAt φ (d / Real.sqrt (ξ ^ 2 + m ^ 2)) ξ := by
    have h1 := hder_sq.const_mul (Real.sinh η)
    have h2 := (hasDerivAt_id ξ).const_mul (Real.cosh η)
    refine (h1.fun_add h2).congr_deriv ?_
    dsimp only [d]
    field_simp [hsq_pos.ne']; ring
  exact ⟨hd_pos, hsq_phi, hder_phi⟩

private lemma hasDerivAt_planeWave_0 (p : Fin 2 → ℝ) (y1 t : ℝ) :
    HasDerivAt
      (fun s : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (mink 1 p ![s, y1] : ℂ))))
      ((2 * Real.pi * Complex.I * (p 0 : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (mink 1 p ![t, y1] : ℂ)))) t := by
  have harg : HasDerivAt
      (fun s : ℝ => -(2 * Real.pi * Complex.I * (mink 1 p ![s, y1] : ℂ)))
      (2 * Real.pi * Complex.I * (p 0 : ℂ)) t := by
    have hlin : (fun s : ℝ => -(2 * Real.pi * Complex.I * (mink 1 p ![s, y1] : ℂ))) =
        fun s : ℝ => (2 * Real.pi * Complex.I * (p 0 : ℂ)) * (s : ℂ) -
          (2 * Real.pi * Complex.I * (p 1 * y1 : ℂ)) := by
      ext s
      simp [mink]
      ring
    rw [hlin]
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.const_mul (2 * Real.pi * Complex.I * (p 0 : ℂ))).sub_const
      (2 * Real.pi * Complex.I * ((p 1 : ℂ) * (y1 : ℂ)))
  simpa [mul_comm] using harg.cexp

private lemma hasDerivAt_planeWave_1 (p : Fin 2 → ℝ) (y0 t : ℝ) :
    HasDerivAt
      (fun s : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (mink 1 p ![y0, s] : ℂ))))
      ((-(2 * Real.pi * Complex.I * (p 1 : ℂ))) *
        Complex.exp (-(2 * Real.pi * Complex.I * (mink 1 p ![y0, t] : ℂ)))) t := by
  have harg : HasDerivAt
      (fun s : ℝ => -(2 * Real.pi * Complex.I * (mink 1 p ![y0, s] : ℂ)))
      (-(2 * Real.pi * Complex.I * (p 1 : ℂ))) t := by
    have hlin : (fun s : ℝ => -(2 * Real.pi * Complex.I * (mink 1 p ![y0, s] : ℂ))) =
        fun s : ℝ => (-(2 * Real.pi * Complex.I * (p 1 : ℂ))) * (s : ℂ) +
          (2 * Real.pi * Complex.I * (p 0 * y0 : ℂ)) := by
      ext s
      simp [mink]
      ring
    rw [hlin]
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.const_mul (-(2 * Real.pi * Complex.I * (p 1 : ℂ)))).add_const
      (2 * Real.pi * Complex.I * ((p 0 : ℂ) * (y0 : ℂ)))
  simpa [mul_comm] using harg.cexp

theorem OMA.solution : type_of% @OMA.S_mo_428069.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Mass-shell parametrization bijection
    intro d m hm
    refine ⟨?_, ?_⟩
    · intro p
      have hs : 0 < (∑ i : Fin d, (p i) ^ 2) + m ^ 2 := by
        have h0 : 0 ≤ ∑ i : Fin d, (p i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        positivity
      refine ⟨?_, ?_⟩
      · unfold mink shellParam
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← pow_two, Real.sq_sqrt hs.le]
        ring
      · exact Real.sqrt_pos.mpr hs
    · intro q hq hq0
      refine ⟨fun i => q i.succ, ?_, ?_⟩
      · ext j
        cases j using Fin.cases with
        | zero =>
          unfold shellParam
          simp only [Fin.cons_zero]
          have hsum : (∑ i : Fin d, (q i.succ) ^ 2) + m ^ 2 = (q 0) ^ 2 := by
            unfold mink at hq
            have : ∑ i : Fin d, q i.succ * q i.succ = ∑ i : Fin d, (q i.succ) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by ring
            linarith
          rw [hsum, Real.sqrt_sq hq0.le]
        | succ i =>
          simp [shellParam]
      · intro p hp
        ext i
        have := congr_fun hp i.succ
        simpa [shellParam] using this
  · -- (2) Matrix-determinant lemma comparison
    intro d m p hm
    dsimp only
    set s : ℝ := (∑ i : Fin d, (p i) ^ 2) + m ^ 2
    have hp_nn : 0 ≤ ∑ i : Fin d, (p i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hs_pos : 0 < s := by positivity
    have hg_sum : ∑ i : Fin d, (p i / Real.sqrt s) ^ 2 = (∑ i : Fin d, (p i) ^ 2) / s := by
      have : ∀ i : Fin d, (p i / Real.sqrt s) ^ 2 = (p i) ^ 2 / s := fun i => by
        rw [div_pow, Real.sq_sqrt hs_pos.le]
      simp_rw [this, Finset.sum_div]
    refine ⟨?_, ?_, ?_⟩
    · have hsub : (1 : Matrix (Fin d) (Fin d) ℝ) -
          Matrix.of (fun i j => (p i / Real.sqrt s) * (p j / Real.sqrt s)) =
          1 + Matrix.of (fun i j => (-(p i / Real.sqrt s)) * (p j / Real.sqrt s)) := by
        ext i j; simp [sub_eq_add_neg]
      rw [hsub, det_one_add_vecMulVec]
      have hneg : ∑ i : Fin d, -(p i / Real.sqrt s) * (p i / Real.sqrt s) =
          -(∑ i : Fin d, (p i / Real.sqrt s) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hneg, hg_sum]
      field_simp [hs_pos.ne']
      dsimp only [s]; ring
    · rw [det_one_add_vecMulVec]
      have hsq : ∑ i : Fin d, (p i / Real.sqrt s) * (p i / Real.sqrt s) =
          ∑ i : Fin d, (p i / Real.sqrt s) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hsq, hg_sum]
      field_simp [hs_pos.ne']
      dsimp only [s]; ring
    · intro hp_ne
      have hp_pos : 0 < ∑ i : Fin d, (p i) ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hp_ne
        exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
      have hlhs : m / Real.sqrt s = Real.sqrt (m ^ 2 / s) := by
        rw [Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le]
      rw [hlhs]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      exact div_lt_div_of_pos_right (by linarith) hs_pos
  · -- (3) Lorentz boost invariance of mink 1 and mass-shell measure
    intro η m hm
    refine ⟨?_, ?_⟩
    · intro x y
      have hcs := Real.cosh_sq_sub_sinh_sq η
      simp [mink, boost11]
      linear_combination (-(x 0 * y 0) + x 1 * y 1) * hcs
    · intro F _hInt
      let φ : ℝ → ℝ := fun t => Real.sinh η * Real.sqrt (t ^ 2 + m ^ 2) + Real.cosh η * t
      let ψ : ℝ → ℝ := fun t => Real.sinh (-η) * Real.sqrt (t ^ 2 + m ^ 2) + Real.cosh (-η) * t
      have hder : ∀ ξ ∈ (Set.univ : Set ℝ),
          HasDerivWithinAt φ
            ((Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.sinh η * ξ) /
              Real.sqrt (ξ ^ 2 + m ^ 2)) Set.univ ξ :=
        fun ξ _ => (boost_param_deriv η m hm ξ).2.2.hasDerivWithinAt
      have hleft : ∀ ξ : ℝ, ψ (φ ξ) = ξ := by
        intro ξ
        obtain ⟨_, hsq, _⟩ := boost_param_deriv η m hm ξ
        dsimp only [ψ]
        rw [hsq, Real.sinh_neg, Real.cosh_neg]
        dsimp only [φ]
        have hcs := Real.cosh_sq_sub_sinh_sq η
        calc -Real.sinh η * (Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.sinh η * ξ) +
              Real.cosh η * (Real.sinh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.cosh η * ξ)
            = (Real.cosh η ^ 2 - Real.sinh η ^ 2) * ξ := by ring
          _ = ξ := by rw [hcs, one_mul]
      have hright : ∀ y : ℝ, φ (ψ y) = y := by
        intro y
        obtain ⟨_, hsq, _⟩ := boost_param_deriv (-η) m hm y
        dsimp only [φ]
        have hsq' : Real.sqrt ((ψ y) ^ 2 + m ^ 2) =
            Real.cosh (-η) * Real.sqrt (y ^ 2 + m ^ 2) + Real.sinh (-η) * y := hsq
        rw [hsq', Real.sinh_neg, Real.cosh_neg]
        dsimp only [ψ]
        rw [Real.sinh_neg, Real.cosh_neg]
        have hcs := Real.cosh_sq_sub_sinh_sq η
        calc Real.sinh η * (Real.cosh η * Real.sqrt (y ^ 2 + m ^ 2) + -Real.sinh η * y) +
              Real.cosh η * (-Real.sinh η * Real.sqrt (y ^ 2 + m ^ 2) + Real.cosh η * y)
            = (Real.cosh η ^ 2 - Real.sinh η ^ 2) * y := by ring
          _ = y := by rw [hcs, one_mul]
      have hinj : Set.InjOn φ Set.univ := fun a _ b _ hab => by
        have := congr_arg ψ hab
        rwa [hleft, hleft] at this
      have himg : φ '' Set.univ = Set.univ :=
        Set.eq_univ_of_forall fun y => ⟨ψ y, Set.mem_univ _, hright y⟩
      let g : ℝ → ℂ := fun y => ((m / Real.sqrt (y ^ 2 + m ^ 2) : ℝ) : ℂ) * F y
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        MeasurableSet.univ hder hinj g
      rw [himg, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hchg
      rw [hchg]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      obtain ⟨hd_pos, hsq_phi, _⟩ := boost_param_deriv η m hm ξ
      have hs_pos : 0 < Real.sqrt (ξ ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
      change ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) * F (φ ξ) =
        |(Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.sinh η * ξ) / Real.sqrt (ξ ^ 2 + m ^ 2)| • g (φ ξ)
      rw [Complex.real_smul, abs_of_pos (div_pos hd_pos hs_pos)]
      dsimp only [g]
      rw [hsq_phi, ← mul_assoc]
      congr 1
      norm_cast
      have hden : Real.sqrt (ξ ^ 2 + m ^ 2) * Real.cosh η + ξ * Real.sinh η ≠ 0 := by linarith [hd_pos]
      field_simp [hden, hs_pos.ne']
  · -- (4a) Conjugation symmetry and boost covariance of lorFT11
    intro f p η
    refine ⟨?_, ?_⟩
    · unfold lorFT11
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [map_mul, starRingEnd_self_apply, ← Complex.exp_conj]
      congr 2
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    · unfold lorFT11
      let L : Matrix (Fin 2) (Fin 2) ℝ :=
        !![Real.cosh (-η), Real.sinh (-η); Real.sinh (-η), Real.cosh (-η)]
      let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun x => L.mulVec x
          invFun := fun x => boost11 η x
          map_add' := fun x y => Matrix.mulVec_add L x y
          map_smul' := fun r x => Matrix.mulVec_smul L r x
          left_inv := fun x => by
            change boost11 η (L.mulVec x) = x
            rw [← boost11_eq_mulVec (-η) x]
            simpa using boost11_inv (-η) x
          right_inv := fun x => by
            change L.mulVec (boost11 η x) = x
            rw [← boost11_eq_mulVec (-η) (boost11 η x)]
            exact boost11_inv η x }
      have hdet : |LinearMap.det e.toLinearMap| = 1 := by
        have : LinearMap.det e.toLinearMap = L.det := by
          change LinearMap.det (Matrix.toLin' L) = L.det
          exact LinearMap.det_toLin' L
        rw [this, boost11_det_eq_one (-η), abs_one]
      have hmp : MeasurePreserving e volume volume := by
        refine ⟨e.toLinearMap.continuous_of_finiteDimensional.measurable, ?_⟩
        ext s hs
        change (Measure.map (⇑e.toLinearMap) volume) s = volume s
        rw [Measure.map_apply e.toLinearMap.continuous_of_finiteDimensional.measurable hs]
        have hpre : e.toLinearMap ⁻¹' s = e.symm.toLinearMap '' s := by
          ext y; constructor
          · intro hy; exact ⟨e y, hy, e.symm_apply_apply y⟩
          · rintro ⟨z, hz, rfl⟩; simpa using hz
        rw [hpre, MeasureTheory.Measure.addHaar_image_linearMap volume e.symm.toLinearMap s]
        have hdet_symm : |LinearMap.det e.symm.toLinearMap| = 1 := by
          have h1 : LinearMap.det e.symm.toLinearMap * LinearMap.det e.toLinearMap = 1 := by
            rw [← LinearMap.det_comp]
            have : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
              ext x; simp
            simp [this]
          have h2 : |LinearMap.det e.symm.toLinearMap| * |LinearMap.det e.toLinearMap| = 1 := by
            rw [← abs_mul, h1, abs_one]
          rwa [hdet, mul_one] at h2
        rw [hdet_symm, ENNReal.ofReal_one, one_mul]
      have hchg := hmp.integral_comp ((LinearEquiv.toContinuousLinearEquiv e).toHomeomorph.measurableEmbedding)
        (fun y => f y * Complex.exp (-(2 * Real.pi * Complex.I * (mink 1 (boost11 (-η) p) y : ℂ))))
      rw [← hchg]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hx : e x = boost11 (-η) x := (boost11_eq_mulVec (-η) x).symm
      dsimp only
      rw [hx]
      congr 2
      have hmink : mink 1 (boost11 (-η) p) (boost11 (-η) x) = mink 1 p x := by
        have hcs := Real.cosh_sq_sub_sinh_sq (-η)
        simp [mink, boost11, Real.cosh_neg, Real.sinh_neg]
        have hcs' := Real.cosh_sq_sub_sinh_sq η
        linear_combination (-(p 0 * x 0) + p 1 * x 1) * hcs'
      rw [hmink]
  · -- (4b) Nonnegativity and reality of shellInner11 m F F
    intro m F hm
    unfold shellInner11
    let g : ℝ → ℝ := fun ξ =>
      (m / Real.sqrt (ξ ^ 2 + m ^ 2)) * Complex.normSq (F (shellParam 1 m (fun _ => ξ)))
    have heq : (fun ξ : ℝ =>
        ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) *
          F (shellParam 1 m (fun _ => ξ)) *
          starRingEnd ℂ (F (shellParam 1 m (fun _ => ξ)))) =
        fun ξ : ℝ => (g ξ : ℂ) := by
      ext ξ
      dsimp only [g]
      rw [mul_assoc, Complex.mul_conj, Complex.ofReal_mul]
    rw [heq]
    have hre : (∫ ξ : ℝ, (g ξ : ℂ)) = Complex.ofRealCLM (∫ ξ : ℝ, g ξ) := by
      by_cases hi : Integrable g volume
      · exact (Complex.ofRealCLM.integral_comp_comm hi)
      · have hic : ¬ Integrable (fun ξ : ℝ => (g ξ : ℂ)) volume := fun hc =>
          hi (by simpa using Complex.reCLM.integrable_comp hc)
        rw [MeasureTheory.integral_undef hi, MeasureTheory.integral_undef hic, map_zero]
    rw [hre]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofRealCLM_apply, Complex.ofReal_re]
    exact MeasureTheory.integral_nonneg fun ξ =>
      mul_nonneg (div_nonneg hm.le (Real.sqrt_nonneg _)) (Complex.normSq_nonneg _)
  · -- (5) Klein–Gordon annihilation
    intro m p x hp
    dsimp only
    set e : (Fin 2 → ℝ) → ℂ :=
      fun y => Complex.exp (-(2 * Real.pi * Complex.I * (mink 1 p y : ℂ)))
    have hd0 : (fun t : ℝ => deriv (fun s => e ![s, x 1]) t) =
        fun t : ℝ => (2 * Real.pi * Complex.I * (p 0 : ℂ)) * e ![t, x 1] := by
      ext t; exact (hasDerivAt_planeWave_0 p (x 1) t).deriv
    have hd1 : (fun t : ℝ => deriv (fun s => e ![x 0, s]) t) =
        fun t : ℝ => (-(2 * Real.pi * Complex.I * (p 1 : ℂ))) * e ![x 0, t] := by
      ext t; exact (hasDerivAt_planeWave_1 p (x 0) t).deriv
    rw [hd0, hd1]
    have hd00 := ((hasDerivAt_planeWave_0 p (x 1) (x 0)).const_mul
      (2 * Real.pi * Complex.I * (p 0 : ℂ))).deriv
    have hd11 := ((hasDerivAt_planeWave_1 p (x 0) (x 1)).const_mul
      (-(2 * Real.pi * Complex.I * (p 1 : ℂ)))).deriv
    rw [hd00, hd11]
    have hx_eq0 : ![x 0, x 1] = x := by ext i; fin_cases i <;> simp
    have hx_eq1 : ![x 0, x 1] = x := hx_eq0
    change -((2 * Real.pi * Complex.I * (p 0 : ℂ)) *
        ((2 * Real.pi * Complex.I * (p 0 : ℂ)) * e ![x 0, x 1])) +
      (-(2 * Real.pi * Complex.I * (p 1 : ℂ))) *
        ((-(2 * Real.pi * Complex.I * (p 1 : ℂ))) * e ![x 0, x 1]) -
      ((4 * Real.pi ^ 2 * m ^ 2 : ℝ) : ℂ) * e x = 0
    rw [hx_eq0]
    have hp_real : (p 0) ^ 2 - (p 1) ^ 2 - m ^ 2 = 0 := by
      simp [mink] at hp
      linarith
    have hp_c : ((p 0 : ℂ) ^ 2 - (p 1 : ℂ) ^ 2 - (m : ℂ) ^ 2) = 0 := by
      exact_mod_cast hp_real
    push_cast
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination 4 * (Real.pi : ℂ) ^ 2 * e x * hp_c -
      4 * (Real.pi : ℂ) ^ 2 * e x * ((p 0 : ℂ) ^ 2 - (p 1 : ℂ) ^ 2) * hI2
