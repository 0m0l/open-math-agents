import OMAStatements.S_mo_164739

open MeasureTheory ProbabilityTheory Polynomial

namespace OMA.A164739

lemma integrable_pow_gauss (n : ℕ) (μ : ℝ) (v : NNReal) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal μ v) := by
  have := (memLp_id_gaussianReal (μ := μ) (v := v) n).integrable_norm_pow'
  simpa using this.norm.mono' (by fun_prop) (by simp)

lemma integrable_poly_gauss (p : ℝ[X]) (μ : ℝ) (v : NNReal) :
    Integrable (fun x : ℝ => aeval x p) (gaussianReal μ v) := by
  have : (fun x : ℝ => aeval x p) = fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    funext x
    rw [aeval_eq_sum_range]
    simp [smul_eq_mul]
  rw [this]
  exact integrable_finsetSum _ fun i _ => (integrable_pow_gauss i μ v).const_mul _

lemma hasDerivAt_pdf (v : NNReal) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  unfold gaussianPDFReal
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * v)) (-(x / v)) x := by
    have h := ((hasDerivAt_pow 2 x).neg).div_const (2 * (v:ℝ))
    have h' : -((2:ℕ) * x ^ (2 - 1)) / (2 * (v:ℝ)) = -(x / v) := by
      field_simp
      norm_num
    rw [h'] at h
    simpa using h
  have h2 := (h1.exp).const_mul (√(2 * Real.pi * v))⁻¹
  refine h2.congr_deriv ?_
  ring

lemma integrable_vol (v : NNReal) (hv : v ≠ 0) (f : ℝ → ℝ) (hf : Integrable f (gaussianReal 0 v)) :
    Integrable (fun x => gaussianPDFReal 0 v x * f x) volume := by
  rw [gaussianReal_of_var_ne_zero 0 hv] at hf
  have := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hf
  simpa [toReal_gaussianPDF] using this

lemma stein (v : NNReal) (hv : v ≠ 0) (p : ℝ[X]) :
    ∫ x, x * aeval x p ∂(gaussianReal 0 v) = v * ∫ x, aeval x (derivative p) ∂(gaussianReal 0 v) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hxp : Integrable (fun x : ℝ => x * aeval x p) (gaussianReal 0 v) := by
    have := integrable_poly_gauss (X * p) 0 v
    simpa using this
  have h1 : Integrable (fun x : ℝ => gaussianPDFReal 0 v x * (x * aeval x p)) volume :=
    integrable_vol v hv _ hxp
  have h2 : Integrable (fun x : ℝ => gaussianPDFReal 0 v x * aeval x p) volume :=
    integrable_vol v hv _ (integrable_poly_gauss p 0 v)
  have h3 : Integrable (fun x : ℝ => gaussianPDFReal 0 v x * aeval x (derivative p)) volume :=
    integrable_vol v hv _ (integrable_poly_gauss (derivative p) 0 v)
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => aeval x p) (u' := fun x => aeval x (derivative p))
    (v := gaussianPDFReal 0 v) (v' := fun x => -(x / v) * gaussianPDFReal 0 v x)
    (fun x _ => by simpa using (Polynomial.hasDerivAt (p.map (algebraMap ℝ ℝ)) x))
    (fun x _ => hasDerivAt_pdf v hv x)
    (by
      refine (h1.const_mul (-(1 / (v:ℝ)))).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]
      field_simp)
    (h3.congr (ae_of_all _ fun x => by simp [Pi.mul_apply, mul_comm]))
    (h2.congr (ae_of_all _ fun x => by simp [Pi.mul_apply, mul_comm]))
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul] at key ⊢
  have e1 : ∫ x : ℝ, aeval x p * (-(x / v) * gaussianPDFReal 0 v x)
      = -(1 / (v:ℝ)) * ∫ x : ℝ, gaussianPDFReal 0 v x * (x * aeval x p) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    field_simp
  have e2 : ∫ x : ℝ, aeval x (derivative p) * gaussianPDFReal 0 v x
      = ∫ x : ℝ, gaussianPDFReal 0 v x * aeval x (derivative p) := by
    simp [mul_comm]
  rw [e1, e2] at key
  field_simp at key
  simp only [← mul_assoc]
  linarith

lemma stein_all (v : NNReal) (p : ℝ[X]) :
    ∫ x, x * aeval x p ∂(gaussianReal 0 v) = v * ∫ x, aeval x (derivative p) ∂(gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  · exact stein v hv p

lemma deriv_hasse (j : ℕ) (g : ℝ[X]) :
    derivative (hasseDeriv j g) = hasseDeriv j (derivative g) := by
  ext n
  rw [coeff_derivative, hasseDeriv_coeff, hasseDeriv_coeff, coeff_derivative]
  have h := Nat.choose_mul_succ_eq (n + j) j
  have h2 : n + j + 1 - j = n + 1 := by omega
  rw [h2] at h
  have h3 : ((n + j).choose j : ℝ) * ((n + j : ℕ) + 1) = ((n + j + 1).choose j : ℝ) * (n + 1) := by
    exact_mod_cast h
  have e1 : n + 1 + j = n + j + 1 := by omega
  rw [e1]
  push_cast at h3 ⊢
  linear_combination (g.coeff (n + j + 1)) * (-h3)

lemma eval_shift (g : ℝ[X]) (N : ℕ) (hN : g.natDegree < N) (a z : ℝ) :
    aeval (a + z) g = ∑ j ∈ Finset.range N, (hasseDeriv j g).eval a * z ^ j := by
  rw [coe_aeval_eq_eval, add_comm a z, ← taylor_eval, eval_eq_sum_range' (n := N)]
  · simp [taylor_coeff]
  · rw [natDegree_taylor]; exact hN

section core

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ ζ : Ω → ℝ) (ρ : ℝ)

noncomputable def Lam (f g : ℝ[X]) : ℝ := ∫ ω, aeval (ξ ω) f * aeval (ρ * ξ ω + ζ ω) g ∂P

variable {P ξ ζ ρ}

lemma lam_expand (hXm : AEMeasurable ξ P) (hZm : AEMeasurable ζ P)
    (hXint : ∀ A : ℝ[X], Integrable (fun ω => aeval (ξ ω) A) P)
    (hZint : ∀ j : ℕ, Integrable (fun ω => ζ ω ^ j) P)
    (hind : IndepFun ξ ζ P) (f g : ℝ[X]) (N : ℕ) (hN : g.natDegree < N) :
    Lam P ξ ζ ρ f g = ∑ j ∈ Finset.range N,
      (∫ ω, aeval (ξ ω) (f * (hasseDeriv j g).comp (C ρ * X)) ∂P) * ∫ ω, ζ ω ^ j ∂P := by
  have hind' : ∀ (A : ℝ[X]) (j : ℕ),
      IndepFun (fun ω => aeval (ξ ω) A) (fun ω => ζ ω ^ j) P := fun A j =>
    hind.comp (φ := fun x => aeval x A) (ψ := fun z => z ^ j)
      (A.continuous_aeval.measurable) (by fun_prop)
  unfold Lam
  have pt : ∀ ω, aeval (ξ ω) f * aeval (ρ * ξ ω + ζ ω) g = ∑ j ∈ Finset.range N,
      aeval (ξ ω) (f * (hasseDeriv j g).comp (C ρ * X)) * ζ ω ^ j := by
    intro ω
    rw [eval_shift g N hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [eval_comp, mul_assoc]
  rw [integral_congr_ae (ae_of_all _ pt), integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact hind.integral_fun_comp_mul_comp hXm hZm
      (f := fun x => aeval x (f * (hasseDeriv j g).comp (C ρ * X))) (g := fun z => z ^ j)
      (Continuous.aestronglyMeasurable (Polynomial.continuous_aeval _))
      (Continuous.aestronglyMeasurable (continuous_pow j))
  · intro j _
    exact (hind' _ j).integrable_mul (hXint _) (hZint j)

lemma lam_stein (hXm : AEMeasurable ξ P) (hZm : AEMeasurable ζ P)
    (hXint : ∀ A : ℝ[X], Integrable (fun ω => aeval (ξ ω) A) P)
    (hZint : ∀ j : ℕ, Integrable (fun ω => ζ ω ^ j) P)
    (hind : IndepFun ξ ζ P)
    (hstein : ∀ A : ℝ[X], ∫ ω, ξ ω * aeval (ξ ω) A ∂P = ∫ ω, aeval (ξ ω) (derivative A) ∂P)
    (f g : ℝ[X]) :
    Lam P ξ ζ ρ (X * f) g = Lam P ξ ζ ρ (derivative f) g + ρ * Lam P ξ ζ ρ f (derivative g) := by
  have hN1 : g.natDegree < g.natDegree + 1 := Nat.lt_succ_self _
  have hN2 : (derivative g).natDegree < g.natDegree + 1 :=
    by have := natDegree_derivative_le g; omega
  rw [lam_expand hXm hZm hXint hZint hind (X * f) g _ hN1,
    lam_expand hXm hZm hXint hZint hind (derivative f) g _ hN1,
    lam_expand hXm hZm hXint hZint hind f (derivative g) _ hN2, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have key : ∫ ω, aeval (ξ ω) (X * f * (hasseDeriv j g).comp (C ρ * X)) ∂P
      = ∫ ω, aeval (ξ ω) (derivative f * (hasseDeriv j g).comp (C ρ * X)) ∂P
        + ρ * ∫ ω, aeval (ξ ω) (f * (hasseDeriv j (derivative g)).comp (C ρ * X)) ∂P := by
    have h := hstein (f * (hasseDeriv j g).comp (C ρ * X))
    have e1 : ∀ ω, ξ ω * aeval (ξ ω) (f * (hasseDeriv j g).comp (C ρ * X))
        = aeval (ξ ω) (X * f * (hasseDeriv j g).comp (C ρ * X)) := by
      intro ω; simp [mul_assoc]
    have e2 : ∀ ω, aeval (ξ ω) (derivative (f * (hasseDeriv j g).comp (C ρ * X)))
        = aeval (ξ ω) (derivative f * (hasseDeriv j g).comp (C ρ * X))
          + ρ * aeval (ξ ω) (f * (hasseDeriv j (derivative g)).comp (C ρ * X)) := by
      intro ω
      rw [derivative_mul, derivative_comp, ← deriv_hasse]
      simp [derivative_mul]
      ring
    simp only [e1, e2] at h
    rw [h, integral_add, integral_const_mul]
    · exact hXint _
    · exact (hXint _).const_mul ρ
  rw [key]
  ring

noncomputable def He (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

lemma aeval_hermite (x : ℝ) (n : ℕ) : aeval x (hermite n) = aeval x (He n) := by
  unfold He
  rw [← aeval_map_algebraMap ℝ]
  rfl

lemma He_zero : He 0 = 1 := by
  simp [He, hermite_zero]

lemma He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by
  unfold He
  rw [hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, derivative_map]

lemma derivative_He_succ (n : ℕ) :
    derivative (He (n + 1)) = C ((n : ℝ) + 1) * He n := by
  induction n with
  | zero => simp [He_succ, He_zero]
  | succ n ih =>
    have h2 : derivative (derivative (He (n + 1))) = C ((n : ℝ) + 1) * derivative (He n) := by
      rw [ih, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [He_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, h2, ih]
    simp only [Nat.cast_add, Nat.cast_one, C_add, C_1]
    linear_combination (-(C (n : ℝ) + 1)) * He_succ n

lemma lam_sub (hXm : AEMeasurable ξ P) (hZm : AEMeasurable ζ P)
    (hXint : ∀ A : ℝ[X], Integrable (fun ω => aeval (ξ ω) A) P)
    (hZint : ∀ j : ℕ, Integrable (fun ω => ζ ω ^ j) P)
    (hind : IndepFun ξ ζ P) (f₁ f₂ g : ℝ[X]) :
    Lam P ξ ζ ρ (f₁ - f₂) g = Lam P ξ ζ ρ f₁ g - Lam P ξ ζ ρ f₂ g := by
  have hN1 : g.natDegree < g.natDegree + 1 := Nat.lt_succ_self _
  rw [lam_expand hXm hZm hXint hZint hind (f₁ - f₂) g _ hN1,
    lam_expand hXm hZm hXint hZint hind f₁ g _ hN1,
    lam_expand hXm hZm hXint hZint hind f₂ g _ hN1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul, ← integral_sub (hXint _) (hXint _)]
  simp [sub_mul]

lemma lam_C_mul (c : ℝ) (f g : ℝ[X]) :
    Lam P ξ ζ ρ f (C c * g) = c * Lam P ξ ζ ρ f g := by
  unfold Lam
  rw [← integral_const_mul]
  congr 1
  funext ω
  simp
  ring

lemma lam_zero_right (f : ℝ[X]) : Lam P ξ ζ ρ f 0 = 0 := by
  simp [Lam]

lemma lam_He_zero [IsProbabilityMeasure P]
    (hYint : ∀ A : ℝ[X], Integrable (fun ω => aeval (ρ * ξ ω + ζ ω) A) P)
    (hY : ∀ A : ℝ[X], ∫ ω, (ρ * ξ ω + ζ ω) * aeval (ρ * ξ ω + ζ ω) A ∂P
      = ∫ ω, aeval (ρ * ξ ω + ζ ω) (derivative A) ∂P) (m : ℕ) :
    Lam P ξ ζ ρ (He 0) (He m) = if m = 0 then 1 else 0 := by
  unfold Lam
  simp only [He_zero, map_one, one_mul]
  rcases m with _ | k
  · simp [He_zero]
  · have e : ∀ ω, aeval (ρ * ξ ω + ζ ω) (He (k + 1))
        = (ρ * ξ ω + ζ ω) * aeval (ρ * ξ ω + ζ ω) (He k)
          - aeval (ρ * ξ ω + ζ ω) (derivative (He k)) := by
      intro ω
      rw [He_succ]
      simp
    simp only [e]
    rw [integral_sub, hY]
    · simp
    · have := hYint (X * He k)
      simpa using this
    · exact hYint _

lemma lam_He [IsProbabilityMeasure P] (hXm : AEMeasurable ξ P) (hZm : AEMeasurable ζ P)
    (hXint : ∀ A : ℝ[X], Integrable (fun ω => aeval (ξ ω) A) P)
    (hZint : ∀ j : ℕ, Integrable (fun ω => ζ ω ^ j) P)
    (hind : IndepFun ξ ζ P)
    (hstein : ∀ A : ℝ[X], ∫ ω, ξ ω * aeval (ξ ω) A ∂P = ∫ ω, aeval (ξ ω) (derivative A) ∂P)
    (hYint : ∀ A : ℝ[X], Integrable (fun ω => aeval (ρ * ξ ω + ζ ω) A) P)
    (hY : ∀ A : ℝ[X], ∫ ω, (ρ * ξ ω + ζ ω) * aeval (ρ * ξ ω + ζ ω) A ∂P
      = ∫ ω, aeval (ρ * ξ ω + ζ ω) (derivative A) ∂P) :
    ∀ n m : ℕ, Lam P ξ ζ ρ (He n) (He m) = if n = m then (n.factorial : ℝ) * ρ ^ n else 0 := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [lam_He_zero hYint hY m]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, Ne.symm hm]
  | succ n ih =>
    intro m
    have h1 : Lam P ξ ζ ρ (He (n + 1)) (He m)
        = ρ * Lam P ξ ζ ρ (He n) (derivative (He m)) := by
      rw [He_succ, lam_sub hXm hZm hXint hZint hind, lam_stein hXm hZm hXint hZint hind hstein]
      ring
    rw [h1]
    rcases m with _ | k
    · simp [He_zero, lam_zero_right]
    · rw [derivative_He_succ, lam_C_mul, ih k]
      by_cases hk : n = k
      · subst hk
        simp [Nat.factorial_succ]
        ring
      · have : n + 1 ≠ k + 1 := fun h => hk (by omega)
        simp [hk]

end core

section assemble

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma hasLaw_std {A : Ω → ℝ} (hA : HasGaussianLaw A P) (hmean : ∫ ω, A ω ∂P = 0)
    (hvar : ∫ ω, A ω ^ 2 ∂P = 1) : HasLaw A (gaussianReal 0 1) P := by
  refine ⟨hA.aemeasurable, ?_⟩
  rw [hA.map_eq_gaussianReal]
  have h1 : Var[A; P] = 1 := by
    rw [variance_of_integral_eq_zero hA.aemeasurable hmean, hvar]
  have h2 : P[A] = 0 := hmean
  rw [h1, h2]
  simp

lemma integrable_of_law {A : Ω → ℝ} (hA : HasGaussianLaw A P) (f : ℝ → ℝ) (hfc : Continuous f)
    (hf : ∀ (μ : ℝ) (v : NNReal), Integrable f (gaussianReal μ v)) :
    Integrable (fun ω => f (A ω)) P := by
  have := hf (P[A]) (Var[A; P].toNNReal)
  rw [← hA.map_eq_gaussianReal] at this
  exact (integrable_map_measure hfc.aestronglyMeasurable hA.aemeasurable).1 this

lemma stein_law {A : Ω → ℝ} (hA : HasLaw A (gaussianReal 0 1) P) (p : ℝ[X]) :
    ∫ ω, A ω * aeval (A ω) p ∂P = ∫ ω, aeval (A ω) (derivative p) ∂P := by
  have h1 := hA.integral_comp (f := fun x : ℝ => x * aeval x p)
    (Continuous.aestronglyMeasurable (by fun_prop))
  have h2 := hA.integral_comp (f := fun x : ℝ => aeval x (derivative p))
    (Continuous.aestronglyMeasurable (Polynomial.continuous_aeval _))
  have h3 := stein_all 1 p
  simp only [Function.comp_def] at h1 h2
  rw [h1, h2, h3]
  simp


lemma main_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsGaussianProcess W P)
    (hmean : ∀ h, ∫ ω, W h ω ∂P = 0)
    (hcov : ∀ h g, ∫ ω, W h ω * W g ω ∂P = inner ℝ h g)
    (h g : H) (hh : ‖h‖ = 1) (hg : ‖g‖ = 1) (n m : ℕ) :
    ∫ ω, aeval (W h ω) (hermite n) * aeval (W g ω) (hermite m) ∂P
      = if n = m then (n.factorial : ℝ) * (inner ℝ h g) ^ n else 0 := by
  have : Nonempty H := ⟨h⟩
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  set ρ : ℝ := inner ℝ h g with hρ
  have hA : HasGaussianLaw (W h) P := hW.hasGaussianLaw_eval h
  have hB : HasGaussianLaw (W g) P := hW.hasGaussianLaw_eval g
  have hAvar : ∫ ω, W h ω ^ 2 ∂P = 1 := by
    have := hcov h h
    simp_rw [← pow_two] at this
    rw [this, real_inner_self_eq_norm_sq, hh]; norm_num
  have hBvar : ∫ ω, W g ω ^ 2 ∂P = 1 := by
    have := hcov g g
    simp_rw [← pow_two] at this
    rw [this, real_inner_self_eq_norm_sq, hg]; norm_num
  have hAlaw := hasLaw_std hA (hmean h) hAvar
  have hBlaw := hasLaw_std hB (hmean g) hBvar
  set Z : Ω → ℝ := fun ω => W g ω - ρ * W h ω with hZdef
  have hAB : HasGaussianLaw (fun ω => (W h ω, W g ω)) P := hW.hasGaussianLaw_prodMk
  have hAZ : HasGaussianLaw (fun ω => (W h ω, Z ω)) P := by
    have := hAB.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ) - ρ • ContinuousLinearMap.fst ℝ ℝ ℝ))
    simpa [Z] using this
  have hZ : HasGaussianLaw Z P := hAZ.snd
  have hcovAZ : cov[W h, Z; P] = 0 := by
    rw [covariance_eq_sub hA.memLp_two hZ.memLp_two]
    have e : ∀ ω, (W h * Z) ω = W h ω * W g ω - ρ * W h ω ^ 2 := by
      intro ω; simp [Z]; ring
    have i1 : Integrable (fun ω => W h ω * W g ω) P := hA.memLp_two.integrable_mul hB.memLp_two
    have i2 : Integrable (fun ω => W h ω ^ 2) P :=
      (hA.memLp_two.integrable_mul hA.memLp_two).congr (ae_of_all _ fun ω => by simp [pow_two])
    simp only [e]
    rw [integral_sub i1 (i2.const_mul ρ), integral_const_mul, hcov h g, hAvar, hmean h]
    simp [hρ]
  have hind : IndepFun (W h) Z P := hAZ.indepFun_of_covariance_eq_zero hcovAZ
  have hYeq : ∀ ω, ρ * W h ω + Z ω = W g ω := fun ω => by simp [Z]
  have hXint : ∀ A : ℝ[X], Integrable (fun ω => aeval (W h ω) A) P := fun A =>
    integrable_of_law hA (fun x => aeval x A) (Polynomial.continuous_aeval A)
      (fun μ v => integrable_poly_gauss A μ v)
  have hZint : ∀ j : ℕ, Integrable (fun ω => Z ω ^ j) P := fun j =>
    integrable_of_law hZ (fun x => x ^ j) (continuous_pow j)
      (fun μ v => integrable_pow_gauss j μ v)
  have hYint : ∀ A : ℝ[X], Integrable (fun ω => aeval (ρ * W h ω + Z ω) A) P := fun A => by
    simp only [hYeq]
    exact integrable_of_law hB (fun x => aeval x A) (Polynomial.continuous_aeval A)
      (fun μ v => integrable_poly_gauss A μ v)
  have hY : ∀ A : ℝ[X], ∫ ω, (ρ * W h ω + Z ω) * aeval (ρ * W h ω + Z ω) A ∂P
      = ∫ ω, aeval (ρ * W h ω + Z ω) (derivative A) ∂P := fun A => by
    simp only [hYeq]
    exact stein_law hBlaw A
  have key := lam_He hA.aemeasurable hZ.aemeasurable hXint hZint hind (stein_law hAlaw)
    hYint hY n m
  have e : ∀ ω, aeval (W h ω) (hermite n) * aeval (W g ω) (hermite m)
      = aeval (W h ω) (He n) * aeval (ρ * W h ω + Z ω) (He m) := by
    intro ω
    rw [aeval_hermite, aeval_hermite, hYeq]
  simp only [e]
  exact key

end assemble

end OMA.A164739

theorem OMA.solution : type_of% @OMA.S_mo_164739.main := by
  intro Ω H _ _ _ P W hW hmean hcov h g hh hg n m
  exact OMA.A164739.main_aux P W hW hmean hcov h g hh hg n m
