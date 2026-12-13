import OMAStatements.S_mo_492695

namespace Mo492695Proof

open Real MeasureTheory Set Finset
open scoped BigOperators RealInnerProductSpace
open OMA.S_mo_492695

/-! ### Step 1: One-dimensional radial and Gaussian moment integrals -/

private lemma integral_Ioi_pow_mul_exp_neg_sq (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ k * exp (-(r ^ 2)) =
      (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have hs : 0 < ((k : ℝ) + 1) / 2 := by positivity
  rw [Real.Gamma_eq_integral hs]
  -- Substitute u = r^2 on Ioi 0 using integral_image_eq_integral_abs_deriv_smul
  let f : ℝ → ℝ := fun r => r ^ 2
  let f' : ℝ → ℝ := fun r => 2 * r
  let g : ℝ → ℝ := fun u => (1 / 2) * (exp (-u) * u ^ ((((k : ℝ) + 1) / 2) - 1))
  have hf_img : f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hu; exact ⟨√u, sqrt_pos.mpr hu, sq_sqrt hu.le⟩
  have hf_inj : InjOn f (Ioi (0 : ℝ)) := fun x hx y hy hxy => by
    have h1 : 0 < x := hx
    have h2 : 0 < y := hy
    have h3 : x ^ 2 = y ^ 2 := hxy
    nlinarith
  have hf_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' r) (Ioi (0 : ℝ)) r := fun r _ => by
    have := (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi (0 : ℝ))
    simpa [f, f'] using this
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj g
  rw [hf_img] at hchg
  rw [← integral_const_mul]
  change ∫ r in Ioi (0 : ℝ), r ^ k * exp (-(r ^ 2)) = ∫ u in Ioi (0 : ℝ), g u
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr_pos : 0 < r := hr
  simp only [f, f', g, smul_eq_mul, abs_of_pos (mul_pos two_pos hr_pos)]
  have hrpow : (r ^ 2) ^ ((((k : ℝ) + 1) / 2) - 1) = r ^ ((k : ℝ) - 1) := by
    rw [← rpow_natCast r 2, ← rpow_mul hr_pos.le]
    congr 1; push_cast; ring
  rw [hrpow]
  have hrpow2 : r ^ ((k : ℝ) - 1) * r = r ^ k := by
    calc r ^ ((k : ℝ) - 1) * r
        = r ^ ((k : ℝ) - 1) * r ^ (1 : ℝ) := by rw [rpow_one]
      _ = r ^ (((k : ℝ) - 1) + 1) := (rpow_add hr_pos _ _).symm
      _ = r ^ (k : ℝ) := by ring_nf
      _ = r ^ k := rpow_natCast r k
  calc r ^ k * exp (-(r ^ 2))
      = (r ^ ((k : ℝ) - 1) * r) * exp (-(r ^ 2)) := by rw [hrpow2]
    _ = 2 * r * (1 / 2 * (exp (-(r ^ 2)) * r ^ ((k : ℝ) - 1))) := by ring

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * exp (-(t ^ 2))) volume := by
  have h1 : Integrable (fun t : ℝ => |t| ^ k * exp (-(t ^ 2))) volume := by
    set C : ℝ := 1 + (2 : ℝ) ^ k * (k.factorial : ℝ)
    have hdom : Integrable (fun t : ℝ => C * exp (-(t ^ 2) / 2)) volume := by
      have hg := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      refine (hg.const_mul C).congr (ae_of_all _ (fun t => ?_))
      ring_nf
    refine hdom.mono' (by fun_prop) (ae_of_all _ (fun t => ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : 0 ≤ t ^ 2 / 2 := by positivity
    have h1_le_exp : 1 ≤ exp (t ^ 2 / 2) := one_le_exp hexp
    have hpow_le : (t ^ 2 / 2) ^ k / (k.factorial : ℝ) ≤ exp (t ^ 2 / 2) :=
      Real.pow_div_factorial_le_exp (t ^ 2 / 2) hexp k
    have hle1 : |t| ^ k ≤ 1 + (t ^ 2) ^ k := by
      by_cases ht : |t| ≤ 1
      · have : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
        have : 0 ≤ (t ^ 2) ^ k := by positivity
        linarith
      · have ht' : 1 < |t| := not_le.mp ht
        have hsq : |t| ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
        have : |t| ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg t) hsq k
        linarith
    have hle2 : (t ^ 2) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * exp (t ^ 2 / 2) := by
      have hfac : 0 < (k.factorial : ℝ) := by positivity
      have hmul := (div_le_iff₀ hfac).mp hpow_le
      rw [div_pow] at hmul
      have h2k : 0 < (2 : ℝ) ^ k := by positivity
      have := (div_le_iff₀ h2k).mp hmul
      nlinarith
    have hle3 : |t| ^ k ≤ C * exp (t ^ 2 / 2) := by
      unfold C
      nlinarith
    have hexp_mul : exp (t ^ 2 / 2) * exp (-(t ^ 2)) = exp (-(t ^ 2) / 2) := by
      rw [← exp_add]
      congr 1; ring
    calc |t| ^ k * exp (-(t ^ 2))
        ≤ (C * exp (t ^ 2 / 2)) * exp (-(t ^ 2)) :=
          mul_le_mul_of_nonneg_right hle3 (exp_pos _).le
      _ = C * exp (-(t ^ 2) / 2) := by rw [mul_assoc, hexp_mul]
  refine h1.mono' (by fun_prop) (ae_of_all _ (fun t => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (exp_pos _)]

private lemma integral_pow_mul_exp_neg_sq (k : ℕ) :
    ∫ t : ℝ, t ^ k * exp (-(t ^ 2)) = gaussianMoment k := by
  have hint := integrable_pow_mul_exp_neg_sq k
  have hsplit : ∫ t : ℝ, t ^ k * exp (-(t ^ 2)) =
      (∫ t in Ioi (0 : ℝ), t ^ k * exp (-(t ^ 2))) +
        (∫ t in (Ioi (0 : ℝ))ᶜ, t ^ k * exp (-(t ^ 2))) :=
    (integral_add_compl measurableSet_Ioi hint).symm
  rw [hsplit, compl_Ioi]
  have hneg : ∫ t in Iic (0 : ℝ), t ^ k * exp (-(t ^ 2)) =
      (-1 : ℝ) ^ k * ∫ t in Ioi (0 : ℝ), t ^ k * exp (-(t ^ 2)) := by
    have h2 := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun t => t ^ k * exp (-(t ^ 2)))
    simp only [neg_zero] at h2
    rw [← h2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    rw [neg_sq, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hneg, integral_Ioi_pow_mul_exp_neg_sq k]
  unfold gaussianMoment
  ring

/-! ### Step 2: N-dimensional Gaussian monomial integral via Fubini and polar coordinates -/

private lemma integral_gaussian_monomial_fubini {N : ℕ} (d : Fin N →₀ ℕ) :
    ∫ x : Space N, (∏ i, (x i) ^ (d i)) * exp (-(‖x‖ ^ 2)) =
      ∏ i, gaussianMoment (d i) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)
  have hchg := hmp.integral_comp
    (MeasurableEquiv.measurableEmbedding _)
    (fun y : Fin N → ℝ => ∏ i : Fin N, (y i) ^ (d i) * exp (-((y i) ^ 2)))
  have hchg' : ∫ x : Space N, (∏ i, (x i) ^ (d i)) * exp (-(‖x‖ ^ 2)) =
      ∫ y : Fin N → ℝ, ∏ i : Fin N, (y i) ^ (d i) * exp (-((y i) ^ 2)) := by
    convert hchg using 1
    congr 1
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_neg_distrib, exp_sum, ← Finset.prod_mul_distrib]
    rfl
  rw [hchg']
  have hpi : ∫ y : Fin N → ℝ, ∏ i : Fin N, (y i) ^ (d i) * exp (-((y i) ^ 2)) =
      ∏ i : Fin N, ∫ t : ℝ, t ^ (d i) * exp (-(t ^ 2)) :=
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (i : Fin N) (t : ℝ) => t ^ (d i) * exp (-(t ^ 2)))
  rw [hpi]
  refine Finset.prod_congr rfl (fun i _ => integral_pow_mul_exp_neg_sq (d i))

private lemma integral_gaussian_monomial_polar {N : ℕ} (hN : 0 < N) (d : Fin N →₀ ℕ) :
    ∫ x : Space N, (∏ i, (x i) ^ (d i)) * exp (-(‖x‖ ^ 2)) =
      (∫ u : UnitSphere N, ∏ i, ((u : Space N) i) ^ (d i) ∂(volume : Measure (Space N)).toSphere) *
        ((1 / 2) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (Space N) := inferInstance
  set μ : Measure (Space N) := volume
  set D : ℕ := ∑ i : Fin N, d i
  have hrank : Module.finrank ℝ (Space N) = N := finrank_euclideanSpace_fin
  have h1 : ∫ x : Space N, (∏ i, (x i) ^ (d i)) * exp (-(‖x‖ ^ 2)) =
      ∫ x : ({(0 : Space N)}ᶜ : Set (Space N)),
        (∏ i, (x.1 i) ^ (d i)) * exp (-(‖x.1‖ ^ 2)) ∂(μ.comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x : Space N => (∏ i, (x i) ^ (d i)) * exp (-(‖x‖ ^ 2))),
        restrict_compl_singleton]
  rw [h1]
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  let G : UnitSphere N × Ioi (0 : ℝ) → ℝ :=
    fun p => (∏ i, ((p.1 : Space N) i) ^ (d i)) * (p.2.1 ^ D * exp (-(p.2.1 ^ 2)))
  have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _) G
  have hG_eq : (fun x : ({(0 : Space N)}ᶜ : Set (Space N)) =>
      (∏ i, (x.1 i) ^ (d i)) * exp (-(‖x.1‖ ^ 2))) = G ∘ homeomorphUnitSphereProd (Space N) := by
    ext ⟨x, hx⟩
    simp only [Function.comp_apply, G, homeomorphUnitSphereProd_apply_snd_coe]
    have hx_ne : x ≠ 0 := hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hcoord : ∀ i : Fin N,
        ((homeomorphUnitSphereProd (Space N) ⟨x, hx⟩).1 : Space N) i = ‖x‖⁻¹ * x i := by
      intro i
      simp [homeomorphUnitSphereProd]
    simp_rw [hcoord, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hcancel : (‖x‖⁻¹) ^ D * (∏ i, (x i) ^ (d i)) * (‖x‖ ^ D * exp (-(‖x‖ ^ 2))) =
        (∏ i, (x i) ^ (d i)) * exp (-(‖x‖ ^ 2)) := by
      rw [inv_pow]
      have hne : ‖x‖ ^ D ≠ 0 := pow_ne_zero D hnx.ne'
      field_simp [hne]
    exact hcancel.symm
  rw [hG_eq]
  change ∫ x : ({(0 : Space N)}ᶜ : Set (Space N)),
      G (homeomorphUnitSphereProd (Space N) x) ∂(μ.comap (↑)) = _
  rw [hcomp, hrank]
  -- Now split product integral into sphere integral * radial integral
  rw [integral_prod_mul (f := fun u : UnitSphere N => ∏ i, ((u : Space N) i) ^ (d i))
    (g := fun r : Ioi (0 : ℝ) => r.1 ^ D * exp (-(r.1 ^ 2)))]
  congr 1
  -- Evaluate radial integral against volumeIoiPow (N - 1)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const (N - 1)).real_toNNReal)]
  rw [integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => Real.toNNReal (r ^ (N - 1)) • (r ^ D * exp (-(r ^ 2))))]
  have hrad_eq : ∫ r in Ioi (0 : ℝ), Real.toNNReal (r ^ (N - 1)) • (r ^ D * exp (-(r ^ 2))) =
      ∫ r in Ioi (0 : ℝ), r ^ (N - 1 + D) * exp (-(r ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), pow_add]
    ring
  rw [hrad_eq, integral_Ioi_pow_mul_exp_neg_sq (N - 1 + D)]
  congr 2
  have hcast : ((N - 1 + D : ℕ) : ℝ) + 1 = (N : ℝ) + ∑ i, (d i : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
    have hD : (D : ℝ) = ∑ i, (d i : ℝ) := by unfold D; push_cast; rfl
    rw [hD]; ring
  rw [hcast]

private lemma sphere_monomial_integral {N : ℕ} (hN : 0 < N) (d : Fin N →₀ ℕ) :
    (∫ x : UnitSphere N, ∏ i, ((x : Space N) i) ^ (d i) ∂(volume : Measure (Space N)).toSphere) =
      sphereMoment d := by
  have h1 := integral_gaussian_monomial_fubini d
  have h2 := integral_gaussian_monomial_polar hN d
  have hgam_pos : 0 < (1 / 2) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2) := by
    have harg : 0 < ((N : ℝ) + ∑ i, (d i : ℝ)) / 2 := by
      have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsum : 0 ≤ ∑ i : Fin N, (d i : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      linarith
    exact mul_pos (by norm_num) (Real.Gamma_pos_of_pos harg)
  unfold sphereMoment
  rw [eq_div_iff hgam_pos.ne']
  linarith

/-! ### Step 3: Expand `(1 + ⟪u, x⟫)^n * (1 + ⟪v, x⟫)^m` as `MvPolynomial.eval` -/

private lemma integrand_eq_mvPoly_eval {N : ℕ} (u v x : Space N) (n m : ℕ) :
    (1 + ⟪u, x⟫) ^ n * (1 + ⟪v, x⟫) ^ m =
      MvPolynomial.eval (fun i => x i) (integrandPolynomial u v n m) := by
  unfold integrandPolynomial
  simp only [map_mul, map_pow, map_add, map_one, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hinner : ∀ w : Space N, ⟪w, x⟫ = ∑ i : Fin N, w i * x i := fun w => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hinner u, hinner v]

private lemma main_proof :
    ∀ (N : ℕ), 0 < N → ∀ (u v : UnitSphere N) (n m : ℕ),
      let p := integrandPolynomial (u : Space N) (v : Space N) n m
      (∫ x : UnitSphere N, (1 + ⟪(u : Space N), (x : Space N)⟫) ^ n *
        (1 + ⟪(v : Space N), (x : Space N)⟫) ^ m ∂(volume : Measure (Space N)).toSphere) =
      ∑ d ∈ p.support, p.coeff d * sphereMoment d := by
  intro N hN u v n m p
  have hfun : (fun x : UnitSphere N => (1 + ⟪(u : Space N), (x : Space N)⟫) ^ n *
      (1 + ⟪(v : Space N), (x : Space N)⟫) ^ m) =
      fun x : UnitSphere N => ∑ d ∈ p.support, p.coeff d * ∏ i : Fin N, ((x : Space N) i) ^ (d i) := by
    ext x
    rw [integrand_eq_mvPoly_eval (u : Space N) (v : Space N) (x : Space N) n m,
      MvPolynomial.eval_eq']
  rw [hfun, integral_finsetSum p.support]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [integral_const_mul, sphere_monomial_integral hN d]
  · intro d _
    have hcont : Continuous (fun x : UnitSphere N =>
        p.coeff d * ∏ i : Fin N, ((x : Space N) i) ^ (d i)) := by
      refine continuous_const.mul (continuous_finsetProd Finset.univ (fun i _ => ?_))
      exact ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).pow (d i)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Mo492695Proof

theorem OMA.solution : type_of% @OMA.S_mo_492695.main :=
  Mo492695Proof.main_proof
