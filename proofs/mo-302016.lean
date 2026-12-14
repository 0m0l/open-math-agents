import OMAStatements.S_mo_302016

/-
Crux. For every p = (x, y, z) and v = (a, b, c) in Euclidean three-space, set
s = √3 and let B(p, v) in Euclidean five-space be the vector
  (s * (x*a - y*b), x*a + y*b - 2*z*c, s * (x*b + y*a),
    s * (x*c + z*a), s * (y*c + z*b)).
Then ‖B(p, v)‖² = 3 * ‖p‖² * ‖v‖² + ⟪p, v⟫².
-/

open OMA.S_mo_302016 Metric
open scoped Manifold ContDiff InnerProductSpace EuclideanSpace

noncomputable section

namespace Veronese

open ContinuousLinearMap

private def coordinateProduct (i j : Fin 3) : Euclidean 3 →L[ℝ] Euclidean 3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj i) (EuclideanSpace.proj j)

private def component (i : Fin 5) (b : Euclidean 3 →L[ℝ] Euclidean 3 →L[ℝ] ℝ) :
    Euclidean 3 →L[ℝ] Euclidean 3 →L[ℝ] Euclidean 5 :=
  (compL ℝ (Euclidean 3) ℝ (Euclidean 5) ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single i 1))).comp b

private def bilinear : Euclidean 3 →L[ℝ] Euclidean 3 →L[ℝ] Euclidean 5 :=
  component 0 (Real.sqrt 3 • (coordinateProduct 0 0 - coordinateProduct 1 1)) +
  component 1 (coordinateProduct 0 0 + coordinateProduct 1 1 - (2 : ℝ) • coordinateProduct 2 2) +
  component 2 (Real.sqrt 3 • (coordinateProduct 0 1 + coordinateProduct 1 0)) +
  component 3 (Real.sqrt 3 • (coordinateProduct 0 2 + coordinateProduct 2 0)) +
  component 4 (Real.sqrt 3 • (coordinateProduct 1 2 + coordinateProduct 2 1))

private theorem coordinateProduct_apply (i j : Fin 3) (p v : Euclidean 3) :
    coordinateProduct i j p v = p i * v j := rfl

private theorem component_apply (i k : Fin 5)
    (b : Euclidean 3 →L[ℝ] Euclidean 3 →L[ℝ] ℝ) (p v : Euclidean 3) :
    component i b p v k = if k = i then b p v else 0 := by
  simp [component, PiLp.single_apply]

private theorem bilinear_apply (p v : Euclidean 3) :
    bilinear p v = !₂[Real.sqrt 3 * (p 0 * v 0 - p 1 * v 1),
      p 0 * v 0 + p 1 * v 1 - 2 * (p 2 * v 2),
      Real.sqrt 3 * (p 0 * v 1 + p 1 * v 0),
      Real.sqrt 3 * (p 0 * v 2 + p 2 * v 0),
      Real.sqrt 3 * (p 1 * v 2 + p 2 * v 1)] := by
  ext i
  fin_cases i <;>
    norm_num [bilinear, component_apply, coordinateProduct_apply, Fin.ext_iff, smul_eq_mul] <;>
    ring

private theorem bilinear_norm_sq (p v : Euclidean 3) :
    ‖bilinear p v‖ ^ 2 = 3 * ‖p‖ ^ 2 * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2 := by
  rw [bilinear_apply]
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    Real.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private theorem bilinear_swap (p v : Euclidean 3) : bilinear p v = bilinear v p := by
  rw [bilinear_apply, bilinear_apply]
  ext i
  fin_cases i <;> simp <;> ring

private def quadratic (p : Euclidean 3) : Euclidean 5 :=
  (1 / 2 : ℝ) • bilinear p p

private theorem quadratic_hasFDerivAt (p : Euclidean 3) :
    HasFDerivAt quadratic (bilinear p) p := by
  have h := (bilinear.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) p)).const_smul
    (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • ((bilinear p).comp (ContinuousLinearMap.id ℝ (Euclidean 3)) +
      bilinear.flip p) = bilinear p := by
    apply ContinuousLinearMap.ext
    intro v
    change (1 / 2 : ℝ) • (bilinear p v + bilinear v p) = bilinear p v
    rw [bilinear_swap v p, ← two_smul ℝ, smul_smul]
    norm_num
  rw [← heq]
  exact h

private theorem quadratic_smooth : ContDiff ℝ 2 quadratic :=
  (bilinear.contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ)

private theorem quadratic_mem_sphere (p : UnitSphere 2) : quadratic p ∈
    Metric.sphere (0 : Euclidean 5) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [quadratic, norm_smul, mul_pow, bilinear_norm_sq, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere p]
  norm_num

private def immersion (p : UnitSphere 2) : UnitSphere 4 :=
  ⟨quadratic p, quadratic_mem_sphere p⟩

private theorem bilinear_norm_of_orthogonal (p v : Euclidean 3) (hp : ‖p‖ = 1)
    (hv : ⟪p, v⟫_ℝ = 0) : ‖bilinear p v‖ = Real.sqrt 3 * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [bilinear_norm_sq, hp, hv, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private theorem immersion_isometric : IsC2IsometricImmersion (Real.sqrt 3) immersion := by
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, Euclidean 3) 2
      (Subtype.val : UnitSphere 2 → Euclidean 3) := contMDiff_coe_sphere
  constructor
  · exact (quadratic_smooth.contMDiff.comp hcoe).codRestrict_sphere quadratic_mem_sphere
  · intro p v
    let w := mvfderiv (𝓡 2) (Subtype.val : UnitSphere 2 → Euclidean 3) p v
    have hw : w ∈ (ℝ ∙ (p : Euclidean 3))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := 2) p]
      exact ⟨v, rfl⟩
    have hdiff := (quadratic_hasFDerivAt (p : Euclidean 3)).differentiableAt.mdifferentiableAt
    have hchain :
        mvfderiv (𝓡 2) (quadratic ∘ (Subtype.val : UnitSphere 2 → Euclidean 3)) p v =
          bilinear p w := by
      change (mfderiv (𝓡 2) 𝓘(ℝ, Euclidean 5)
        (quadratic ∘ (Subtype.val : UnitSphere 2 → Euclidean 3)) p v : Euclidean 5) = _
      rw [mfderiv_comp_apply p hdiff (hcoe.mdifferentiableAt (by norm_num))]
      change (mfderiv 𝓘(ℝ, Euclidean 3) 𝓘(ℝ, Euclidean 5) quadratic
        (p : Euclidean 3) w : Euclidean 5) = _
      rw [mfderiv_eq_fderiv, (quadratic_hasFDerivAt (p : Euclidean 3)).fderiv]
      rfl
    change ‖mvfderiv (𝓡 2) (quadratic ∘ (Subtype.val : UnitSphere 2 → Euclidean 3)) p v‖ =
      Real.sqrt 3 * ‖w‖
    rw [hchain]
    exact bilinear_norm_of_orthogonal p w (norm_eq_of_mem_sphere p)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)

private theorem quadratic_neg (p : Euclidean 3) : quadratic (-p) = quadratic p := by
  simp [quadratic]

end Veronese

theorem OMA.solution : type_of% @OMA.S_mo_302016.main := by
  refine ⟨Real.sqrt 3, (Real.lt_sqrt (by norm_num)).2 (by norm_num), Veronese.immersion,
    Veronese.immersion_isometric, ?_⟩
  let p : UnitSphere 2 := ⟨EuclideanSpace.single 0 1, by
    simp [Metric.mem_sphere, dist_zero_right]⟩
  refine ⟨p, -p, ne_neg_of_mem_unit_sphere ℝ p, Subtype.ext ?_⟩
  exact (Veronese.quadratic_neg (p : Euclidean 3)).symm

