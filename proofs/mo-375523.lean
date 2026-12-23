import OMAStatements.S_mo_375523
import Mathlib

open scoped InnerProductSpace

open OMA.S_mo_375523

namespace OMA.P_mo_375523

/-- A determinant-one map that preserves the round conformal structure is orthogonal. -/
theorem orthogonal_of_proportional (T : E ≃ₗ[ℝ] E) (hdet : T.det = 1)
    (h : ∀ x : E, x ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∀ u v : E,
      directionForm T x u v = c * directionForm (LinearEquiv.refl ℝ E) x u v) :
    ∀ u v : E, ⟪T u, T v⟫_ℝ = ⟪u, v⟫_ℝ := by
  let L : E →ₗ[ℝ] E := T.toLinearMap
  let G : E →ₗ[ℝ] E := L.adjoint ∘ₗ L
  have hG : G.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self L
  have hdim : Module.finrank ℝ E = 3 := by simp [E]
  let b := hG.eigenvectorBasis hdim
  let eigenvalues := hG.eigenvalues hdim
  have heigen (i : Fin 3) : G (b i) = eigenvalues i • b i :=
    hG.apply_eigenvectorBasis hdim i
  have hgram (u v : E) : ⟪T u, T v⟫_ℝ = ⟪u, G v⟫_ℝ :=
    (L.adjoint_inner_right u (L v)).symm
  have hnorm (i : Fin 3) : ⟪T (b i), T (b i)⟫_ℝ = eigenvalues i := by
    rw [hgram, heigen, real_inner_smul_right, b.inner_eq_one, mul_one]
  have hoff (i j : Fin 3) (hij : i ≠ j) : ⟪T (b i), T (b j)⟫_ℝ = 0 := by
    rw [hgram, heigen, real_inner_smul_right, b.inner_eq_zero hij, mul_zero]
  -- At the direction of b k, the other two basis vectors lie in the tangent plane.
  have hcompare (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) : eigenvalues i = eigenvalues j := by
    obtain ⟨c, _, hc⟩ := h (b k) (b.toBasis.ne_zero k)
    have hscale (a : Fin 3) (hka : k ≠ a) : eigenvalues a = c := by
      simpa only [directionForm, LinearEquiv.refl_apply, hnorm, hoff k a hka,
        b.inner_eq_zero hka, b.inner_eq_one, zero_mul, zero_div, sub_zero, mul_one]
        using hc (b a) (b a)
    exact (hscale i hki).trans (hscale j hkj).symm
  have h01 : eigenvalues 0 = eigenvalues 1 := hcompare 0 1 2 (by decide) (by decide)
  have h02 : eigenvalues 0 = eigenvalues 2 := hcompare 0 2 1 (by decide) (by decide)
  have hconstant (i : Fin 3) : eigenvalues i = eigenvalues 0 := by
    fin_cases i
    · rfl
    · exact h01.symm
    · exact h02.symm
  have hdetL : L.det = 1 := by
    have hval := congrArg (fun d : ℝˣ => (d : ℝ)) hdet
    simpa only [LinearEquiv.coe_det, Units.val_one] using hval
  have hdetAdj : L.adjoint.det = L.det := by
    simpa only [LinearMap.det_toMatrix, star_trivial] using
      (congrArg Matrix.det (LinearMap.toMatrix_adjoint b b L)).trans
        (Matrix.det_conjTranspose _)
  have hdetG : G.det = 1 := by
    rw [show G = L.adjoint ∘ₗ L from rfl, LinearMap.det_comp, hdetAdj, hdetL, mul_one]
  have hscalar : G = eigenvalues 0 • LinearMap.id := by
    apply b.toBasis.ext
    intro i
    change G (b i) = eigenvalues 0 • b i
    rw [heigen, hconstant]
  have hcube : eigenvalues 0 ^ 3 = 1 := by
    simpa only [hscalar, LinearMap.det_smul, LinearMap.det_id, mul_one, hdim] using hdetG
  have hnonneg : 0 ≤ eigenvalues 0 := by rw [← hnorm]; exact real_inner_self_nonneg
  have hone : eigenvalues 0 = 1 :=
    (pow_left_inj₀ (n := 3) (b := (1 : ℝ)) hnonneg zero_le_one (by decide)).mp
      (by simpa using hcube)
  intro u v
  rw [hgram, hscalar, hone, one_smul, LinearMap.id_apply]

end OMA.P_mo_375523

open OMA.P_mo_375523

theorem OMA.solution : type_of% @OMA.S_mo_375523.main := by
  intro A B hA hB
  let T := B.trans A.symm
  have hdet : T.det = 1 := by
    simp [T, hA, hB]
  constructor
  · intro h
    apply orthogonal_of_proportional T hdet
    intro x hx
    obtain ⟨c, hc, hform⟩ := h (B x) (fun hzero => hx (B.injective (hzero.trans B.map_zero.symm)))
    refine ⟨c, hc, fun u v => ?_⟩
    simpa [T, directionForm] using hform (B u) (B v)
  · intro h x _
    refine ⟨1, zero_lt_one, fun u v => ?_⟩
    have hinner (s t : E) : ⟪A.symm s, A.symm t⟫_ℝ = ⟪B.symm s, B.symm t⟫_ℝ := by
      simpa using h (B.symm s) (B.symm t)
    simp only [directionForm, hinner, one_mul]
