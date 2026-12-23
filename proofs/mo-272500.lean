import OMAStatements.S_mo_272500
import Mathlib

namespace OMA.W259V

open scoped ContDiff

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable abbrev pr0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

noncomputable def Xf : E2 → E2 := fun q => pr0 q • q

noncomputable def e0 : E2 := EuclideanSpace.single 0 1
noncomputable def e1 : E2 := EuclideanSpace.single 1 1

theorem pr0_e0 : pr0 e0 = 1 := by simp [e0, pr0]
theorem pr0_e1 : pr0 e1 = 0 := by simp [e1, pr0]
theorem e0_0 : e0 0 = 1 := by simp [e0]
theorem e1_0 : e1 0 = 0 := by simp [e1]

theorem Xf_smooth : ContDiff ℝ ∞ Xf := by unfold Xf; fun_prop

theorem Xf_hasFDeriv (p : E2) :
    HasFDerivAt Xf (pr0 p • ContinuousLinearMap.id ℝ E2 + pr0.smulRight p) p :=
  HasFDerivAt.smul (c := fun q => pr0 q) pr0.hasFDerivAt (hasFDerivAt_id p)

theorem decomp (v : E2) : v = v 0 • e0 + v 1 • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1]

theorem e1_ne : e1 ≠ 0 := by
  intro h
  have := congrArg (fun v : E2 => v 1) h
  simp [e1] at this

theorem no_metric : ¬ ∃ (g : E2 → (E2 →L[ℝ] E2 →L[ℝ] ℝ)) (f : E2 → ℝ),
    OMA.S_mo_272500.IsPseudoRiemannianMetric g ∧ ContDiff ℝ ∞ f ∧
      ∀ p v, g p (Xf p) v = fderiv ℝ f p v := by
  rintro ⟨g, f, ⟨hg, hsym, hnd⟩, hf, hrel⟩
  have hdf : fderiv ℝ f = fun q => g q (Xf q) :=
    funext fun q => ContinuousLinearMap.ext fun v => (hrel q v).symm
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hS : ∀ p v w, fderiv ℝ (fderiv ℝ f) p v w = fderiv ℝ (fderiv ℝ f) p w v := by
    intro p v w
    exact (ContDiffAt.isSymmSndFDerivAt hf.contDiffAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      first
        | exact WithTop.coe_le_coe.mpr le_top
        | exact_mod_cast le_top
        | decide)) v w
  have hD : ∀ p v w, fderiv ℝ (fderiv ℝ f) p v w
      = g p (pr0 p • v + pr0 v • p) w + fderiv ℝ g p v (Xf p) w := by
    intro p v w
    rw [hdf, fderiv_clm_apply (hgd p) (Xf_hasFDeriv p).differentiableAt, (Xf_hasFDeriv p).fderiv]
    simp
  -- coefficient c
  have hc0 : ∀ t : ℝ, t ≠ 0 → g (t • e1) e1 e1 = 0 := by
    intro t ht
    have h1 := hS (t • e1) e0 e1
    rw [hD, hD] at h1
    have hX : Xf (t • e1) = 0 := by simp [Xf, e1_0]
    simp only [hX, map_zero, ContinuousLinearMap.zero_apply, add_zero, map_smul, pr0_e0,
      pr0_e1, smul_zero, zero_smul, one_smul, zero_add, ContinuousLinearMap.smul_apply,
      smul_eq_mul, mul_zero] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h ht
    · exact h
  have hc : g 0 e1 e1 = 0 := by
    have hcont : Continuous fun t : ℝ => g (t • e1) e1 e1 := by
      have := hg.continuous
      fun_prop
    have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hcont continuous_const
      (fun t ht => hc0 t ht)
    simpa using congrFun this 0
  -- coefficient b
  set K : ℝ → ℝ := fun s => fderiv ℝ g (s • e0) e1 e0 e0 - fderiv ℝ g (s • e0) e0 e0 e1 with hK
  have hb0 : ∀ s : ℝ, s ≠ 0 → g (s • e0) e0 e1 - s * K s = 0 := by
    intro s hs
    have h1 := hS (s • e0) e0 e1
    rw [hD, hD] at h1
    have hX : Xf (s • e0) = (s * s) • e0 := by simp [Xf, e0_0, smul_smul]
    have hsy : g (s • e0) e1 e0 = g (s • e0) e0 e1 := hsym _ _ _
    simp only [hX, map_add, map_smul, pr0_e0, pr0_e1, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, mul_one, zero_smul, add_zero, one_smul,
      zero_mul] at h1
    rw [hsy] at h1
    have h2 : s * (g (s • e0) e0 e1 - s * K s) = 0 := by
      rw [hK]; simp only; linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hs
    · exact h
  have hb : g 0 e0 e1 = 0 := by
    have hcont : Continuous fun s : ℝ => g (s • e0) e0 e1 - s * K s := by
      have h1 := hg.continuous
      have h2 := hg.continuous_fderiv (by simp)
      rw [hK]
      fun_prop
    have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hcont continuous_const
      (fun s hs => hb0 s hs)
    simpa using congrFun this 0
  apply e1_ne
  apply hnd 0 e1
  intro v
  rw [decomp v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc, hsym 0 e1 e0, hb]
  ring

end OMA.W259V

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272500.main) := by
  intro h
  exact OMA.W259V.no_metric (h OMA.W259V.Xf OMA.W259V.Xf_smooth)
