import OMAStatements.S_mo_265601
import Mathlib

-- Problem: mo-265601
-- Upstream: https://mathoverflow.net/questions/265601
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux265601

open MeasureTheory
open scoped ContDiff

noncomputable def X : Fin 2 → Fin 2 → ℂ := ![![1, 1], ![Complex.I, -Complex.I]]

noncomputable def u : ℝ × ℝ → ℂ := fun p => ((|p.1| : ℝ) : ℂ)

lemma u_cont : Continuous u := by
  unfold u; fun_prop

lemma span_top : Submodule.span ℂ (Set.range X) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have h0 : X 0 ∈ Submodule.span ℂ (Set.range X) := Submodule.subset_span ⟨0, rfl⟩
  have h1 : X 1 ∈ Submodule.span ℂ (Set.range X) := Submodule.subset_span ⟨1, rfl⟩
  have : w = ((w 0 + w 1) / 2) • X 0 + ((w 0 - w 1) / (2 * Complex.I)) • X 1 := by
    funext i
    fin_cases i
    · simp [X]; field_simp; ring
    · simp [X]; field_simp; ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

lemma D_eq (a : Fin 2 → ℂ) (ψ : ℝ × ℝ → ℂ) :
    OMA.S_mo_265601.D a ψ =
      fun p => a 0 * fderiv ℝ ψ p (1, 0) + a 1 * fderiv ℝ ψ p (0, 1) := rfl

lemma L_eq (φ : ℝ × ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) :
    ∑ i, OMA.S_mo_265601.D (X i) (OMA.S_mo_265601.D (X i) φ) p =
      4 * fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (0, 1) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ φ) := hd.differentiable (by simp)
  have hA : ∀ v : ℝ × ℝ, Differentiable ℝ (fun q => fderiv ℝ φ q v) := fun v =>
    hdd.clm_apply (differentiable_const v)
  have key : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ φ q v) p w
      = fderiv ℝ (fderiv ℝ φ) p w v := by
    intro v w
    rw [fderiv_clm_apply (hdd p) (differentiableAt_const v)]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ φ p :=
    (hφ.contDiffAt).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have hD : ∀ (a : Fin 2 → ℂ) (w : ℝ × ℝ),
      fderiv ℝ (OMA.S_mo_265601.D a φ) p w =
        a 0 * fderiv ℝ (fderiv ℝ φ) p w (1, 0) + a 1 * fderiv ℝ (fderiv ℝ φ) p w (0, 1) := by
    intro a w
    rw [D_eq]
    rw [fderiv_fun_add (((hA _).const_mul _) p) (((hA _).const_mul _) p)]
    rw [fderiv_const_mul (hA _ p), fderiv_const_mul (hA _ p)]
    simp [key]
  have hs := hsymm (1, 0) (0, 1)
  rw [Fin.sum_univ_two]
  simp only [OMA.S_mo_265601.D, hD, key]
  rw [hs]
  simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1)
    - 2 * fderiv ℝ (fderiv ℝ φ) p (0, 1) (1, 0)) * Complex.I_sq

lemma weak (φ : ℝ × ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ p, u p * ∑ i, OMA.S_mo_265601.D (X i) (OMA.S_mo_265601.D (X i) φ) p = 0 := by
  simp_rw [L_eq φ hφ]
  set g : ℝ × ℝ → ℂ := fun q => fderiv ℝ φ q (1, 0) with hg
  have hgs : ContDiff ℝ ∞ g :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hgc : HasCompactSupport g := hc.fderiv_apply (𝕜 := ℝ) (1, 0)
  have hg'c : HasCompactSupport (fun q => fderiv ℝ g q (0, 1)) := hgc.fderiv_apply (𝕜 := ℝ) (0, 1)
  have hg'cont : Continuous (fun q => fderiv ℝ g q (0, 1)) :=
    ((hgs.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h1 : Integrable (fun x => u x * fderiv ℝ g x (0, 1)) :=
    (u_cont.mul hg'cont).integrable_of_hasCompactSupport hg'c.mul_left
  have h2 : Integrable (fun x => u x * g x) :=
    (u_cont.mul hgs.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (ℝ × ℝ)))
    (f := u) (f' := fun _ => 0) (g := g) (g' := fun q => fderiv ℝ g q (0, 1)) (v := (0, 1))
    (B := ContinuousLinearMap.mul ℝ ℂ) (by simp) (by simpa using h1) (by simpa using h2)
    (by
      intro x _
      unfold HasLineDerivAt
      have : (fun t : ℝ => u (x + t • ((0, 1) : ℝ × ℝ))) = fun _ => u x := by
        funext t; simp [u]
      rw [this]; exact hasDerivAt_const _ _)
    (by
      intro x _
      exact ((hgs.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt _)
  simp only [ContinuousLinearMap.mul_apply', zero_mul, integral_zero, neg_zero] at h
  have : ∀ p, u p * (4 * fderiv ℝ g p (0, 1)) = 4 * (u p * fderiv ℝ g p (0, 1)) := by
    intro p; ring
  simp_rw [this]
  rw [integral_const_mul, h, mul_zero]

lemma not_smooth : ¬ ∃ v : ℝ × ℝ → ℂ, ContDiff ℝ ∞ v ∧ u =ᵐ[volume] v := by
  rintro ⟨v, hv, huv⟩
  have h : u = v := (u_cont.ae_eq_iff_eq volume hv.continuous).1 huv
  subst h
  have hd : DifferentiableAt ℝ (fun x : ℝ => (u (x, 0)).re) 0 := by
    have h1 : Differentiable ℝ (fun x : ℝ => u (x, 0)) :=
      (hv.differentiable (by simp)).comp (by fun_prop)
    exact (Complex.reCLM.differentiable.comp h1) 0
  apply not_differentiableAt_abs_zero
  convert hd using 1
  funext x
  simp [u]

end OMA.Aux265601

theorem OMA.solution : type_of% @OMA.S_mo_265601.main :=
  ⟨OMA.Aux265601.X, OMA.Aux265601.span_top, ⟨0, 1, by
      simp [OMA.Aux265601.X]⟩,
    OMA.Aux265601.u, OMA.Aux265601.u_cont, OMA.Aux265601.weak, OMA.Aux265601.not_smooth⟩
