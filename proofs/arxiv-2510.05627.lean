import OMAStatements.S_arxiv_2510_05627
import Mathlib

open OMA.S_arxiv_2510_05627 Matrix

private lemma hasDerivAt_pair_sum {k : ℕ} (m l : ℝ → Fin k → ℝ) (m' l' : Fin k → ℝ) (t : ℝ)
    (hm : ∀ i : Fin k, HasDerivAt (fun s => m s i) (m' i) t)
    (hl : ∀ i : Fin k, HasDerivAt (fun s => l s i) (l' i) t) :
    HasDerivAt (fun s => ∑ i : Fin k, m s i * l s i)
      (∑ i : Fin k, (m' i * l t i + m t i * l' i)) t := by
  exact HasDerivAt.fun_sum fun i _ => (hm i).mul (hl i)

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k V m l m' l' t hm hl hV
    have hL := (hasDerivAt_pair_sum m l m' l' t hm hl).const_mul (1 / 2 : ℝ)
    refine (hV.sub hL).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    ring
  · intro k Vstar m l m' l' t hm hl hVs
    have hL := (hasDerivAt_pair_sum m l m' l' t hm hl).const_mul (1 / 2 : ℝ)
    refine (hVs.add hL).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    ring
  · intro II dI
    dsimp only
    unfold traceless frob
    have htr : (II - (II.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 0 := by
      simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (II - (II.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = 0 := by
      rw [Matrix.transpose_one, Matrix.one_mul, htr]
    have hdI : (dIᵀ * (II - (II.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace =
        (dIᵀ * II).trace - (II.trace / 2) * dI.trace := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
    have hpyth : (IIᵀ * II).trace =
        ((II - (II.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
          (II - (II.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace + II.trace ^ 2 / 2 := by
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hnonneg : 0 ≤ ((II - (II.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        (II - (II.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
      nlinarith [sq_nonneg ((II - (II.trace / 2) • 1) 0 0),
                 sq_nonneg ((II - (II.trace / 2) • 1) 0 1),
                 sq_nonneg ((II - (II.trace / 2) • 1) 1 0),
                 sq_nonneg ((II - (II.trace / 2) • 1) 1 1)]
    refine ⟨htr, h1, hdI, hpyth, by linarith, fun dH => ?_⟩
    rw [hdI]
    ring
  · intro g hg
    dsimp only
    unfold wpGradConst
    have hg_r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have habs : |((2 - 2 * (g : ℤ) : ℤ) : ℝ)| = 2 * ((g : ℝ) - 1) := by
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs, show Real.pi * (2 * ((g : ℝ) - 1)) / 2 = Real.pi * ((g : ℝ) - 1) by ring]
    refine ⟨rfl, ?_⟩
    apply mul_pos (by norm_num)
    exact Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith))
  · intro χ V a b v hab hv hV hbd
    have hC_nonneg : 0 ≤ wpGradConst χ * v := by
      unfold wpGradConst
      positivity
    have hcont : ContinuousOn V (Set.Icc a b) := fun t ht =>
      (hV t ht).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt V (deriv V t) t := fun t ht =>
      hV t ⟨ht.1.le, ht.2.le⟩
    have hupper : V b - V a ≤ wpGradConst χ * v * (b - a) := by
      let f : ℝ → ℝ := fun t => V t - wpGradConst χ * v * t
      have hf_anti : AntitoneOn f (Set.Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (hcont.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          exact ((hdiff t ht).sub ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hfd : deriv f t = deriv V t - wpGradConst χ * v := by
            have hd1 := (hdiff t ht).differentiableAt
            have hd2 : DifferentiableAt ℝ (fun y => wpGradConst χ * v * y) t :=
              ((hasDerivAt_id t).const_mul (wpGradConst χ * v)).differentiableAt
            change deriv (fun y => V y - wpGradConst χ * v * y) t = _
            rw [deriv_fun_sub hd1 hd2, show deriv (fun y => wpGradConst χ * v * y) t =
              wpGradConst χ * v by simpa using ((hasDerivAt_id t).const_mul (wpGradConst χ * v)).deriv]
          rw [hfd]
          have := (abs_le.mp (hbd t ⟨ht.1.le, ht.2.le⟩)).2
          linarith
      have h := hf_anti ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
      dsimp only [f] at h
      linarith
    have hlower : -(wpGradConst χ * v * (b - a)) ≤ V b - V a := by
      let g : ℝ → ℝ := fun t => V t + wpGradConst χ * v * t
      have hg_mono : MonotoneOn g (Set.Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (hcont.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          exact ((hdiff t ht).add ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hgd : deriv g t = deriv V t + wpGradConst χ * v := by
            have hd1 := (hdiff t ht).differentiableAt
            have hd2 : DifferentiableAt ℝ (fun y => wpGradConst χ * v * y) t :=
              ((hasDerivAt_id t).const_mul (wpGradConst χ * v)).differentiableAt
            change deriv (fun y => V y + wpGradConst χ * v * y) t = _
            rw [deriv_fun_add hd1 hd2, show deriv (fun y => wpGradConst χ * v * y) t =
              wpGradConst χ * v by simpa using ((hasDerivAt_id t).const_mul (wpGradConst χ * v)).deriv]
          rw [hgd]
          have := (abs_le.mp (hbd t ⟨ht.1.le, ht.2.le⟩)).1
          linarith
      have h := hg_mono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
      dsimp only [g] at h
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
