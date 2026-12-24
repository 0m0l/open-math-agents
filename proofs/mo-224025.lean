import OMAStatements.S_mo_224025

open OMA.S_mo_224025

private def points (t : ℝ) : Fin 6 → ℝ × ℝ :=
  ![(3, 4), (-3, 4), (3, -4), (-3, -4), (t, 0), (-t, 0)]

private noncomputable def near (t : ℝ) := Real.sqrt ((t - 3)^2 + 16)
private noncomputable def far (t : ℝ) := Real.sqrt ((t + 3)^2 + 16)

-- Same six-point construction as the accepted disproof, with one sign test at t = 5.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-224025.lean
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224025.main) := by
  intro h
  let F (t : ℝ) := 24 - 2 * t - (near t + far t)
  have hF : Continuous F := by dsimp [F, near, far]; fun_prop
  have h5 : 0 < F 5 := by
    have h20 : Real.sqrt 20 < 14 / 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have h80 : Real.sqrt 80 = 2 * Real.sqrt 20 := by
      rw [show (80 : ℝ) = 4 * 20 by norm_num, Real.sqrt_mul (by norm_num)]
      norm_num
    norm_num [F, near, far, h80]
    linarith
  obtain ⟨t, ht, htF⟩ := intermediate_value_Icc' (by norm_num : (5 : ℝ) ≤ 12)
    hF.continuousOn (show (0 : ℝ) ∈ Set.Icc (F 12) (F 5) from
      ⟨by dsimp [F, near, far]; linarith [Real.sqrt_nonneg ((12 - 3 : ℝ)^2 + 16),
                              Real.sqrt_nonneg ((12 + 3 : ℝ)^2 + 16)], h5.le⟩)
  have ht' : 5 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact h5.ne' htF)
  have hinj : Function.Injective (points t) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [points, Prod.mk.injEq] at hij ⊢ <;> linarith
  have hs (i : Fin 6) : distanceSum (points t) i = 24 + near t + far t := by
    have sq (k : ℝ) (hk : 0 ≤ k) : Real.sqrt (k ^ 2) = k := Real.sqrt_sq hk
    have s36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6^2 by norm_num, sq _ (by norm_num)]
    have s64 : Real.sqrt 64 = 8 := by rw [show (64 : ℝ) = 8^2 by norm_num, sq _ (by norm_num)]
    have s100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10^2 by norm_num, sq _ (by norm_num)]
    have st : Real.sqrt (t^2 * 4) = 2*t := by
      rw [show t^2 * 4 = (2*t)^2 by ring, sq _ (by linarith)]
    dsimp [F] at htF
    fin_cases i <;>
      norm_num [distanceSum, Fin.sum_univ_succ, points, planeDist, near, far,
        s36, s64, s100] at ⊢ <;>
      ring_nf <;> rw [st] <;> dsimp [near, far] at htF <;> ring_nf at htF <;> linarith
  obtain ⟨⟨x, y⟩, r, _, hr⟩ := h 6 (points t) hinj (fun i j _ => (hs i).trans (hs j).symm)
  have hsq (i : Fin 6) : ((points t i).1 - x)^2 + ((points t i).2 - y)^2 = r^2 := by
    rw [← hr i]
    exact (Real.sq_sqrt (by positivity)).symm
  have h0 := hsq 0
  have h1 := hsq 1
  have h2 := hsq 2
  have h4 := hsq 4
  change (3 - x)^2 + (4 - y)^2 = r^2 at h0
  change (-3 - x)^2 + (4 - y)^2 = r^2 at h1
  change (3 - x)^2 + (-4 - y)^2 = r^2 at h2
  change (t - x)^2 + (0 - y)^2 = r^2 at h4
  have hx : x = 0 := by nlinarith
  have hy : y = 0 := by nlinarith
  simp [hx, hy] at h0 h4
  nlinarith [sq_nonneg (t - 5)]
