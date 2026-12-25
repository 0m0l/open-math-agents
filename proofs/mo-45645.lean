import OMAStatements.S_mo_45645
import Mathlib

private lemma strip_convex (f : ℂ → ℂ) (ML MR : ℝ) (hML : 0 < ML) (hMR : 0 < MR)
    (hfd : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)))
    (hB : ∃ c < Real.pi, ∃ B : ℝ,
      Asymptotics.IsBigO
        (Filter.comap (fun z : ℂ ↦ |z.im|) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)))
        f (fun z ↦ Real.exp (B * Real.exp (c * |z.im|))))
    (hL : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ ML)
    (hR : ∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ MR)
    (z : ℂ) (hz1 : 1 / 2 ≤ z.re) (hz2 : z.re ≤ 3 / 2) :
    ‖f z‖ ≤ ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2) := by
  let w : ℂ → ℂ := fun s ↦
    Complex.exp (-((3 / 2 : ℂ) - s) * (Real.log ML : ℂ) - (s - (1 / 2 : ℂ)) * (Real.log MR : ℂ))
  have hw_norm : ∀ s : ℂ, ‖w s‖ = ML ^ (s.re - 3 / 2) * MR ^ (1 / 2 - s.re) := by
    intro s
    rw [Complex.norm_exp]
    have hre : (-((3 / 2 : ℂ) - s) * (Real.log ML : ℂ) - (s - (1 / 2 : ℂ)) * (Real.log MR : ℂ)).re =
        (s.re - 3 / 2) * Real.log ML + (1 / 2 - s.re) * Real.log MR := by
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, Real.exp_add, Real.rpow_def_of_pos hML, Real.rpow_def_of_pos hMR]
    ring_nf
  have hw_diff : Differentiable ℂ w := by
    fun_prop
  let g : ℂ → ℂ := fun s ↦ f s * w s
  have hg_fd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)) :=
    ⟨hfd.differentiableOn.mul hw_diff.differentiableOn,
     hfd.continuousOn.mul hw_diff.continuous.continuousOn⟩
  have hg_B : ∃ c < Real.pi / ((3 / 2 : ℝ) - (1 / 2 : ℝ)), ∃ B : ℝ,
      Asymptotics.IsBigO
        (Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)))
        g (fun s ↦ Real.exp (B * Real.exp (c * |s.im|))) := by
    obtain ⟨c, hc, B, hO⟩ := hB
    refine ⟨c, by norm_num; exact hc, B, ?_⟩
    let K : ℝ := max (ML⁻¹) 1 * max (MR⁻¹) 1
    have hw_bd : Asymptotics.IsBigO
        (Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)))
        w (fun _ : ℂ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound K ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with s hs
      rw [hw_norm, norm_one, mul_one]
      have hs1 : (1 / 2 : ℝ) < s.re := hs.1
      have hs2 : s.re < (3 / 2 : ℝ) := hs.2
      have h1 : ML ^ (s.re - 3 / 2) ≤ max ML⁻¹ 1 := by
        have hlo : -1 ≤ s.re - 3 / 2 := by linarith
        have hhi : s.re - 3 / 2 ≤ 0 := by linarith
        by_cases hm : 1 ≤ ML
        · calc ML ^ (s.re - 3 / 2) ≤ ML ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm hhi
            _ = 1 := Real.rpow_zero ML
            _ ≤ max ML⁻¹ 1 := le_max_right _ _
        · push Not at hm
          calc ML ^ (s.re - 3 / 2) ≤ ML ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hML hm.le hlo
            _ = ML⁻¹ := Real.rpow_neg_one ML
            _ ≤ max ML⁻¹ 1 := le_max_left _ _
      have h2 : MR ^ (1 / 2 - s.re) ≤ max MR⁻¹ 1 := by
        have hlo : -1 ≤ 1 / 2 - s.re := by linarith
        have hhi : 1 / 2 - s.re ≤ 0 := by linarith
        by_cases hm : 1 ≤ MR
        · calc MR ^ (1 / 2 - s.re) ≤ MR ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm hhi
            _ = 1 := Real.rpow_zero MR
            _ ≤ max MR⁻¹ 1 := le_max_right _ _
        · push Not at hm
          calc MR ^ (1 / 2 - s.re) ≤ MR ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hMR hm.le hlo
            _ = MR⁻¹ := Real.rpow_neg_one MR
            _ ≤ max MR⁻¹ 1 := le_max_left _ _
      exact mul_le_mul h1 h2 (Real.rpow_nonneg hMR.le _) (le_trans zero_le_one (le_max_right _ _))
    obtain ⟨C, hC⟩ := hO.bound
    refine Asymptotics.IsBigO.of_bound (C * K) ?_
    filter_upwards [hC, Filter.mem_inf_of_right (Filter.mem_principal_self _)] with s hs hsm
    have hw_le : ‖w s‖ ≤ K := by
      rw [hw_norm]
      have hs1 : (1 / 2 : ℝ) < s.re := hsm.1
      have hs2 : s.re < (3 / 2 : ℝ) := hsm.2
      have h1 : ML ^ (s.re - 3 / 2) ≤ max ML⁻¹ 1 := by
        have hlo : -1 ≤ s.re - 3 / 2 := by linarith
        have hhi : s.re - 3 / 2 ≤ 0 := by linarith
        by_cases hm : 1 ≤ ML
        · calc ML ^ (s.re - 3 / 2) ≤ ML ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm hhi
            _ = 1 := Real.rpow_zero ML
            _ ≤ max ML⁻¹ 1 := le_max_right _ _
        · push Not at hm
          calc ML ^ (s.re - 3 / 2) ≤ ML ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hML hm.le hlo
            _ = ML⁻¹ := Real.rpow_neg_one ML
            _ ≤ max ML⁻¹ 1 := le_max_left _ _
      have h2 : MR ^ (1 / 2 - s.re) ≤ max MR⁻¹ 1 := by
        have hlo : -1 ≤ 1 / 2 - s.re := by linarith
        have hhi : 1 / 2 - s.re ≤ 0 := by linarith
        by_cases hm : 1 ≤ MR
        · calc MR ^ (1 / 2 - s.re) ≤ MR ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm hhi
            _ = 1 := Real.rpow_zero MR
            _ ≤ max MR⁻¹ 1 := le_max_right _ _
        · push Not at hm
          calc MR ^ (1 / 2 - s.re) ≤ MR ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hMR hm.le hlo
            _ = MR⁻¹ := Real.rpow_neg_one MR
            _ ≤ max MR⁻¹ 1 := le_max_left _ _
      exact mul_le_mul h1 h2 (Real.rpow_nonneg hMR.le _) (le_trans zero_le_one (le_max_right _ _))
    have hK_nn : 0 ≤ K := mul_nonneg (le_trans zero_le_one (le_max_right _ _))
      (le_trans zero_le_one (le_max_right _ _))
    calc ‖g s‖ = ‖f s‖ * ‖w s‖ := norm_mul _ _
      _ ≤ (C * ‖Real.exp (B * Real.exp (c * |s.im|))‖) * K :=
            mul_le_mul hs hw_le (norm_nonneg _) (le_trans (norm_nonneg _) hs)
      _ = C * K * ‖Real.exp (B * Real.exp (c * |s.im|))‖ := by ring
  have hg_L : ∀ s : ℂ, s.re = 1 / 2 → ‖g s‖ ≤ 1 := by
    intro s hs
    simp only [g, norm_mul, hw_norm, hs]
    norm_num
    rw [Real.rpow_neg_one]
    calc ‖f s‖ * ML⁻¹ ≤ ML * ML⁻¹ := mul_le_mul_of_nonneg_right (hL s hs) (inv_nonneg.mpr hML.le)
      _ = 1 := mul_inv_cancel₀ hML.ne'
  have hg_R : ∀ s : ℂ, s.re = 3 / 2 → ‖g s‖ ≤ 1 := by
    intro s hs
    simp only [g, norm_mul, hw_norm, hs]
    norm_num
    rw [Real.rpow_neg_one]
    calc ‖f s‖ * MR⁻¹ ≤ MR * MR⁻¹ := mul_le_mul_of_nonneg_right (hR s hs) (inv_nonneg.mpr hMR.le)
      _ = 1 := mul_inv_cancel₀ hMR.ne'
  have hle1 : ‖g z‖ ≤ 1 :=
    PhragmenLindelof.vertical_strip hg_fd hg_B hg_L hg_R hz1 hz2
  simp only [g, norm_mul, hw_norm] at hle1
  have hpos : 0 < ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2) :=
    mul_pos (Real.rpow_pos_of_pos hML _) (Real.rpow_pos_of_pos hMR _)
  have hinv : (ML ^ (z.re - 3 / 2) * MR ^ (1 / 2 - z.re)) *
      (ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2)) = 1 := by
    rw [show ML ^ (z.re - 3 / 2) * MR ^ (1 / 2 - z.re) *
          (ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2)) =
        (ML ^ (z.re - 3 / 2) * ML ^ (3 / 2 - z.re)) *
          (MR ^ (1 / 2 - z.re) * MR ^ (z.re - 1 / 2)) by ring]
    rw [← Real.rpow_add hML, ← Real.rpow_add hMR]
    norm_num
  calc ‖f z‖
      = ‖f z‖ * ((ML ^ (z.re - 3 / 2) * MR ^ (1 / 2 - z.re)) *
          (ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2))) := by rw [hinv, mul_one]
    _ = (‖f z‖ * (ML ^ (z.re - 3 / 2) * MR ^ (1 / 2 - z.re))) *
          (ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2)) := by ring
    _ ≤ 1 * (ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2)) :=
          mul_le_mul_of_nonneg_right hle1 hpos.le
    _ = ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2) := one_mul _

theorem OMA.solution : type_of% @OMA.S_mo_45645.main := by
  refine ⟨strip_convex, ?_, ?_⟩
  · intro f N k hN hfd hB hL hR
    have hN0 : 0 < N := by linarith
    have hlog : 0 < Real.log N := Real.log_pos hN
    have hML : 0 < Real.sqrt N * Real.log N ^ k := mul_pos (Real.sqrt_pos.mpr hN0) (pow_pos hlog k)
    have hMR : 0 < Real.log N ^ k := pow_pos hlog k
    have h := strip_convex f (Real.sqrt N * Real.log N ^ k) (Real.log N ^ k) hML hMR hfd hB hL hR 1
      (by norm_num) (by norm_num)
    have heq : (Real.sqrt N * Real.log N ^ k) ^ (3 / 2 - (1 : ℂ).re) *
        (Real.log N ^ k) ^ ((1 : ℂ).re - 1 / 2) = N ^ (1 / 4 : ℝ) * Real.log N ^ k := by
      have hre : (1 : ℂ).re = 1 := rfl
      rw [hre]
      norm_num
      rw [Real.mul_rpow (Real.sqrt_nonneg N) (pow_nonneg hlog.le k), mul_assoc,
        ← Real.rpow_add hMR]
      norm_num
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
      norm_num
    rwa [heq] at h
  · intro f N B m hN hfd hsp
    have hlog : 0 < Real.log N := Real.log_pos hN
    have hR : 0 < 1 / Real.log N := div_pos one_pos hlog
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR hfd hsp
    rw [one_div, inv_pow, div_inv_eq_mul] at h
    exact h
