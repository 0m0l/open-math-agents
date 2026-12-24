import OMAStatements.S_arxiv_2602_14019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ hμ2 hA hB hC hD hf hf0 hineq t ht
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = μ + 1 / 2 := ⟨_, rfl⟩
  rw [← hα]
  have hαpos : 0 < α := by rw [hα]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A + C * (1 + t) ^ D := ⟨_, rfl⟩
  rw [← hK]
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (1 + t) ^ D := Real.rpow_nonneg (by linarith) _
    rw [hK]
    have := mul_nonneg hC this
    linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun s => f (max s 0) / (1 + max s 0) ^ (1 / 2 - μ) :=
    ⟨_, rfl⟩
  have hmax : Continuous (fun s : ℝ => max s 0) := continuous_id.max continuous_const
  have hpos : ∀ s : ℝ, 0 < 1 + max s 0 := by
    intro s
    have := le_max_right s 0
    linarith
  have hcont : Continuous h := by
    rw [hh]
    have h1 : Continuous (fun s : ℝ => f (max s 0)) :=
      hf.comp_continuous hmax (fun s => le_max_right s 0)
    have h2 : Continuous (fun s : ℝ => (1 + max s 0) ^ (1 / 2 - μ)) :=
      (continuous_const.add hmax).rpow_const (fun s => Or.inl (ne_of_gt (hpos s)))
    exact h1.div h2 (fun s => ne_of_gt (Real.rpow_pos_of_pos (hpos s) _))
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => ∫ s in (0 : ℝ)..x, h s := ⟨_, rfl⟩
  have hFd : ∀ x, HasDerivAt F (h x) x := by
    intro x
    rw [hF]
    exact (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFeq : ∀ x, 0 ≤ x → F x = ∫ s in (0 : ℝ)..x, f s / (1 + s) ^ (1 / 2 - μ) := by
    intro x hx
    rw [hF]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hx] at hs
    simp only [hh, max_eq_left hs.1]
  have hbound : ∀ s, 0 ≤ s → s ≤ t → f s ≤ K + B * F s := by
    intro s hs hst
    have h1 := hineq s hs
    rw [← hFeq s hs] at h1
    have h2 : (1 + s) ^ D ≤ (1 + t) ^ D :=
      Real.rpow_le_rpow (by linarith) (by linarith) hD
    have h3 := mul_le_mul_of_nonneg_left h2 hC
    rw [hK]
    linarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ,
      H = fun s => (K + B * F s) * Real.exp (-(B / α * (1 + s) ^ α)) := ⟨_, rfl⟩
  have hHd : ∀ s, 0 ≤ s → HasDerivAt H
      ((B * h s) * Real.exp (-(B / α * (1 + s) ^ α)) +
        (K + B * F s) * (Real.exp (-(B / α * (1 + s) ^ α)) *
          (-(B / α * (1 * α * (1 + s) ^ (α - 1)))))) s := by
    intro s hs
    have h1 : HasDerivAt (fun x => K + B * F x) (B * h s) s :=
      ((hFd s).const_mul B).const_add K
    have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ α) (1 * α * (1 + s) ^ (α - 1)) s :=
      ((hasDerivAt_id s).const_add 1).rpow_const (Or.inl (ne_of_gt (by simp; linarith)))
    have h3 := ((h2.const_mul (B / α)).neg).exp
    rw [hH]
    exact h1.mul h3
  have hanti : AntitoneOn H (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · intro s hs
      exact (hHd s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hHd s hs.1.le).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := hs.1.le
      rw [(hHd s hs0).deriv]
      have hg : (1 + s) ^ (α - 1) = ((1 + s) ^ (1 / 2 - μ))⁻¹ := by
        rw [← Real.rpow_neg (by linarith)]
        congr 1
        rw [hα]; ring
      have hhs : h s = f s * (1 + s) ^ (α - 1) := by
        rw [hg]
        simp only [hh, max_eq_left hs0, div_eq_mul_inv]
      have hg0 : 0 ≤ (1 + s) ^ (α - 1) := Real.rpow_nonneg (by linarith) _
      have hc : B / α * (1 * α * (1 + s) ^ (α - 1)) = B * (1 + s) ^ (α - 1) := by
        field_simp
      rw [hc, hhs]
      have key : f s - (K + B * F s) ≤ 0 := by
        have := hbound s hs0 hs.2.le
        linarith
      have hE := (Real.exp_pos (-(B / α * (1 + s) ^ α))).le
      have hprod : 0 ≤ B * (1 + s) ^ (α - 1) * Real.exp (-(B / α * (1 + s) ^ α)) :=
        mul_nonneg (mul_nonneg hB.le hg0) hE
      have := mul_nonpos_of_nonneg_of_nonpos hprod key
      nlinarith [this]
  have hle : H t ≤ H 0 :=
    hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hF0 : F 0 = 0 := by
    rw [hF]
    simp
  have hH0 : H 0 ≤ K := by
    have h1 : Real.exp (-(B / α * (1 + 0) ^ α)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ B / α := (div_pos hB hαpos).le
      simp
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hK0
    simp only [hH, hF0, mul_zero, add_zero]
    simpa using h2
  have hfin : (K + B * F t) * Real.exp (-(B / α * (1 + t) ^ α)) ≤ K := by
    have := le_trans hle hH0
    simpa only [hH] using this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hfin
  have := hbound t ht le_rfl
  rw [mul_comm]
  linarith
