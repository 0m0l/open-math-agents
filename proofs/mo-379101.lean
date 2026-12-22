import OMAStatements.S_mo_379101
import Mathlib

namespace OMA.W298

theorem inv_sq_integral (t : ℝ) (ht : 1 ≤ t) :
    ∫ s in (1 : ℝ)..t, (s ^ 2)⁻¹ ≤ 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) t, HasDerivAt (fun y : ℝ => -y⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have := (hasDerivAt_inv hx0).neg
    rw [neg_neg] at this
    exact this
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume 1 t := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    have : 0 < x := by linarith [hx.1]
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have : 0 < t⁻¹ := by positivity
  simp
  linarith

theorem aux : ∀ C : ℝ, 0 < C → ∃ C' : ℝ, 0 < C' ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ∀ Y : ℝ → ℝ, ContinuousOn Y (Set.Ici 1) → (∀ t : ℝ, 1 ≤ t → 0 ≤ Y t) →
        (∀ T : ℝ, 1 ≤ T →
          Y T - 1 / (100 * T ^ 2) * (∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * Y t)
            ≤ C * ((α ^ 2 + Real.exp (-T)) / T ^ 2) * Y 1) →
        ∀ T : ℝ, 1 ≤ T → Y T ≤ C' * ((α ^ 2 + Real.exp (-T)) / T ^ 2) * Y 1 := by
  intro C hC
  refine ⟨2 * C, by linarith, ?_⟩
  intro α hα0 hα1 Y hY hYnn hyp T hT
  set f : ℝ → ℝ := fun t => (α ^ 2 + Real.exp (-t)) / t ^ 2 with hf
  have fpos : ∀ t, 1 ≤ t → 0 < f t := by
    intro t ht
    have : 0 < t := by linarith
    have := Real.exp_pos (-t)
    simp only [hf]; positivity
  have fcont : ContinuousOn f (Set.Ici 1) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx; have : (0:ℝ) < x := by simp at hx; linarith
      positivity
  have hsub : Set.Icc 1 T ⊆ Set.Ici (1 : ℝ) := Set.Icc_subset_Ici_self
  have gcont : ContinuousOn (fun t => Y t / f t) (Set.Icc 1 T) := by
    apply ContinuousOn.div (hY.mono hsub) (fcont.mono hsub)
    intro x hx; exact (fpos x hx.1).ne'
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT) gcont
  set M := Y t0 / f t0 with hM
  have ht01 : 1 ≤ t0 := ht0.1
  have ft0 := fpos t0 ht01
  have hYM : ∀ s ∈ Set.Icc 1 T, Y s ≤ M * f s := by
    intro s hs
    have : Y s / f s ≤ Y t0 / f t0 := hmax hs
    rwa [div_le_iff₀ (fpos s hs.1)] at this
  have hY1 : 0 ≤ Y 1 := hYnn 1 le_rfl
  have hM0 : 0 ≤ M := div_nonneg (hYnn t0 ht01) ft0.le
  -- integral bound
  set K := 3 * M * (α ^ 2 + Real.exp (-t0)) with hK
  have hcmp : ∀ s ∈ Set.Icc (1 : ℝ) t0,
      (α ^ 2 + Real.exp (-(t0 - s))) * Y s ≤ K * (s ^ 2)⁻¹ := by
    intro s hs
    have hs1 : 1 ≤ s := hs.1
    have hsT : s ∈ Set.Icc 1 T := ⟨hs.1, hs.2.trans ht0.2⟩
    have h1 := hYM s hsT
    have e1 : Real.exp (-(t0 - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.2])
    have e2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e3 : Real.exp (-(t0 - s)) * Real.exp (-s) = Real.exp (-t0) := by
      rw [← Real.exp_add]; ring_nf
    have p1 := Real.exp_pos (-(t0 - s))
    have p2 := Real.exp_pos (-s)
    have p3 := Real.exp_pos (-t0)
    have spos : 0 < s ^ 2 := by positivity
    have step1 : (α ^ 2 + Real.exp (-(t0 - s))) * Y s ≤
        (α ^ 2 + Real.exp (-(t0 - s))) * (M * f s) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine step1.trans ?_
    simp only [hf, hK]
    rw [div_eq_mul_inv]
    have hinv : 0 < (s ^ 2)⁻¹ := by positivity
    have key : (α ^ 2 + Real.exp (-(t0 - s))) * (α ^ 2 + Real.exp (-s)) ≤
        3 * (α ^ 2 + Real.exp (-t0)) := by
      have a2 : α ^ 2 ≤ 1 := by nlinarith
      have a0 : 0 ≤ α ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left e1 a0, mul_le_mul_of_nonneg_left e2 a0,
        mul_le_mul_of_nonneg_left a2 a0]
    have := mul_le_mul_of_nonneg_right key (mul_nonneg hM0 hinv.le)
    nlinarith [this]
  have hint1 : IntervalIntegrable (fun s => (α ^ 2 + Real.exp (-(t0 - s))) * Y s)
      MeasureTheory.volume 1 t0 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht01]
    apply ContinuousOn.mul (by fun_prop)
    exact hY.mono Set.Icc_subset_Ici_self
  have hint2 : IntervalIntegrable (fun s : ℝ => K * (s ^ 2)⁻¹) MeasureTheory.volume 1 t0 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht01]
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro x hx
    have : 0 < x := by linarith [hx.1]
    positivity
  have hI : (∫ s in (1 : ℝ)..t0, (α ^ 2 + Real.exp (-(t0 - s))) * Y s) ≤ K := by
    have h := intervalIntegral.integral_mono_on ht01 hint1 hint2 hcmp
    rw [intervalIntegral.integral_const_mul] at h
    have hK0 : 0 ≤ K := by have := Real.exp_pos (-t0); positivity
    have := inv_sq_integral t0 ht01
    nlinarith
  have hh := hyp t0 ht01
  have hYt0 : Y t0 = M * f t0 := by
    simp only [hM]; field_simp
  have t0pos : 0 < t0 ^ 2 := by positivity
  have hcoef : 1 / (100 * t0 ^ 2) * K = 3 / 100 * M * f t0 := by
    simp only [hK, hf]; field_simp
  have hmain : M * f t0 ≤ C * f t0 * Y 1 + 3 / 100 * M * f t0 := by
    have : 1 / (100 * t0 ^ 2) * (∫ s in (1 : ℝ)..t0, (α ^ 2 + Real.exp (-(t0 - s))) * Y s)
        ≤ 1 / (100 * t0 ^ 2) * K := mul_le_mul_of_nonneg_left hI (by positivity)
    rw [hYt0] at hh
    simp only [hf] at hh ⊢
    linarith
  have hMb : M ≤ 2 * C * Y 1 := by
    have : M ≤ C * Y 1 + 3 / 100 * M := by
      have h2 : M * f t0 ≤ (C * Y 1 + 3 / 100 * M) * f t0 := by nlinarith
      exact le_of_mul_le_mul_right h2 ft0
    nlinarith
  have hTT := hYM T ⟨hT, le_rfl⟩
  have fT := fpos T hT
  calc Y T ≤ M * f T := hTT
    _ ≤ 2 * C * Y 1 * f T := mul_le_mul_of_nonneg_right hMb fT.le
    _ = 2 * C * ((α ^ 2 + Real.exp (-T)) / T ^ 2) * Y 1 := by simp only [hf]; ring

end OMA.W298

theorem OMA.solution : type_of% @OMA.S_mo_379101.main := OMA.W298.aux
