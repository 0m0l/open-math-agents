import OMAStatements.S_mo_376689
import Mathlib

namespace OMA_H_S
open MeasureTheory Set OMA.S_mo_376689

lemma int_const (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∃ z : ℤ, f t = z) : f 1 = f 0 := by
  by_contra h
  obtain ⟨a, ha⟩ := hz 0 (by simp)
  obtain ⟨b, hb⟩ := hz 1 (by simp)
  have hab : a ≠ b := by
    rintro rfl; exact h (by rw [ha, hb])
  have key : ∃ y : ℝ, y ∈ uIcc (f 0) (f 1) ∧ ∀ z : ℤ, y ≠ z := by
    have half : ∀ (n z : ℤ), (n:ℝ) + 1/2 ≠ z := by
      intro n z e
      have : (2*n+1 : ℝ) = 2*z := by linarith
      have : (2*n+1 : ℤ) = 2*z := by exact_mod_cast this
      omega
    rcases lt_or_gt_of_ne hab with hl | hl
    · refine ⟨a + 1/2, ?_, half a⟩
      have : (a:ℝ) + 1 ≤ b := by exact_mod_cast hl
      rw [ha, hb, mem_uIcc]; left; constructor <;> linarith
    · refine ⟨b + 1/2, ?_, half b⟩
      have : (b:ℝ) + 1 ≤ a := by exact_mod_cast hl
      rw [ha, hb, mem_uIcc]; right; constructor <;> linarith
  obtain ⟨y, hy, hn⟩ := key
  have hf' : ContinuousOn f (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  obtain ⟨t, ht, e⟩ := intermediate_value_uIcc hf' hy
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨z, hz'⟩ := hz t ht
  exact hn z (by rw [← e, hz'])

lemma basis_int (i : Fin 2) : ∃ k : ℤ × ℤ, basisVec i = ((k.1:ℝ), (k.2:ℝ)) := by
  unfold basisVec
  split
  · exact ⟨(1,0), by simp⟩
  · exact ⟨(0,1), by simp⟩

lemma coord_int (j : Fin 2) (m : ℤ × ℤ) : ∃ z : ℤ, coord j ((m.1:ℝ), (m.2:ℝ)) = z := by
  unfold coord; split
  · exact ⟨m.1, rfl⟩
  · exact ⟨m.2, rfl⟩

noncomputable def cl (j : Fin 2) : ℝ × ℝ →L[ℝ] ℝ :=
  if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

lemma cl_eq (j : Fin 2) (p : ℝ × ℝ) : cl j p = coord j p := by
  unfold cl coord; split <;> rfl

lemma shift (u : ℝ × ℝ → ℝ × ℝ) (hu : IsTorusLift u) (i : Fin 2) (x : ℝ × ℝ) :
    u (x + basisVec i) - u x = u (basisVec i) - u 0 := by
  obtain ⟨k, hk⟩ := basis_int i
  have hc : Continuous fun y => u (y + basisVec i) - u y :=
    (hu.1.comp (continuous_id.add continuous_const)).sub hu.1
  have main : ∀ j : Fin 2, coord j (u (x + basisVec i) - u x) = coord j (u (basisVec i) - u 0) := by
    intro j
    have := int_const (fun t : ℝ => cl j (u (t • x + basisVec i) - u (t • x)))
      (((cl j).continuous.comp (hc.comp (continuous_id.smul continuous_const))).continuousOn)
      (by
        intro t _
        obtain ⟨m, hm⟩ := hu.2 (t • x) k
        rw [← hk] at hm
        simp only [hm, add_sub_cancel_left, cl_eq]
        exact coord_int j m)
    simpa [cl_eq] using this
  have h0 := main 0
  have h1 := main 1
  simp [coord] at h0 h1
  exact Prod.ext h0 h1

lemma partial_int (u : ℝ × ℝ → ℝ × ℝ) (hu : ContDiff ℝ 1 u) (hl : IsTorusLift u) (i j : Fin 2) :
    ∫ x in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, partialDeriv u i j x
      = coord j (u (basisVec i) - u 0) := by
  have hc : Continuous fun x => partialDeriv u i j x := by
    have : Continuous fun x => cl j (fderiv ℝ u x (basisVec i)) :=
      (cl j).continuous.comp ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    simpa only [cl_eq, partialDeriv] using this
  have hint : IntegrableOn (fun x => partialDeriv u i j x) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have line : ∀ (p : ℝ × ℝ), ∫ s in Icc (0:ℝ) 1, partialDeriv u i j (p + s • basisVec i)
      = coord j (u (basisVec i) - u 0) := by
    intro p
    have hd : ∀ s : ℝ, HasDerivAt (fun s => cl j (u (p + s • basisVec i)))
        (partialDeriv u i j (p + s • basisVec i)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => p + s • basisVec i) (basisVec i) s := by
        simpa using ((hasDerivAt_id s).smul_const (basisVec i)).const_add p
      have h2 := ((hu.differentiable one_ne_zero) (p + s • basisVec i)).hasFDerivAt.comp_hasDerivAt s h1
      have h3 := (cl j).hasFDerivAt.comp_hasDerivAt s h2
      rw [cl_eq] at h3
      exact h3
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        ((hc.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)]
    simp only [one_smul, zero_smul, add_zero]
    rw [← map_sub, shift u hl, cl_eq]
  unfold IntegrableOn at hint
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint ⊢
  by_cases hi : i = 0
  · rw [integral_prod_symm _ hint]
    have : ∀ t : ℝ, ∫ s in Icc (0:ℝ) 1, partialDeriv u i j (s, t)
        = coord j (u (basisVec i) - u 0) := by
      intro t
      have := line (0, t)
      simpa [basisVec, hi] using this
    simp [this]
  · rw [integral_prod _ hint]
    have : ∀ t : ℝ, ∫ s in Icc (0:ℝ) 1, partialDeriv u i j (t, s)
        = coord j (u (basisVec i) - u 0) := by
      intro t
      have := line (t, 0)
      simpa [basisVec, hi] using this
    simp [this]

lemma value (u : ℝ × ℝ → ℝ × ℝ) (hu : ContDiff ℝ 1 u) (hl : IsTorusLift u) (i j : Fin 2) :
    strainIntegral u i j = coord j (u (basisVec i) - u 0) + coord i (u (basisVec j) - u 0) := by
  have h : ∀ i j : Fin 2, IntegrableOn (fun x => partialDeriv u i j x)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    intro i j
    have : Continuous fun x => cl j (fderiv ℝ u x (basisVec i)) :=
      (cl j).continuous.comp ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hc : Continuous fun x => partialDeriv u i j x := by
      simpa only [cl_eq, partialDeriv] using this
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold strainIntegral strain
  rw [integral_add (h i j) (h j i), partial_int u hu hl, partial_int u hu hl]

end OMA_H_S

open MeasureTheory Set OMA.S_mo_376689 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_376689.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv H hH hlift h0 ⟨c, h1⟩ i j
    have lu : IsTorusLift u := h0 ▸ hlift 0 (by simp)
    have lv : IsTorusLift v := by
      refine ⟨hv.continuous, fun x k => ?_⟩
      obtain ⟨m, hm⟩ := (hlift 1 (by simp)).2 x k
      rw [h1, h1] at hm
      exact ⟨m, add_right_cancel (hm.trans (add_right_comm _ _ _))⟩
    have key : ∀ i j : Fin 2, coord j (u (basisVec i) - u 0) = coord j (v (basisVec i) - v 0) := by
      intro i j
      have hc : ∀ p : ℝ × ℝ, ContinuousOn (fun t => H t p) (Icc 0 1) := by
        intro p
        exact hH.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨ht, mem_univ _⟩)
      have := int_const (fun t => cl j (H t (basisVec i) - H t 0))
        ((cl j).continuous.comp_continuousOn ((hc _).sub (hc _)))
        (by
          intro t ht
          obtain ⟨k, hk⟩ := basis_int i
          obtain ⟨m, hm⟩ := (hlift t ht).2 0 k
          rw [← hk, zero_add] at hm
          simp only [hm, add_sub_cancel_left, cl_eq]
          exact coord_int j m)
      simp only [h0, h1, add_sub_add_right_eq_sub, cl_eq] at this
      exact this.symm
    rw [value u hu lu, value v hv lv, key, key j i]
  · intro u hu hl i j
    refine ⟨value u hu hl i j, ?_⟩
    have : ∀ i j : Fin 2, ∃ z : ℤ, coord j (u (basisVec i) - u 0) = z := by
      intro i j
      obtain ⟨k, hk⟩ := basis_int i
      obtain ⟨m, hm⟩ := hl.2 0 k
      rw [← hk, zero_add] at hm
      rw [hm, add_sub_cancel_left]
      exact coord_int j m
    obtain ⟨a, ha⟩ := this i j
    obtain ⟨b, hb⟩ := this j i
    exact ⟨a + b, by rw [value u hu hl, ha, hb]; push_cast; rfl⟩
  · intro m
    have hl : IsTorusLift (fun x => (m : ℝ) • x) := by
      refine ⟨continuous_const_smul _, fun x k => ⟨(m * k.1, m * k.2), ?_⟩⟩
      simp [smul_add]
    refine ⟨hl, ?_⟩
    rw [value _ (contDiff_const_smul _) hl]
    simp [coord, basisVec]
    ring
