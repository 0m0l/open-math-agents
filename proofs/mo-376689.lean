import OMAStatements.S_mo_376689
import Mathlib

namespace OMA_Helpers
open MeasureTheory Set OMA.S_mo_376689

lemma int_const (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∃ z : ℤ, f t = z) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = f 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hp := (isPreconnected_Icc.image f hf).ordConnected
  have key : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ¬ f a < f b := by
    intro a ha b hb hab
    obtain ⟨p, hp'⟩ := hz a ha
    obtain ⟨q, hq⟩ := hz b hb
    have h1 : p + 1 ≤ q := by
      have : (p:ℝ) < q := by rw [← hp', ← hq]; exact hab
      exact_mod_cast this
    have h2 : (p:ℝ) + 1 ≤ q := by exact_mod_cast h1
    obtain ⟨c, hc, hc'⟩ := hp.out (mem_image_of_mem f ha) (mem_image_of_mem f hb)
      (show f a + 1/2 ∈ Icc (f a) (f b) from ⟨by linarith, by linarith⟩)
    obtain ⟨r, hr⟩ := hz c hc
    have h3 : (2 * r : ℝ) = 2 * p + 1 := by linarith
    have h4 : 2 * r = 2 * p + 1 := by exact_mod_cast h3
    omega
  exact le_antisymm (not_lt.1 (key 0 h0 t ht)) (not_lt.1 (key t ht 0 h0))

noncomputable def coordL (j : Fin 2) : ℝ × ℝ →L[ℝ] ℝ :=
  if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

lemma coord_eq (j : Fin 2) (p : ℝ × ℝ) : coord j p = coordL j p := by
  fin_cases j <;> simp [coord, coordL]

lemma coord_int (j : Fin 2) (m : ℤ × ℤ) : ∃ z : ℤ, coord j ((m.1:ℝ), (m.2:ℝ)) = z := by
  fin_cases j
  · exact ⟨m.1, by simp [coord]⟩
  · exact ⟨m.2, by simp [coord]⟩

lemma lift_int {u : ℝ × ℝ → ℝ × ℝ} (h : IsTorusLift u) (i j : Fin 2) (x : ℝ × ℝ) :
    ∃ z : ℤ, coord j (u (x + basisVec i) - u x) = z := by
  have : ∃ k : ℤ × ℤ, basisVec i = ((k.1:ℝ), (k.2:ℝ)) := by
    fin_cases i
    · exact ⟨(1, 0), by simp [basisVec]⟩
    · exact ⟨(0, 1), by simp [basisVec]⟩
  obtain ⟨k, hk⟩ := this
  obtain ⟨m, hm⟩ := h.2 x k
  rw [hk, hm, add_sub_cancel_left]
  exact coord_int j m

lemma cont_pd {u : ℝ × ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 u) (i j : Fin 2) :
    Continuous (partialDeriv u i j) := by
  have : partialDeriv u i j = fun x => coordL j (fderiv ℝ u x (basisVec i)) := by
    funext x; exact coord_eq _ _
  rw [this]
  exact (coordL j).continuous.comp ((h.continuous_fderiv (by norm_num)).clm_apply continuous_const)

lemma line_int {u : ℝ × ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 u) (i j : Fin 2) (x : ℝ × ℝ) :
    ∫ s in Icc (0:ℝ) 1, partialDeriv u i j (x + s • basisVec i)
      = coord j (u (x + basisVec i) - u x) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => coordL j (u (x + s • basisVec i)))]
  · simp [coord_eq]
  · intro s _
    have h1 : HasDerivAt (fun s : ℝ => x + s • basisVec i) (basisVec i) s := by
      simpa using ((hasDerivAt_id s).smul_const (basisVec i)).const_add x
    have h2 := ((h.differentiable (by norm_num)) (x + s • basisVec i)).hasFDerivAt
    have h3 := (coordL j).hasFDerivAt.comp_hasDerivAt s (h2.comp_hasDerivAt s h1)
    rw [partialDeriv, coord_eq]
    exact h3
  · exact ((cont_pd h i j).comp (by fun_prop)).intervalIntegrable _ _

lemma pd_int {u : ℝ × ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 u) (hl : IsTorusLift u) (i j : Fin 2) :
    ∫ x in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, partialDeriv u i j x
      = coord j (u (basisVec i) - u 0) := by
  have aux : ∀ w : ℝ × ℝ, ∫ t in Icc (0:ℝ) 1, coord j (u (t • w + basisVec i) - u (t • w))
      = coord j (u (basisVec i) - u 0) := by
    intro w
    have hc : Continuous fun t : ℝ => coord j (u (t • w + basisVec i) - u (t • w)) := by
      simp only [coord_eq]
      have := h.continuous
      fun_prop
    rw [setIntegral_congr_fun measurableSet_Icc
      (g := fun _ => coord j (u (basisVec i) - u 0))]
    · simp
    · intro t ht
      have := int_const _ hc.continuousOn (fun t _ => lift_int hl i j (t • w)) t ht
      simpa using this
  have hint : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      IntegrableOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) := fun f hf =>
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hp := cont_pd h i j
  rw [Measure.volume_eq_prod]
  fin_cases i
  · rw [← setIntegral_prod_swap]
    refine (setIntegral_prod _ (hint _ (hp.comp continuous_swap))).trans ?_
    rw [← aux (0, 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := line_int h 0 j (t • (0, 1))
    simpa [basisVec] using this
  · rw [setIntegral_prod _ (hint _ hp), ← aux (1, 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := line_int h 1 j (t • (1, 0))
    simpa [basisVec] using this

lemma value {u : ℝ × ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 u) (hl : IsTorusLift u) (i j : Fin 2) :
    strainIntegral u i j = coord j (u (basisVec i) - u 0) + coord i (u (basisVec j) - u 0) := by
  have hint : ∀ i j, IntegrableOn (partialDeriv u i j) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := fun i j =>
    (cont_pd h i j).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← pd_int h hl i j, ← pd_int h hl j i, ← integral_add (hint i j) (hint j i)]
  rfl

end OMA_Helpers

open MeasureTheory Set OMA.S_mo_376689 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_376689.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv H hH hl h0 ⟨c, hc⟩ i j
    have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have hlu : IsTorusLift u := h0 ▸ hl 0 m0
    have hlv : IsTorusLift v := by
      refine ⟨hv.continuous, fun x k => ?_⟩
      obtain ⟨m, hm⟩ := (hl 1 m1).2 x k
      refine ⟨m, ?_⟩
      rw [hc, hc, add_right_comm] at hm
      exact add_right_cancel hm
    have key : ∀ i j : Fin 2, coord j (u (basisVec i) - u 0) = coord j (v (basisVec i) - v 0) := by
      intro i j
      have hs : ∀ p : ℝ × ℝ, ContinuousOn (fun t => H t p) (Icc 0 1) := fun p =>
        hH.comp (f := fun t : ℝ => (t, p)) (by fun_prop) (fun t ht => ⟨ht, mem_univ _⟩)
      have := int_const (fun t => coord j (H t (basisVec i) - H t 0))
        (by simp only [coord_eq]
            exact (coordL j).continuous.comp_continuousOn ((hs _).sub (hs _)))
        (fun t ht => by simpa using lift_int (hl t ht) i j 0) 1 m1
      simp only [hc, h0, add_sub_add_right_eq_sub] at this
      exact this.symm
    rw [value hu hlu, value hv hlv, key i j, key j i]
  · intro u hu hl i j
    refine ⟨value hu hl i j, ?_⟩
    obtain ⟨a, ha⟩ := lift_int hl i j 0
    obtain ⟨b, hb⟩ := lift_int hl j i 0
    rw [zero_add] at ha hb
    exact ⟨a + b, by rw [value hu hl, ha, hb]; push_cast; rfl⟩
  · intro m
    have hl : IsTorusLift (fun x => (m : ℝ) • x) := by
      refine ⟨by fun_prop, fun x k => ⟨(m * k.1, m * k.2), ?_⟩⟩
      ext <;> simp [mul_add]
    refine ⟨hl, ?_⟩
    rw [value (by fun_prop) hl]
    simp [coord, basisVec]
    ring
