import OMAStatements.S_mo_182129
import Mathlib

namespace OMA.Aux182129

open Filter Topology

noncomputable def g (q : Fin 2 → ℝ) : ℝ := q 0 ^ 3 / (q 0 ^ 2 + q 1 ^ 2)

lemma analytic_core (φ0 φ1 : ℝ → ℝ) (t0 : ℝ) (h0 : AnalyticAt ℝ φ0 t0) (h1 : AnalyticAt ℝ φ1 t0) :
    AnalyticAt ℝ (fun t => φ0 t ^ 3 / (φ0 t ^ 2 + φ1 t ^ 2)) t0 := by
  by_cases hne : φ0 t0 ^ 2 + φ1 t0 ^ 2 = 0
  swap
  · exact (h0.pow 3).div ((h0.pow 2).add (h1.pow 2)) hne
  have hz0 : φ0 t0 = 0 := by nlinarith [sq_nonneg (φ0 t0), sq_nonneg (φ1 t0)]
  by_cases e0 : ∀ᶠ t in 𝓝 t0, φ0 t = 0
  · have hev : (fun t => φ0 t ^ 3 / (φ0 t ^ 2 + φ1 t ^ 2)) =ᶠ[𝓝 t0] fun _ => (0 : ℝ) := by
      filter_upwards [e0] with t ht
      simp [ht]
    exact analyticAt_const.congr hev.symm
  obtain ⟨p, u, hu, hu0, hφ0⟩ := (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff h0).mpr e0
  have hp : 1 ≤ p := by
    by_contra hp
    have hp0 : p = 0 := by omega
    subst hp0
    have h2 := hφ0.self_of_nhds
    simp only [pow_zero, one_smul] at h2
    exact hu0 (h2.symm.trans hz0)
  by_cases e1 : ∀ᶠ t in 𝓝 t0, φ1 t = 0
  · have hev : (fun t => φ0 t ^ 3 / (φ0 t ^ 2 + φ1 t ^ 2)) =ᶠ[𝓝 t0] φ0 := by
      filter_upwards [e1] with t ht
      by_cases hc : φ0 t = 0
      · simp [hc]
      · rw [ht, zero_pow two_ne_zero, add_zero, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
    exact h0.congr hev.symm
  obtain ⟨q, w, hw, hw0, hφ1⟩ := (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff h1).mpr e1
  obtain ⟨r, hrp, hrq, hr⟩ : ∃ r : ℕ, r ≤ p ∧ r ≤ q ∧ (r = p ∨ r = q) := by
    rcases le_total p q with hpq | hpq
    · exact ⟨p, le_rfl, hpq, Or.inl rfl⟩
    · exact ⟨q, hpq, le_rfl, Or.inr rfl⟩
  have hs : AnalyticAt ℝ (fun t : ℝ => t - t0) t0 := analyticAt_id.sub analyticAt_const
  have hD : AnalyticAt ℝ (fun t : ℝ => (t - t0) ^ (2 * (p - r)) * u t ^ 2 +
      (t - t0) ^ (2 * (q - r)) * w t ^ 2) t0 :=
    ((hs.pow _).mul (hu.pow 2)).add ((hs.pow _).mul (hw.pow 2))
  have hD0 : (t0 - t0) ^ (2 * (p - r)) * u t0 ^ 2 + (t0 - t0) ^ (2 * (q - r)) * w t0 ^ 2 ≠ 0 := by
    have hu2 : 0 < u t0 ^ 2 := by positivity
    have hw2 : 0 < w t0 ^ 2 := by positivity
    have ha : (0 : ℝ) ≤ (t0 - t0) ^ (2 * (p - r)) * u t0 ^ 2 := by
      rw [sub_self]; positivity
    have hb : (0 : ℝ) ≤ (t0 - t0) ^ (2 * (q - r)) * w t0 ^ 2 := by
      rw [sub_self]; positivity
    rcases hr with hr | hr
    · have h3 : (t0 - t0) ^ (2 * (p - r)) * u t0 ^ 2 = u t0 ^ 2 := by
        rw [hr]; simp
      rw [h3] at ha ⊢
      linarith
    · have h3 : (t0 - t0) ^ (2 * (q - r)) * w t0 ^ 2 = w t0 ^ 2 := by
        rw [hr]; simp
      rw [h3] at hb ⊢
      linarith
  have hDev := hD.continuousAt.eventually_ne hD0
  have key : (fun t => φ0 t ^ 3 / (φ0 t ^ 2 + φ1 t ^ 2)) =ᶠ[𝓝 t0]
      fun t => (t - t0) ^ (3 * p - 2 * r) * u t ^ 3 /
        ((t - t0) ^ (2 * (p - r)) * u t ^ 2 + (t - t0) ^ (2 * (q - r)) * w t ^ 2) := by
    filter_upwards [hφ0, hφ1, hDev] with t ht0 ht1 htD
    rw [ht0, ht1]
    simp only [smul_eq_mul]
    by_cases hst : t - t0 = 0
    · have h3 : 3 * p - 2 * r ≠ 0 := by omega
      have h4 : p ≠ 0 := by omega
      simp [hst, zero_pow h3, zero_pow h4]
    · have a1 : (t - t0) ^ (2 * p) = (t - t0) ^ (2 * r) * (t - t0) ^ (2 * (p - r)) := by
        rw [← pow_add]; congr 1; omega
      have a2 : (t - t0) ^ (2 * q) = (t - t0) ^ (2 * r) * (t - t0) ^ (2 * (q - r)) := by
        rw [← pow_add]; congr 1; omega
      have a3 : (t - t0) ^ (3 * p) = (t - t0) ^ (2 * r) * (t - t0) ^ (3 * p - 2 * r) := by
        rw [← pow_add]; congr 1; omega
      have e1 : ((t - t0) ^ p * u t) ^ 2 + ((t - t0) ^ q * w t) ^ 2 =
          (t - t0) ^ (2 * r) * ((t - t0) ^ (2 * (p - r)) * u t ^ 2 +
            (t - t0) ^ (2 * (q - r)) * w t ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm p 2, mul_comm q 2, a1, a2]
        ring
      have e2 : ((t - t0) ^ p * u t) ^ 3 =
          (t - t0) ^ (2 * r) * ((t - t0) ^ (3 * p - 2 * r) * u t ^ 3) := by
        rw [mul_pow, ← pow_mul, mul_comm p 3, a3]
        ring
      rw [e1, e2]
      have hpow : (t - t0) ^ (2 * r) ≠ 0 := pow_ne_zero _ hst
      field_simp
  exact (((hs.pow _).mul (hu.pow 3)).div hD hD0).congr key.symm

lemma arc (U : Set (Fin 1 → ℝ)) (hU : IsOpen U) (f : (Fin 1 → ℝ) → (Fin 2 → ℝ))
    (hf : ContDiffOn ℝ ⊤ f U) : ContDiffOn ℝ ⊤ (fun p => g (f p)) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hfa : AnalyticAt ℝ f p := (hf.contDiffAt (hU.mem_nhds hp)).analyticAt
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have hes : AnalyticAt ℝ (fun t : ℝ => f (e.symm t)) (e p) := by
    have h1 : AnalyticAt ℝ f (e.symm (e p)) := by rw [e.symm_apply_apply]; exact hfa
    exact h1.comp ((e.symm : ℝ →L[ℝ] (Fin 1 → ℝ)).analyticAt (e p))
  have h0 : AnalyticAt ℝ (fun t : ℝ => f (e.symm t) 0) (e p) :=
    ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt _).comp hes
  have h1 : AnalyticAt ℝ (fun t : ℝ => f (e.symm t) 1) (e p) :=
    ((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt _).comp hes
  have hc := analytic_core _ _ (e p) h0 h1
  have hcomp := hc.comp ((e : (Fin 1 → ℝ) →L[ℝ] ℝ).analyticAt p)
  have heq : (fun p' => g (f p')) =
      (fun t => f (e.symm t) 0 ^ 3 / (f (e.symm t) 0 ^ 2 + f (e.symm t) 1 ^ 2)) ∘ e := by
    funext p'
    simp [g]
  rw [heq]
  exact hcomp.contDiffAt

lemma not_diff : ¬ DifferentiableAt ℝ g 0 := by
  intro hg
  have hL := hg.hasFDerivAt
  have line : ∀ v : Fin 2 → ℝ, HasDerivAt (fun t : ℝ => g (t • v)) (fderiv ℝ g 0 v) 0 := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hL' : HasFDerivAt g (fderiv ℝ g 0) ((fun t : ℝ => t • v) 0) := by
      simpa using hL
    exact hL'.comp_hasDerivAt (0 : ℝ) h1
  have l0 := line ![1, 0]
  have l1 := line ![0, 1]
  have l2 := line ![1, 1]
  have f0 : (fun t : ℝ => g (t • ![1, 0])) = fun t => t := by
    funext t
    by_cases ht : t = 0
    · simp [g, ht]
    · simp [g]
      field_simp
  have f1 : (fun t : ℝ => g (t • ![0, 1])) = fun _ => (0 : ℝ) := by
    funext t
    simp [g]
  have f2 : (fun t : ℝ => g (t • ![1, 1])) = fun t => t / 2 := by
    funext t
    by_cases ht : t = 0
    · simp [g, ht]
    · simp [g]
      field_simp
      ring
  rw [f0] at l0
  rw [f1] at l1
  rw [f2] at l2
  have v0 : fderiv ℝ g 0 ![1, 0] = 1 := l0.unique (hasDerivAt_id (0 : ℝ))
  have v1 : fderiv ℝ g 0 ![0, 1] = 0 := l1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have v2 : fderiv ℝ g 0 ![1, 1] = 1 / 2 := by
    have h3 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
    exact l2.unique h3
  have hsum : (![1, 1] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hsum, map_add, v0, v1] at v2
  norm_num at v2

noncomputable def T2 : ((Fin 2 → ℝ) →L[ℝ] ℝ) ≃ₗᵢ[ℝ]
    ContinuousAlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 1) :=
  ContinuousAlternatingMap.ofSubsingletonLIE 0

noncomputable def T1 : ((Fin 1 → ℝ) →L[ℝ] ℝ) ≃ₗᵢ[ℝ]
    ContinuousAlternatingMap ℝ (Fin 1 → ℝ) ℝ (Fin 1) :=
  ContinuousAlternatingMap.ofSubsingletonLIE 0

noncomputable def om (q : Fin 2 → ℝ) : ContinuousAlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 1) :=
  g q • T2 (ContinuousLinearMap.proj 0)

lemma om_apply (q : Fin 2 → ℝ) (v : Fin 1 → Fin 2 → ℝ) : om q v = g q * v 0 0 := by
  simp [om, T2]

lemma T1_apply (A : (Fin 1 → ℝ) →L[ℝ] ℝ) (v : Fin 1 → Fin 1 → ℝ) : T1 A v = A (v 0) := by
  simp [T1]

end OMA.Aux182129

open OMA.Aux182129 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182129.main) := by
  intro h
  have H := h 2 1 le_rfl Set.univ isOpen_univ om ?_
  · have hd : DifferentiableAt ℝ om 0 :=
      (H.contDiffAt Filter.univ_mem).differentiableAt (by simp)
    have hg : DifferentiableAt ℝ g 0 := by
      have h2 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ =>
          (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℝ
            (fun _ : Fin 1 => (fun _ : Fin 2 => (1 : ℝ)))) (om q)) 0 :=
        (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℝ
          (fun _ : Fin 1 => (fun _ : Fin 2 => (1 : ℝ)))).differentiableAt.comp
          (0 : Fin 2 → ℝ) hd
      have heq2 : (fun q : Fin 2 → ℝ =>
          (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℝ
            (fun _ : Fin 1 => (fun _ : Fin 2 => (1 : ℝ)))) (om q)) = g := by
        funext q
        rw [ContinuousAlternatingMap.apply_apply, om_apply]
        simp
      rw [heq2] at h2
      exact h2
    exact not_diff hg
  · intro m hm U hU f hf _
    interval_cases m
    · refine (contDiffOn_const (c := (om (f 0)).compContinuousLinearMap
        (fderivWithin ℝ f U 0))).congr ?_
      intro p _
      rw [Subsingleton.elim p 0]
    · have hgf := arc U hU f hf
      have hdf : ContDiffOn ℝ ⊤ (fderivWithin ℝ f U) U :=
        hf.fderivWithin hU.uniqueDiffOn le_top
      have heq : (fun p => (om (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) =
          fun p => g (f p) • T1
            ((ContinuousLinearMap.compL ℝ (Fin 1 → ℝ) (Fin 2 → ℝ) ℝ (ContinuousLinearMap.proj 0))
              (fderivWithin ℝ f U p)) := by
        funext p
        ext v
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, om_apply]
        simp [T1_apply]
      rw [heq]
      refine hgf.smul ?_
      exact T1.contDiff.comp_contDiffOn
        ((ContinuousLinearMap.compL ℝ (Fin 1 → ℝ) (Fin 2 → ℝ) ℝ
          (ContinuousLinearMap.proj 0)).contDiff.comp_contDiffOn hdf)
