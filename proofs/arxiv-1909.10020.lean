/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @AkiRA-COM-FP (upstream commit 312e4f6e24ce4b788e0f05bc82a531d118d2e7fc).
Proof from @xor2k (PR #167309, commit c7cfe6d6cac14e7971eac67388d25f5b54a77dd3).
Source: https://github.com/xor2k/open-math-agents/blob/c7cfe6d6cac14e7971eac67388d25f5b54a77dd3/proofs/arxiv-1909.10020.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_1909_10020

open Filter Set Metric Real intervalIntegral
open MeasureTheory (volume)
open scoped Topology NNReal

namespace OMA.CriticalLoss

open OMA.S_arxiv_1909_10020

noncomputable section

/- The global linear Cauchy problem via radial truncation and Grönwall, from mo-199158. -/
section Retraction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar factor of the radial retraction onto the closed ball of radius `R`. -/
private def sc (R : ℝ) (x : E) : ℝ := if ‖x‖ ≤ R then 1 else R / ‖x‖

/-- The radial retraction onto the closed ball of radius `R`. -/
private def retr (R : ℝ) (x : E) : E := sc R x • x

omit [NormedSpace ℝ E] in
private lemma sc_nonneg {R : ℝ} (hR : 0 ≤ R) (x : E) : 0 ≤ sc R x := by
  unfold sc; split_ifs <;> positivity

omit [NormedSpace ℝ E] in
private lemma sc_le_one {R : ℝ} (hR : 0 ≤ R) (x : E) : sc R x ≤ 1 := by
  unfold sc; split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    rw [div_le_one (by linarith)]; exact h.le

omit [NormedSpace ℝ E] in
private lemma sc_mul_norm_le {R : ℝ} (hR : 0 ≤ R) (x : E) : sc R x * ‖x‖ ≤ R := by
  unfold sc; split_ifs with h
  · simpa using h
  · rw [not_le] at h
    rw [div_mul_cancel₀ _ (by linarith)]

private lemma retr_of_le {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : retr R x = x := by
  simp [retr, sc, h]

private lemma norm_retr_le {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖retr R x‖ ≤ ‖x‖ ∧ ‖retr R x‖ ≤ R := by
  have h0 := sc_nonneg hR x
  have h1 := sc_le_one hR x
  have h2 := sc_mul_norm_le hR x
  rw [retr, norm_smul, Real.norm_of_nonneg h0]
  refine ⟨?_, h2⟩
  have := norm_nonneg x
  nlinarith

omit [NormedSpace ℝ E] in
private lemma key_ineq {R : ℝ} (hR : 0 < R) {x y : E} (hxy : ‖y‖ ≤ ‖x‖) :
    |sc R x - sc R y| * ‖y‖ ≤ ‖x‖ - ‖y‖ := by
  have hy0 := norm_nonneg y
  unfold sc
  by_cases hx : ‖x‖ ≤ R
  · have hy : ‖y‖ ≤ R := hxy.trans hx
    simp [hx, hy]; linarith
  · rw [not_le] at hx
    have hxpos : 0 < ‖x‖ := by linarith
    by_cases hy : ‖y‖ ≤ R
    · simp only [hx.not_ge, hy, if_false, if_true]
      have h1 : R / ‖x‖ ≤ 1 := by rw [div_le_one hxpos]; exact hx.le
      have h2 : 0 ≤ R / ‖x‖ := by positivity
      rw [abs_of_nonpos (by linarith)]
      have : (1 - R / ‖x‖) * ‖y‖ ≤ (1 - R / ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_left hxy (by linarith)
      have h3 : (1 - R / ‖x‖) * ‖x‖ = ‖x‖ - R := by field_simp
      nlinarith
    · rw [not_le] at hy
      simp only [hx.not_ge, hy.not_ge, if_false]
      have hypos : 0 < ‖y‖ := by linarith
      have h4 : R / ‖x‖ - R / ‖y‖ = - (R * (‖x‖ - ‖y‖) / (‖x‖ * ‖y‖)) := by
        field_simp; ring
      have h5 : 0 ≤ R * (‖x‖ - ‖y‖) / (‖x‖ * ‖y‖) := by
        apply div_nonneg _ (by positivity); nlinarith
      rw [h4, abs_neg, abs_of_nonneg h5]
      have h6 : R * (‖x‖ - ‖y‖) / (‖x‖ * ‖y‖) * ‖y‖ = R * (‖x‖ - ‖y‖) / ‖x‖ := by
        field_simp
      rw [h6, div_le_iff₀ hxpos]
      nlinarith

private lemma retr_dist_le {R : ℝ} (hR : 0 < R) {x y : E} (hxy : ‖y‖ ≤ ‖x‖) :
    dist (retr R x) (retr R y) ≤ 2 * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have e : retr R x - retr R y = sc R x • (x - y) + (sc R x - sc R y) • y := by
    simp only [retr, smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sc_nonneg hR.le x), Real.norm_eq_abs]
  have h1 := sc_le_one hR.le x
  have h0 := sc_nonneg hR.le x
  have h2 := key_ineq hR hxy
  have h3 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  have h4 : sc R x * ‖x - y‖ ≤ ‖x - y‖ := by
    have := norm_nonneg (x - y); nlinarith
  linarith

private lemma retr_lipschitz {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (retr R : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_total ‖y‖ ‖x‖ with h | h
  · simpa using retr_dist_le hR h
  · rw [dist_comm, dist_comm x]; simpa using retr_dist_le hR h

end Retraction

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma local_sol (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (x₀ : E) (T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → E, y 0 = x₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt y (A t (y t)) (Icc (-T) T) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  set M : ℝ≥0 := C.toNNReal with hMdef
  have hM : ∀ t ∈ Icc (-T) T, ‖A t‖ ≤ M := fun t ht =>
    (hC t ht).trans (Real.le_coe_toNNReal C)
  set R : ℝ≥0 := ⟨‖x₀‖ * Real.exp (M * T) + 1, add_nonneg (by positivity) zero_le_one⟩ with hRdef
  have hRpos : (0 : ℝ) < R := by
    show (0 : ℝ) < ‖x₀‖ * Real.exp (M * T) + 1
    exact add_pos_of_nonneg_of_pos (by positivity) one_pos
  set Tn : ℝ≥0 := T.toNNReal with hTn
  have hTn' : (Tn : ℝ) = T := Real.coe_toNNReal T hT.le
  let f : ℝ → E → E := fun t x => A t (retr (R : ℝ) x)
  have t0mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hPL : IsPicardLindelof f (⟨0, t0mem⟩ : Icc (-T) T) x₀ (M * R * Tn) 0 (M * R) (M * 2) := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
    · have hl : LipschitzWith (M * 2) (fun x => A t (retr (R : ℝ) x)) := by
        have h1 : LipschitzWith M (A t) := (A t).lipschitz.weaken (by
          rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hM t ht)
        exact h1.comp (retr_lipschitz hRpos)
      exact hl.lipschitzOnWith
    · exact (hA.clm_apply continuous_const).continuousOn
    · have h1 := (A t).le_opNorm (retr (R : ℝ) x)
      have h2 := (norm_retr_le hRpos.le x).2
      have h3 := hM t ht
      calc ‖f t x‖ ≤ ‖A t‖ * ‖retr (R : ℝ) x‖ := h1
        _ ≤ M * R := mul_le_mul h3 h2 (norm_nonneg _) (NNReal.coe_nonneg _)
        _ = ((M * R : ℝ≥0) : ℝ) := by simp
    · simp only [NNReal.coe_mul, NNReal.coe_zero, sub_zero, hTn']
      simp
  obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  simp only at hy0
  have hbound : ∀ t ∈ Icc (-T) T, ‖f t (y t)‖ ≤ M * ‖y t‖ := by
    intro t ht
    calc ‖f t (y t)‖ ≤ ‖A t‖ * ‖retr (R : ℝ) (y t)‖ := (A t).le_opNorm _
      _ ≤ M * ‖y t‖ := mul_le_mul (hM t ht) (norm_retr_le hRpos.le _).1 (norm_nonneg _)
          (NNReal.coe_nonneg _)
  -- forward Gronwall
  have hfwd : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ ‖x₀‖ * Real.exp (M * t) := by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (f' := fun t => f t (y t))
      (δ := ‖x₀‖) (K := M) (ε := 0) (a := 0) (b := T)
      (fun t ht => (hy t ⟨by linarith [ht.1], ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => (hy t ⟨by linarith [ht.1], ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], ht.2⟩))
      (by rw [hy0])
      (fun t ht => by
        have := hbound t ⟨by linarith [ht.1], ht.2.le⟩
        linarith)
    intro t ht
    have h := this t ht
    rwa [gronwallBound_ε0, sub_zero] at h
  -- backward Gronwall
  have hbwd : ∀ s ∈ Icc 0 T, ‖y (-s)‖ ≤ ‖x₀‖ * Real.exp (M * s) := by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => y (-s))
      (f' := fun s => (-1 : ℝ) • f (-s) (y (-s)))
      (δ := ‖x₀‖) (K := M) (ε := 0) (a := 0) (b := T)
      (fun s hs => by
        have hc : ContinuousOn y (Icc (-T) T) := fun t ht => (hy t ht).continuousWithinAt
        refine (hc.comp continuousOn_neg ?_) s hs
        intro u hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (fun s hs => by
        have h1 : HasDerivWithinAt y (f (-s) (y (-s))) (Iic (-s)) (-s) :=
          (hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLE_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        have h2 : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Ici s) s := (hasDerivAt_neg s).hasDerivWithinAt
        have h3 := h1.scomp s h2 (fun u hu => by simp only [mem_Iic, neg_le_neg_iff]; exact hu)
        exact h3)
      (by simp [hy0])
      (fun s hs => by
        have := hbound (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [norm_smul]; simp only [norm_neg, norm_one, one_mul]
        linarith)
    intro s hs
    have h := this s hs
    rwa [gronwallBound_ε0, sub_zero] at h
  have hin : ∀ t ∈ Icc (-T) T, ‖y t‖ ≤ R := by
    intro t ht
    have hx : ‖x₀‖ * Real.exp (M * |t|) ≤ ‖x₀‖ * Real.exp (M * T) := by
      gcongr
      exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hR' : (R : ℝ) = ‖x₀‖ * Real.exp (M * T) + 1 := rfl
    rcases le_total 0 t with h | h
    · have := hfwd t ⟨h, ht.2⟩; rw [abs_of_nonneg h] at hx; linarith
    · have := hbwd (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [neg_neg] at this; rw [abs_of_nonpos h] at hx; linarith
  refine ⟨y, hy0, fun t ht => ?_⟩
  have := hy t ht
  simp only [f, retr_of_le (hin t ht)] at this
  exact this

omit [CompleteSpace E] in
private lemma agree (A : ℝ → E →L[ℝ] E) (hA : Continuous A) {y z : ℝ → E} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (h0 : y 0 = z 0)
    (hy : ∀ t ∈ Icc (-a) a, HasDerivWithinAt y (A t (y t)) (Icc (-a) a) t)
    (hz : ∀ t ∈ Icc (-b) b, HasDerivWithinAt z (A t (z t)) (Icc (-b) b) t) :
    EqOn y z (Icc (-a) a) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    hA.continuousOn
  have hL : ∀ t ∈ Icc (-a) a, LipschitzOnWith C.toNNReal (A t) univ := by
    intro t ht
    refine ((A t).lipschitz.weaken ?_).lipschitzOnWith
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC t ht).trans (Real.le_coe_toNNReal C)
  have hyc : ContinuousOn y (Icc (-a) a) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc (-b) b) := fun t ht => (hz t ht).continuousWithinAt
  have hsub : Icc (-a) a ⊆ Icc (-b) b := Icc_subset_Icc (by linarith) hab
  have hR : EqOn y z (Icc 0 a) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun t => A t) (s := fun _ => univ)
      (fun t ht => hL t ⟨by linarith [ht.1], ht.2.le⟩)
      (hyc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => (hy t ⟨by linarith [ht.1], ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], ht.2⟩))
      (fun _ _ => trivial)
      ((hzc.mono hsub).mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => (hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun _ _ => trivial) h0
  have hLft : EqOn y z (Icc (-a) 0) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := fun t => A t) (s := fun _ => univ)
      (fun t ht => hL t ⟨ht.1.le, by linarith [ht.2]⟩)
      (hyc.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht => (hy t ⟨ht.1.le, by linarith [ht.2]⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, by linarith [ht.2]⟩))
      (fun _ _ => trivial)
      ((hzc.mono hsub).mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht => (hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun _ _ => trivial) h0
  intro t ht
  rcases le_total 0 t with h | h
  · exact hR ⟨h, ht.2⟩
  · exact hLft ⟨ht.1, h⟩

private lemma global_sol (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (A t (x t)) t := by
  choose y hy0 hy using fun T : ℝ => local_sol A hA x₀ (|T| + 1) (by positivity)
  have hag : ∀ T₁ T₂ : ℝ, ∀ s, |s| ≤ |T₁| + 1 → |s| ≤ |T₂| + 1 → y T₁ s = y T₂ s := by
    intro T₁ T₂ s h1 h2
    rcases le_total (|T₁| + 1) (|T₂| + 1) with h | h
    · exact agree A hA (by positivity) h ((hy0 T₁).trans (hy0 T₂).symm) (hy T₁) (hy T₂)
        (abs_le.mp h1)
    · exact (agree A hA (by positivity) h ((hy0 T₂).trans (hy0 T₁).symm) (hy T₂) (hy T₁)
        (abs_le.mp h2)).symm
  refine ⟨fun t => y t t, hy0 0, fun t => ?_⟩
  have hd : HasDerivAt (y t) (A t (y t t)) t := by
    have hmem : t ∈ Icc (-(|t| + 1)) (|t| + 1) :=
      abs_le.mp (by linarith)
    refine (hy t t hmem).hasDerivAt (Icc_mem_nhds ?_ ?_)
    · have := neg_abs_le t; linarith
    · have := le_abs_self t; linarith
  refine hd.congr_of_eventuallyEq ?_
  have hball : ball t 1 ∈ 𝓝 t := ball_mem_nhds t one_pos
  filter_upwards [hball] with s hs
  rw [mem_ball, Real.dist_eq] at hs
  have : |s| ≤ |t| + 1 := by
    have := abs_sub_abs_le_abs_sub s t; linarith
  exact hag s t s (le_add_of_nonneg_right zero_le_one) this

end Linear

private def extendSpeed (c : BoundedContinuousFunction HalfLine ℝ) (t : ℝ) : ℝ :=
  c (⟨max t 0, show (0 : ℝ) ≤ max t 0 from le_max_right _ _⟩ : HalfLine)

private theorem continuous_extendSpeed (c : BoundedContinuousFunction HalfLine ℝ) :
    Continuous (extendSpeed c) := by
  unfold extendSpeed
  exact c.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)

private theorem extendSpeed_eq (c : BoundedContinuousFunction HalfLine ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extendSpeed c t = c ⟨t, ht⟩ := by
  unfold extendSpeed
  exact congrArg c (Subtype.ext (max_eq_left ht))

private abbrev Phase := ℝ × ℝ

private def wave (c : BoundedContinuousFunction HalfLine ℝ) (l d t : ℝ) : Phase →L[ℝ] Phase :=
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  Q.prod 0 + (-(extendSpeed c t * l ^ 2)) • (0 : Phase →L[ℝ] ℝ).prod P +
    (-(2 * d)) • (0 : Phase →L[ℝ] ℝ).prod Q

private theorem wave_eval (c : BoundedContinuousFunction HalfLine ℝ) (l d t : ℝ) (x : Phase) :
    wave c l d t x = (x.2, -(2 * d * x.2 + extendSpeed c t * l ^ 2 * x.1)) := by
  ext <;> simp [wave, ContinuousLinearMap.prod_apply, smul_eq_mul]

private theorem continuous_wave (c : BoundedContinuousFunction HalfLine ℝ) (l d : ℝ) :
    Continuous (wave c l d) := by
  have := continuous_extendSpeed c
  unfold wave
  fun_prop

private def orbit (c : BoundedContinuousFunction HalfLine ℝ) (l d : ℝ) : ℝ → Phase :=
  (global_sol (wave c l d) (continuous_wave c l d) (0, 1)).choose

private theorem orbit_zero (c : BoundedContinuousFunction HalfLine ℝ) (l d : ℝ) :
    orbit c l d 0 = (0, 1) :=
  (global_sol (wave c l d) (continuous_wave c l d) (0, 1)).choose_spec.1

private theorem orbit_deriv (c : BoundedContinuousFunction HalfLine ℝ) (l d t : ℝ) :
    HasDerivAt (orbit c l d) (wave c l d t (orbit c l d t)) t :=
  (global_sol (wave c l d) (continuous_wave c l d) (0, 1)).choose_spec.2 t

private theorem bounded_wave {upper l d : ℝ} (hu : 0 ≤ upper)
    {c : BoundedContinuousFunction HalfLine ℝ} {t : ℝ}
    (hc : |extendSpeed c t| ≤ upper) (x : Phase) :
    ‖wave c l d t x‖ ≤ (1 + |2 * d| + upper * l ^ 2) * ‖x‖ := by
  have hx : |x.1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs, Prod.norm_def]; exact le_max_left _ _
  have hy : |x.2| ≤ ‖x‖ := by rw [← Real.norm_eq_abs, Prod.norm_def]; exact le_max_right _ _
  have hK : 1 ≤ 1 + |2 * d| + upper * l ^ 2 := by
    linarith [abs_nonneg (2*d), mul_nonneg hu (sq_nonneg l)]
  rw [wave_eval, Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs]
    exact hy.trans (le_mul_of_one_le_left (norm_nonneg _) hK)
  · simp only [norm_neg, Real.norm_eq_abs]
    calc
      |2 * d * x.2 + extendSpeed c t * l ^ 2 * x.1| ≤
          |2 * d| * |x.2| + |extendSpeed c t| * l ^ 2 * |x.1| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul (2*d), abs_mul (_ * _) x.1, abs_mul (extendSpeed c t), abs_pow, sq_abs]
      _ ≤ |2 * d| * ‖x‖ + upper * l ^ 2 * ‖x‖ := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg x]

private theorem wave_change (c e : BoundedContinuousFunction HalfLine ℝ) (l d t : ℝ)
    (x : Phase) :
    dist (wave c l d t x) (wave e l d t x) ≤ dist c e * l ^ 2 * ‖x‖ := by
  have hce := BoundedContinuousFunction.dist_coe_le_dist (f := c) (g := e)
    (⟨max t 0, show (0 : ℝ) ≤ max t 0 from le_max_right _ _⟩ : HalfLine)
  have hce' : |extendSpeed c t - extendSpeed e t| ≤ dist c e := by
    rw [Real.dist_eq] at hce
    exact hce
  have hx : |x.1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs, Prod.norm_def]; exact le_max_left _ _
  rw [dist_eq_norm, wave_eval, wave_eval]
  have heq : (x.2, -(2 * d * x.2 + extendSpeed c t * l ^ 2 * x.1)) -
      (x.2, -(2 * d * x.2 + extendSpeed e t * l ^ 2 * x.1)) =
      (0, (extendSpeed e t - extendSpeed c t) * l ^ 2 * x.1) := by ext <;> simp; ring
  rw [heq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs,
    abs_mul, abs_mul, abs_sub_comm, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hce' (sq_nonneg l)) (norm_nonneg _) |>.trans' (by gcongr)

set_option maxHeartbeats 600000 in
private theorem continuous_orbit {lower upper α H : ℝ} (hl : 0 ≤ lower) (hu : 0 ≤ upper)
    (l d : ℝ) : Continuous (fun p : Speed lower upper α H × HalfLine =>
      orbit p.1.val l d p.2.val) := by
  let S := Speed lower upper α H
  let K : ℝ≥0 := ⟨1 + |2 * d| + upper * l ^ 2, by positivity⟩
  have hK (c : S) (t : ℝ) (x : Phase) : ‖wave c.val l d t x‖ ≤ (K : ℝ) * ‖x‖ := by
    apply bounded_wave hu
    have h := c.property.1 (⟨max t 0, show (0 : ℝ) ≤ max t 0 from le_max_right _ _⟩ : HalfLine)
    change lower ≤ extendSpeed c.val t ∧ extendSpeed c.val t ≤ upper at h
    rw [abs_of_nonneg (hl.trans h.1)]
    exact h.2
  have hLip (c : S) (t : ℝ) : LipschitzWith K (wave c.val l d t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← map_sub] using hK c t (x-y)
  have hder (c : S) (t : ℝ) := orbit_deriv c.val l d t
  have hcont (c : S) : Continuous (orbit c.val l d) :=
    Differentiable.continuous (fun t => (hder c t).differentiableAt)
  have hnorm (c : S) (t : ℝ) (ht : 0 ≤ t) : ‖orbit c.val l d t‖ ≤ exp (K * t) := by
    have H₀ := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := orbit c.val l d) (f' := fun t => wave c.val l d t (orbit c.val l d t))
      (δ := 1) (K := K) (ε := 0) (a := 0) (b := t) (hcont c).continuousOn
      (fun x _ => (hder c x).hasDerivWithinAt)
      (by rw [orbit_zero]; simp [Prod.norm_def])
      (fun x _ => by simpa only [add_zero] using hK c x (orbit c.val l d x)) t ⟨ht, le_rfl⟩
    simpa only [gronwallBound_ε0, sub_zero, one_mul] using H₀
  have hdist (c e : S) {T t : ℝ} (ht : t ∈ Icc 0 T) :
      dist (orbit c.val l d t) (orbit e.val l d t) ≤
        gronwallBound 0 K (dist c e * l ^ 2 * exp (K * T)) T := by
    have hb (s : ℝ) (hs : s ∈ Ico 0 T) :
        dist (wave e.val l d s (orbit e.val l d s)) (wave c.val l d s (orbit e.val l d s)) ≤
          dist c e * l ^ 2 * exp (K * T) := by
      refine (wave_change _ _ _ _ _ _).trans ?_
      change dist e c * l ^ 2 * ‖orbit e.val l d s‖ ≤ _
      rw [dist_comm e c]
      gcongr
      exact (hnorm e s hs.1).trans (exp_le_exp.mpr (by gcongr; exact hs.2.le))
    have hb' (s : ℝ) (_ : s ∈ Ico 0 T) :
        dist (wave c.val l d s (orbit c.val l d s)) (wave c.val l d s (orbit c.val l d s)) ≤ 0 := by
      rw [dist_self]
    have h := dist_le_of_approx_trajectories_ODE (hLip c)
      (hcont c).continuousOn (fun s _ => (hder c s).hasDerivWithinAt) hb'
      (hcont e).continuousOn (fun s _ => (hder e s).hasDerivWithinAt) hb
      (by rw [orbit_zero, orbit_zero, dist_self]) t ht
    rw [zero_add, sub_zero] at h
    exact h.trans (gronwallBound_mono le_rfl (by positivity) K.property ht.2)
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := p.2.val + 1
  have ht : Continuous (fun x : S × HalfLine => (x.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hnear : ∀ᶠ x : S × HalfLine in 𝓝 p, (x.2 : ℝ) < T :=
    ht.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hzero : Tendsto (fun x : S × HalfLine =>
      gronwallBound 0 K (dist x.1 p.1 * l ^ 2 * exp (K * T)) T) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun x : S × HalfLine => dist x.1 p.1 * l ^ 2 * exp (K * T)) := by
      fun_prop
    have hcomp := ((gronwallBound_continuous_ε 0 K T).comp hc).continuousAt (x := p)
    unfold ContinuousAt at hcomp
    change Tendsto (fun x : S × HalfLine => gronwallBound 0 K (dist x.1 p.1 * l^2 * exp (K*T)) T) _ _ at hcomp
    simpa only [Function.comp_apply, dist_self, zero_mul, gronwallBound_ε0_δ0] using hcomp
  have hdiff : Tendsto (fun x : S × HalfLine =>
      dist (orbit x.1.val l d x.2.val) (orbit p.1.val l d x.2.val)) (𝓝 p) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hzero
    filter_upwards [hnear] with x hx
    exact hdist x.1 p.1 ⟨x.2.property, hx.le⟩
  exact (tendsto_iff_of_dist hdiff).mpr ((hcont p.1).comp ht).continuousAt

private def weightedEnergy (α radius l : ℝ) (x : Phase) : ℝ :=
  modeEnergy l x.1 x.2 * exp (-2 * radius * l ^ (1 - α) -
    2 * l ^ (1 - α) / log (2 + l))

private theorem continuous_weightedEnergy (α radius l : ℝ) :
    Continuous (weightedEnergy α radius l) := by
  unfold weightedEnergy modeEnergy
  fun_prop

private def HolderBound (α K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s t, |f s - f t| ≤ K * |s - t| ^ α

/- Three successive interval averages give the smooth coefficient used in the perturbation. -/
private def average (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in 0..h, f (x + t)) / h

private theorem average_deriv {h : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (average h f) ((f (h+t) - f t) / h) t := by
  have heq : average h f = fun t => ((∫ x in 0..(h+t), f x) - ∫ x in 0..t, f x) / h := by
    funext s
    unfold average
    rw [integral_comp_add_right, zero_add]
    congr 1
    have H := integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) 0 s) (hf.intervalIntegrable s (h+s))
    linarith
  rw [heq]
  simpa only [mul_one, Function.comp_def, Pi.sub_apply, HAdd.hAdd] using ((((hf.integral_hasStrictDerivAt 0 (h+t)).hasDerivAt.comp t
    ((hasDerivAt_id t).const_add h)).sub (hf.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const h)

private theorem average_contDiff {h : ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n : WithTop ℕ∞) f) :
    ContDiff ℝ ((n : WithTop ℕ∞) + 1) (average h f) := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t => (average_deriv hf.continuous t).differentiableAt, by simp, ?_⟩
  have heq : deriv (average h f) = fun t => (f (h+t) - f t) / h :=
    funext fun t => (average_deriv hf.continuous t).deriv
  rw [heq]
  exact ((hf.comp (contDiff_const.add contDiff_id)).sub hf).div_const h

private theorem abs_integral_average_le {f g : ℝ → ℝ} {h C : ℝ} (hh : 0 < h)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ Icc 0 h, |f x - g x| ≤ C) :
    |(∫ x in 0..h, f x) / h - (∫ x in 0..h, g x) / h| ≤ C := by
  rw [← sub_div, ← integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    abs_div, abs_of_pos hh, div_le_iff₀ hh]
  simp only [← Real.norm_eq_abs]
  have H := norm_integral_le_of_norm_le_const (f := fun x => f x - g x) (a := 0) (b := h)
    (fun x hx => by
      rw [uIoc_of_le hh.le] at hx
      exact hfg x ⟨hx.1.le, hx.2⟩)
  simpa only [sub_zero, abs_of_pos hh] using H

private theorem average_hold {f : ℝ → ℝ} {h α K : ℝ} (hh : 0 < h)
    (hf : Continuous f) (hH : HolderBound α K f) : HolderBound α K (average h f) := by
  intro s t
  apply abs_integral_average_le hh (hf.comp (continuous_id.add continuous_const))
    (hf.comp (continuous_id.add continuous_const))
  intro x _
  change |f (x+s) - f (x+t)| ≤ _
  simpa only [add_sub_add_left_eq_sub] using hH (x+s) (x+t)

private theorem average_range {f : ℝ → ℝ} {h L U : ℝ} (hh : 0 < h) (hf : Continuous f)
    (hLU : ∀ t, L ≤ f t ∧ f t ≤ U) (t : ℝ) :
    L ≤ average h f t ∧ average h f t ≤ U := by
  have hfc : Continuous (fun x : ℝ => f (x+t)) := by fun_prop
  unfold average
  constructor
  · apply (le_div_iff₀ hh).mpr
    simpa only [integral_const, sub_zero, smul_eq_mul, mul_comm] using integral_mono_on (μ := volume) hh.le
      (continuous_const.intervalIntegrable (a := 0) (b := h)) (hfc.intervalIntegrable _ _)
      (fun x _ => (hLU (x+t)).1)
  · apply (div_le_iff₀ hh).mpr
    simpa only [integral_const, sub_zero, smul_eq_mul, mul_comm] using integral_mono_on (μ := volume) hh.le (hfc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable (a := 0) (b := h)) (fun x _ => (hLU (x+t)).2)

private theorem average_close {f : ℝ → ℝ} {h α K : ℝ} (hh : 0 < h) (ha : 0 ≤ α)
    (hK : 0 ≤ K) (hf : Continuous f) (hH : HolderBound α K f) (t : ℝ) :
    |average h f t - f t| ≤ K * h ^ α := by
  have heq : (∫ _ in (0 : ℝ)..h, f t) / h = f t := by
    simp [hh.ne']
  unfold average
  rw [← heq]
  apply abs_integral_average_le hh (hf.comp (continuous_id.add continuous_const)) continuous_const
  intro x hx
  refine (hH (x+t) t).trans ?_
  rw [add_sub_cancel_right, abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 ha) hK

private theorem extendSpeed_hold {lower upper α H : ℝ} (ha : 0 ≤ α) (hH : 0 ≤ H)
    (c : Speed lower upper α H) : HolderBound α H (extendSpeed c.val) := by
  intro s t
  refine (c.property.2 _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ hH
  apply Real.rpow_le_rpow (abs_nonneg _) _ ha
  have hm : LipschitzWith 1 (fun t : ℝ => max t 0) := by
    simpa using LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, Subtype.coe_mk] using hm.dist_le_mul s t

set_option maxHeartbeats 600000 in
private theorem smooth_near {lower upper α H ε : ℝ} (hlu : lower < upper) (ha : 0 < α)
    (hH : 0 < H) (hε : 0 < ε) (c : Speed lower upper α H) :
    ∃ (f : ℝ → ℝ) (η K L : ℝ), ContDiff ℝ 3 f ∧
      0 < η ∧ 0 ≤ K ∧ K < H ∧ 0 ≤ L ∧
      (∀ t, lower + η ≤ f t ∧ f t ≤ upper - η) ∧ HolderBound α K f ∧
      (∀ s t, |f s - f t| ≤ L * |s-t|) ∧
      ∀ t, |f t - extendSpeed c.val t| ≤ ε / 2 := by
  let r := min (1/2 : ℝ) (ε / (8 * (upper-lower)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr' : r ≤ 1 / 2 := min_le_left _ _
  have hr'' : r * (upper-lower) ≤ ε / 8 := by
    have H := min_le_right (1/2 : ℝ) (ε / (8 * (upper-lower)))
    have hb := (le_div_iff₀ (show 0 < 8 * (upper-lower) by positivity)).mp H
    dsimp [r]; linarith
  let η := r * (upper-lower) / 2
  let K := (1-r) * H
  have hK : 0 ≤ K := mul_nonneg (by linarith) hH.le
  have hK' : K < H := by dsimp [K]; nlinarith [mul_pos hr hH]
  let g := fun t => (1-r) * extendSpeed c.val t + r * ((lower+upper)/2)
  have hg : Continuous g := by dsimp [g]; have := continuous_extendSpeed c.val; fun_prop
  have hgb (t : ℝ) : lower + η ≤ g t ∧ g t ≤ upper - η := by
    have ⟨hl, hu⟩ := c.property.1 (⟨max t 0, show (0 : ℝ) ≤ max t 0 from le_max_right _ _⟩ : HalfLine)
    change lower ≤ extendSpeed c.val t at hl
    change extendSpeed c.val t ≤ upper at hu
    have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-r by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-r by linarith)
    dsimp [g, η]; constructor <;> linarith
  have hgc (t : ℝ) : |g t - extendSpeed c.val t| ≤ ε/8 := by
    have hb := c.property.1 (⟨max t 0, show (0 : ℝ) ≤ max t 0 from le_max_right _ _⟩ : HalfLine)
    change lower ≤ extendSpeed c.val t ∧ extendSpeed c.val t ≤ upper at hb
    rw [show g t - extendSpeed c.val t = r * (((lower+upper)/2)-extendSpeed c.val t) by
      dsimp [g]; ring, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩) hr.le).trans hr''
  have hgH : HolderBound α K g := by
    intro s t
    rw [show g s - g t = (1-r) * (extendSpeed c.val s - extendSpeed c.val t) by
      dsimp [g]; ring, abs_mul, abs_of_nonneg (show 0 ≤ 1-r by linarith)]
    rw [show K = (1-r)*H from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (extendSpeed_hold ha.le hH.le c s t) (by linarith)
  let h := (ε/(16*H)) ^ (1/α)
  have hh : 0 < h := by dsimp [h]; positivity
  have hh' : H * h ^ α = ε/16 := by
    dsimp [h]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one]
    field_simp
  let f₁ := average h g
  let f₂ := average h f₁
  let f := average h f₂
  have hf₁ : ContDiff ℝ 1 f₁ := by simpa using average_contDiff (h := h) (n := 0) (contDiff_zero.mpr hg)
  have hf₂ : ContDiff ℝ 2 f₂ := by
    convert average_contDiff (h := h) (n := 1) hf₁ using 1
    norm_num
  have hf : ContDiff ℝ 3 f := by
    convert average_contDiff (h := h) (n := 2) hf₂ using 1
    norm_num
  have h₁ := average_hold hh hg hgH
  have h₂ := average_hold hh hf₁.continuous h₁
  have hbf := average_range hh hf₂.continuous (average_range hh hf₁.continuous (average_range hh hg hgb))
  let L := K * h ^ α / h
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨f, η, K, L, hf, by dsimp [η]; positivity, hK, hK', hL, hbf,
    average_hold hh hf₂.continuous h₂, ?_, ?_⟩
  · intro s t
    have heq (x : ℝ) := (average_deriv (h := h) hf₂.continuous x).deriv
    have hder (x : ℝ) : ‖deriv f x‖ ≤ L := by
      rw [show deriv f x = _ from heq x, Real.norm_eq_abs, abs_div, abs_of_pos hh]
      apply div_le_div_of_nonneg_right _ hh.le
      simpa only [add_sub_cancel_right, abs_of_pos hh] using h₂ (h+x) x
    have hLip : LipschitzWith ⟨L, hL⟩ f := lipschitzWith_of_nnnorm_deriv_le
      (hf.differentiable (by norm_num)) (fun x => NNReal.coe_le_coe.mp (hder x))
    have H := hLip.dist_le_mul s t
    change dist (f s) (f t) ≤ L * dist s t at H
    simpa only [Real.dist_eq] using H
  · intro t
    have hc₁ := average_close hh ha.le hK hg hgH t
    have hc₂ := average_close hh ha.le hK hf₁.continuous h₁ t
    have hc₃ := average_close hh ha.le hK hf₂.continuous h₂ t
    have hKh : K * h ^ α ≤ ε / 16 :=
      (mul_le_mul_of_nonneg_right hK'.le (by positivity)).trans_eq hh'
    have hsum₁ := abs_sub_le (f t) (f₂ t) (extendSpeed c.val t)
    have hsum₂ := abs_sub_le (f₂ t) (f₁ t) (extendSpeed c.val t)
    have hsum₃ := abs_sub_le (f₁ t) (g t) (extendSpeed c.val t)
    change |f₁ t - g t| ≤ K * h ^ α at hc₁
    change |f₂ t - f₁ t| ≤ K * h ^ α at hc₂
    change |f t - f₂ t| ≤ K * h ^ α at hc₃
    linarith [hgc t]

/- The resonant perturbation and its explicit solution, following Sections 4.2–4.4
   of Ghisi and Gobbino, arXiv:1909.10020. -/
private def phase (f : ℝ → ℝ) (l t : ℝ) : ℝ := l * ∫ s in 0..t, f s ^ 2

private theorem phase_deriv {f : ℝ → ℝ} (hf : Continuous f) (l t : ℝ) :
    HasDerivAt (phase f l) (l * f t ^ 2) t :=
  ((hf.pow 2).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul l

private def sinIntegral (f : ℝ → ℝ) (l t : ℝ) : ℝ :=
  ∫ s in 0..t, sin (phase f l s) ^ 2

private theorem sinIntegral_deriv {f : ℝ → ℝ} (hf : Continuous f) (l t : ℝ) :
    HasDerivAt (sinIntegral f l) (sin (phase f l t) ^ 2) t := by
  have hp : Continuous (phase f l) := Differentiable.continuous
    (fun x => (phase_deriv hf l x).differentiableAt)
  exact (((continuous_sin.comp hp).pow 2).integral_hasStrictDerivAt 0 t).hasDerivAt

private def logSlope (f : ℝ → ℝ) (t : ℝ) : ℝ := deriv f t / f t

private def modulation (f : ℝ → ℝ) (l k d t : ℝ) : ℝ :=
  deriv (logSlope f) t / l ^ 2 + (d / l) ^ 2 -
    ((2 * k / l) * sin (phase f l t) ^ 2 - logSlope f t / l) ^ 2 -
    (4 * k / l) * f t ^ 2 * sin (2 * phase f l t)

private def resonantOrbit (f : ℝ → ℝ) (l k d t : ℝ) : Phase :=
  let A := phase f l t
  let R := 2 * k * sin A ^ 2 - d - logSlope f t
  let z := exp (2 * k * sinIntegral f l t - d * t) / (l * f 0 * f t)
  (z * sin A, z * (l * f t ^ 2 * cos A + R * sin A))

private theorem resonantOrbit_zero {f : ℝ → ℝ} (hf : f 0 ≠ 0) {l k d : ℝ} (hl : l ≠ 0) :
    resonantOrbit f l k d 0 = (0, 1) := by
  simp [resonantOrbit, phase, sinIntegral]
  field_simp

set_option maxHeartbeats 600000 in
private theorem resonantOrbit_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hp : Differentiable ℝ (logSlope f)) (hfp : ∀ t, f t ≠ 0)
    {l : ℝ} (hl : l ≠ 0) (k d t : ℝ) :
    HasDerivAt (resonantOrbit f l k d)
      ((resonantOrbit f l k d t).2,
        -(2 * d * (resonantOrbit f l k d t).2 +
          (f t ^ 4 + modulation f l k d t) * l ^ 2 * (resonantOrbit f l k d t).1)) t := by
  let A := phase f l
  let q := fun t => l * f t ^ 2
  let R := fun t => 2 * k * sin (A t) ^ 2 - d - logSlope f t
  let z := fun t => exp (2 * k * sinIntegral f l t - d * t) / (l * f 0 * f t)
  have hA : HasDerivAt A (q t) t := phase_deriv hf.continuous l t
  have ht := (hf t).hasDerivAt
  have hq : HasDerivAt q (2 * logSlope f t * q t) t := by
    convert (ht.pow 2).const_mul l using 1 <;> try rfl
    dsimp [logSlope, q]
    field_simp [hfp t]
  have hR : HasDerivAt R
      (4 * k * sin (A t) * cos (A t) * q t - deriv (logSlope f) t) t := by
    convert ((((hA.sin.pow 2).const_mul (2 * k)).sub_const d).sub (hp t).hasDerivAt) using 1 <;> first | rfl | ring
  have hz : HasDerivAt z (z t * R t) t := by
    have hb := ((sinIntegral_deriv hf.continuous l t).const_mul (2 * k)).sub
      ((hasDerivAt_id t).const_mul d)
    convert (hb.exp.div (ht.const_mul (l * f 0)) (by simp [hl, hfp])) using 1 <;> try rfl
    dsimp [z, R, A, logSlope, id]
    field_simp [hl, hfp]
  have hU : HasDerivAt (fun s => z s * sin (A s))
      (z t * (q t * cos (A t) + R t * sin (A t))) t := by
    convert hz.mul hA.sin using 1 <;> first | rfl | ring
  have hV := hz.mul ((hq.mul hA.cos).add (hR.mul hA.sin))
  refine hU.prodMk (hV.congr_deriv ?_)
  change _ = -(2 * d * (z t * (q t * cos (A t) + R t * sin (A t))) +
    (f t ^ 4 + modulation f l k d t) * l ^ 2 * (z t * sin (A t)))
  unfold modulation
  rw [Real.sin_two_mul]
  simp only [Pi.mul_apply, Pi.add_apply]
  dsimp only [R, q, A]
  field_simp [hl]
  ring

private def DerivativeBound (I : Set ℝ) (f : ℝ → ℝ) (A D : ℝ) : Prop :=
  ∀ t ∈ I, ∃ d, HasDerivAt f d t ∧ |f t| ≤ A ∧ |d| ≤ D

private theorem DerivativeBound.weaken {I : Set ℝ} {f : ℝ → ℝ} {A D A' D' : ℝ}
    (h : DerivativeBound I f A D) (hA : A ≤ A') (hD : D ≤ D') :
    DerivativeBound I f A' D' := by
  intro t ht
  obtain ⟨d, hd, hx, hy⟩ := h t ht
  exact ⟨d, hd, hx.trans hA, hy.trans hD⟩

private theorem DerivativeBound.add {I : Set ℝ} {f g : ℝ → ℝ} {A B C D : ℝ}
    (hf : DerivativeBound I f A B) (hg : DerivativeBound I g C D) :
    DerivativeBound I (fun t => f t + g t) (A + C) (B + D) := by
  intro t ht
  obtain ⟨u, hu, hfu, hu'⟩ := hf t ht
  obtain ⟨v, hv, hgv, hv'⟩ := hg t ht
  exact ⟨u+v, hu.add hv, (abs_add_le ..).trans (add_le_add hfu hgv),
    (abs_add_le ..).trans (add_le_add hu' hv')⟩

private theorem DerivativeBound.neg {I : Set ℝ} {f : ℝ → ℝ} {A B : ℝ}
    (hf : DerivativeBound I f A B) : DerivativeBound I (fun t => -f t) A B := by
  intro t ht
  obtain ⟨u, hu, hf', hu'⟩ := hf t ht
  exact ⟨-u, hu.neg, by simpa only [abs_neg] using hf', by simpa only [abs_neg] using hu'⟩

private theorem DerivativeBound.mul {I : Set ℝ} {f g : ℝ → ℝ} {A B C D : ℝ}
    (hf : DerivativeBound I f A B) (hg : DerivativeBound I g C D) :
    DerivativeBound I (fun t => f t * g t) (A * C) (B * C + A * D) := by
  intro t ht
  obtain ⟨u, hu, hfu, hu'⟩ := hf t ht
  obtain ⟨v, hv, hgv, hv'⟩ := hg t ht
  refine ⟨u*g t+f t*v, hu.mul hv, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul hfu hgv (abs_nonneg _) ((abs_nonneg _).trans hfu)
  · refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hu' hgv (abs_nonneg _) ((abs_nonneg _).trans hu'))
      (mul_le_mul hfu hv' (abs_nonneg _) ((abs_nonneg _).trans hfu))

private theorem DerivativeBound.scale {I : Set ℝ} {f : ℝ → ℝ} {A B : ℝ}
    (hf : DerivativeBound I f A B) {k : ℝ} (hk : 0 ≤ k) :
    DerivativeBound I (fun t => k * f t) (k * A) (k * B) := by
  intro t ht
  obtain ⟨u, hu, hf', hu'⟩ := hf t ht
  exact ⟨k*u, hu.const_mul k,
    by rw [abs_mul, abs_of_nonneg hk]; gcongr,
    by rw [abs_mul, abs_of_nonneg hk]; gcongr⟩

private theorem DerivativeBound.const {I : Set ℝ} (c : ℝ) :
    DerivativeBound I (fun _ => c) |c| 0 := by
  intro t _
  exact ⟨0, hasDerivAt_const t c, le_rfl, by simp⟩

private theorem DerivativeBound.square {I : Set ℝ} {f : ℝ → ℝ} {A B : ℝ}
    (hf : DerivativeBound I f A B) : DerivativeBound I (fun t => f t ^ 2) (A^2) (2*A*B) := by
  convert hf.mul hf using 1
  · ext t; ring
  · ring
  · ring

private theorem DerivativeBound.lipschitz {a b : ℝ} {f : ℝ → ℝ} {A D : ℝ}
    (hf : DerivativeBound (Icc a b) f A D) (hD : 0 ≤ D) :
    LipschitzOnWith ⟨D,hD⟩ f (Icc a b) := by
  apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
  · intro t ht
    obtain ⟨_, h, _, _⟩ := hf t ht
    exact h.differentiableAt
  · intro t ht
    obtain ⟨d, h, _, hd⟩ := hf t ht
    apply NNReal.coe_le_coe.mp
    change ‖deriv f t‖ ≤ D
    rwa [Real.norm_eq_abs, h.deriv]

private theorem compact_derivativeBound {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ B > (0 : ℝ), DerivativeBound (Icc a b) f B B := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  let B := max (max A D) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B, hB, fun t ht => ⟨deriv f t, (hf.differentiable one_ne_zero t).hasDerivAt, ?_, ?_⟩⟩
  · exact (hA t ht).trans ((le_max_left A D).trans (le_max_left _ _))
  · exact (hD t ht).trans ((le_max_right A D).trans (le_max_left _ _))

private theorem clipped_holder {α A L : ℝ} {g : ℝ → ℝ}
    (ha : 0 < α) (ha' : α < 1) (hA : 0 ≤ A) (hL : 0 < L)
    (hg : ∀ t, |g t| ≤ A) (hLip : ∀ s t, |g s - g t| ≤ 2*A*L*|s-t|) :
    HolderBound α (2*A*L^α) g := by
  intro s t
  rw [mul_assoc, ← Real.mul_rpow hL.le (abs_nonneg _)]
  by_cases hx : L * |s-t| ≤ 1
  · have hn := mul_nonneg hL.le (abs_nonneg (s-t))
    calc |g s - g t| ≤ 2*A*(L*|s-t|) := by simpa only [mul_assoc] using hLip s t
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hn hx ha.le ha'.le)
        (by positivity)
  · calc |g s - g t| ≤ |g s| + |g t| := abs_sub _ _
      _ ≤ 2*A := by linarith [hg s, hg t]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge hx) ha.le)

private theorem reciprocal_le_rpow {l α : ℝ} (hl : 1 ≤ l) (ha' : α ≤ 1) :
    1 / l ≤ l ^ (-α) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)

private theorem rpow_div_self {l : ℝ} (hl : 0 < l) (α : ℝ) :
    l ^ α / l = l ^ (α-1) := by
  rw [Real.rpow_sub hl, Real.rpow_one]

private theorem normalized_growth {l α : ℝ} (hl : 0 < l) :
    l ^ (1-α) / l = l ^ (-α) := by
  rw [rpow_div_self hl]
  congr 1
  ring

private theorem eventually_scaled_rpow_lt {α C a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, C * l ^ (-α) < a := by
  have h : Tendsto (fun l : ℝ => C*l^(-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul C
  exact h.eventually (gt_mem_nhds ha)

set_option maxHeartbeats 1400000 in
private theorem modulation_bounds {f : ℝ → ℝ} {a b α μ Q δ σ : ℝ}
    (hf : Continuous f) (hQ : 0 < Q) (hμ : 0 < μ) (ha : 0 < α) (ha' : α < 1)
    (hσ : 2*σ < 1-α) (hq : ∀ t, f t ^ 2 ≤ Q)
    (hf₂ : ContDiff ℝ 1 (fun t => f t ^ 2)) (hp : ContDiff ℝ 2 (logSlope f)) :
    ∀ᶠ l : ℝ in atTop,
      DerivativeBound (Icc a b) (modulation f l (μ*l^(1-α)) (δ*l^(2*σ)))
        (6*μ*Q*l^(-α)) (12*μ*Q^2*l^(-α)*l) := by
  obtain ⟨P₁, hP₁, hp₁⟩ := compact_derivativeBound (a := a) (b := b) (hp.of_le (by norm_num))
  have htwo : (1 : WithTop ℕ∞) + 1 = 2 := by decide
  have hpder : ContDiff ℝ 1 (deriv (logSlope f)) := ContDiff.deriv' (by rw [htwo]; exact hp)
  obtain ⟨P₂, hP₂, hp₂⟩ := compact_derivativeBound (a := a) (b := b) hpder
  obtain ⟨P₃, hP₃, hq₁⟩ := compact_derivativeBound (a := a) (b := b) hf₂
  let P := max (max P₁ P₂) P₃
  have hP : 0 < P := hP₃.trans_le (le_max_right _ _)
  have hpB : DerivativeBound (Icc a b) (logSlope f) P P :=
    hp₁.weaken ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))
  have hpB' : DerivativeBound (Icc a b) (deriv (logSlope f)) P P :=
    hp₂.weaken ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  have hqB : DerivativeBound (Icc a b) (fun t => f t ^ 2) Q P := by
    intro t ht
    obtain ⟨d, hd, _, hD⟩ := hq₁ t ht
    exact ⟨d, hd, by rw [abs_of_nonneg (sq_nonneg (f t))]; exact hq t, hD.trans (le_max_right _ _)⟩
  let C := P + |δ| ^2 + (2*μ+P)^2
  let D := P + 2*(2*μ+P)*(4*μ*Q+P) + 4*μ*P
  have hC : ∀ᶠ l : ℝ in atTop, C * l ^ (-α) < 2*μ*Q := eventually_scaled_rpow_lt ha (by positivity)
  have hD : ∀ᶠ l : ℝ in atTop, D * l ^ (-α) < 4*μ*Q^2 := eventually_scaled_rpow_lt ha (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ), hC, hD] with l hl hCl hDl
  have hlp : 0 < l := zero_lt_one.trans_le hl
  let x := l ^ (-α)
  have hx : 0 < x := Real.rpow_pos_of_pos hlp _
  have hy : 1/l ≤ x := reciprocal_le_rpow hl ha'.le
  have hy0 : 0 ≤ 1/l := by positivity
  have hxl : x ≤ x*l := le_mul_of_one_le_right hx.le hl
  have hx2l : x^2 ≤ x^2*l := le_mul_of_one_le_right (sq_nonneg _) hl
  have hdamp : |δ*l^(2*σ)/l| ≤ |δ| * x := by
    rw [mul_div_assoc, rpow_div_self hlp, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hlp.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (abs_nonneg _)
  have hpow : μ*l^(1-α)/l = μ*x := by rw [mul_div_assoc, normalized_growth hlp]
  have hs : DerivativeBound (Icc a b) (fun t => sin (phase f l t)) 1 (l*Q) := by
    intro t _
    refine ⟨cos (phase f l t)*(l*f t^2), (phase_deriv hf l t).sin, abs_sin_le_one _, ?_⟩
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ l*f t^2)]
    calc _ ≤ 1*(l*f t^2) := mul_le_mul_of_nonneg_right (abs_cos_le_one _) (by positivity)
      _ ≤ _ := by rw [one_mul]; gcongr; exact hq t
  have hs₂ : DerivativeBound (Icc a b) (fun t => sin (2*phase f l t)) 1 (2*l*Q) := by
    intro t _
    refine ⟨cos (2*phase f l t)*(2*(l*f t^2)), ((phase_deriv hf l t).const_mul 2).sin,
      abs_sin_le_one _, ?_⟩
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(l*f t^2))]
    calc _ ≤ 1*(2*(l*f t^2)) := mul_le_mul_of_nonneg_right (abs_cos_le_one _) (by positivity)
      _ ≤ _ := by rw [one_mul]; calc 2*(l*f t^2) = 2*l*f t^2 := by ring
                                  _ ≤ _ := by gcongr; exact hq t
  have hS : DerivativeBound (Icc a b)
      (fun t => (2*μ*x)*sin (phase f l t)^2 - (1/l)*logSlope f t)
      ((2*μ+P)*x) ((4*μ*Q+P)*x*l) := by
    have H := (hs.square.scale (k := 2*μ*x) (by positivity)).add
      ((hpB.scale hy0).neg)
    apply H.weaken
    · have h := mul_le_mul_of_nonneg_right hy hP.le
      nlinarith only [h]
    · have h := (mul_le_mul_of_nonneg_right hy hP.le).trans
        (mul_le_mul_of_nonneg_right hxl hP.le)
      nlinarith only [h]
  have hA : DerivativeBound (Icc a b) (fun t => (1/l)^2 * deriv (logSlope f) t)
      (P*x^2) (P*x^2*l) := by
    apply (hpB'.scale (sq_nonneg (1/l))).weaken
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hy 2) hP.le).trans_eq (mul_comm _ _)
    · exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hy 2) hP.le).trans_eq (mul_comm _ _)).trans
        (le_mul_of_one_le_right (by positivity) hl)
  have hB : DerivativeBound (Icc a b) (fun _ => (δ*l^(2*σ)/l)^2) (|δ| ^2*x^2) 0 := by
    refine (DerivativeBound.const _).weaken ?_ le_rfl
    rw [abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hdamp 2
  have hLead := ((hqB.mul hs₂).scale (k := 4*μ*x) (by positivity)).neg
  have hSum := ((hA.add hB).add hS.square.neg).add hLead
  have hEq : modulation f l (μ*l^(1-α)) (δ*l^(2*σ)) = fun t =>
      ((1/l)^2 * deriv (logSlope f) t + (δ*l^(2*σ)/l)^2 +
        -((2*μ*x)*sin (phase f l t)^2 - (1/l)*logSlope f t)^2) +
        -(4*μ*x*(f t^2*sin (2*phase f l t))) := by
    funext t
    unfold modulation
    rw [show 2*(μ*l^(1-α))/l = 2*(μ*x) by rw [mul_div_assoc, hpow],
      show 4*(μ*l^(1-α))/l = 4*(μ*x) by rw [mul_div_assoc, hpow]]
    ring
  rw [hEq]
  apply hSum.weaken
  · have h := mul_le_mul_of_nonneg_right hCl.le hx.le
    dsimp [C] at h
    change _ ≤ 6*μ*Q*x
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_right hDl.le (show 0 ≤ x*l by positivity)
    have he := mul_le_mul_of_nonneg_left hy (show 0 ≤ 4*μ*P*x*l by positivity)
    have he' : 4*μ*P*x ≤ 4*μ*P*x^2*l := by
      calc 4*μ*P*x = (4*μ*P*x*l)*(1/l) := by field_simp
        _ ≤ _ := he.trans_eq (by ring)
    dsimp [D] at h
    change _ ≤ 12*μ*Q^2*x*l
    nlinarith only [h,he']

set_option maxHeartbeats 600000 in
private theorem sinIntegral_lower {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : ∀ t, f t ≠ 0) (ha : 0 < a) (hab : a ≤ b) :
    ∀ᶠ l : ℝ in atTop, ∀ t ∈ Icc a b, t/4 ≤ sinIntegral f l t := by
  let g := fun t => 1 / (2 * f t ^ 2)
  have hg : ContDiff ℝ 1 g := contDiff_const.div (contDiff_const.mul (hf.pow 2))
    (fun t => mul_ne_zero two_ne_zero (pow_ne_zero _ (hf0 t)))
  have hgc := hg.continuous_deriv le_rfl
  obtain ⟨C, hC, hB⟩ := compact_derivativeBound (a := 0) (b := b) hg
  filter_upwards [eventually_ge_atTop (1 + 2*(2*C+C*b)/a)] with l hl
  have hb : 0 ≤ b := ha.le.trans hab
  have hlpos : 0 < l := by linarith [div_nonneg (show 0 ≤ 2*(2*C+C*b) by positivity) ha.le]
  have hla : 2*C+C*b ≤ l*(a/2) := by
    have H := (div_le_iff₀ ha).mp (show 2*(2*C+C*b)/a ≤ l by linarith)
    linarith
  intro t ht
  have ht0 : 0 ≤ t := ha.le.trans ht.1
  let A := phase f l
  have hA : Continuous A := Differentiable.continuous
    (fun s => (phase_deriv hf.continuous l s).differentiableAt)
  have hc : Continuous (fun s => cos (2*A s)) := by fun_prop
  have hs : Continuous (fun s => sin (2*A s)) := by fun_prop
  have hder (s : ℝ) : HasDerivAt (fun s => g s * sin (2*A s))
      (deriv g s * sin (2*A s) + l * cos (2*A s)) s := by
    have h := (hg.differentiable one_ne_zero s).hasDerivAt.mul
      ((phase_deriv hf.continuous l s).const_mul 2).sin
    apply h.congr_deriv
    dsimp [g, A]
    field_simp [hf0 s]
  have h₁ : IntervalIntegrable (fun s => deriv g s * sin (2*A s)) volume 0 t :=
    (hgc.mul hs).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s => l * cos (2*A s)) volume 0 t :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have H := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hder s) (h₁.add h₂)
  rw [integral_add h₁ h₂, integral_const_mul] at H
  have hnorm : |∫ s in 0..t, deriv g s * sin (2*A s)| ≤ C*t := by
    have H' := norm_integral_le_of_norm_le_const (f := fun s => deriv g s * sin (2*A s))
      (a := 0) (b := t) (C := C) (fun s hs' => by
        rw [uIoc_of_le ht0] at hs'
        obtain ⟨d, hd, _, hD⟩ := hB s ⟨hs'.1.le, hs'.2.trans ht.2⟩
        rw [Real.norm_eq_abs, abs_mul, hd.deriv]
        exact (mul_le_mul hD (abs_sin_le_one _) (abs_nonneg _) hC.le).trans_eq (mul_one C))
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0] using H'
  have hbnd (s : ℝ) (hs' : s ∈ Icc 0 b) : |g s * sin (2*A s)| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul (hB s hs').choose_spec.2.1 (abs_sin_le_one _)
      (abs_nonneg _) hC.le).trans_eq (mul_one C)
  have hcos : (∫ s in 0..t, cos (2*A s)) ≤ t/2 := by
    have H₁ := le_trans (le_abs_self _) (hbnd t ⟨ht0,ht.2⟩)
    have H₂ := le_trans (neg_le_abs _) (hbnd 0 ⟨le_rfl,hb⟩)
    have H₃ := le_trans (neg_le_abs _) hnorm
    have H₄ := mul_le_mul_of_nonneg_left ht.2 hC.le
    have H₅ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht.1 (by norm_num : (0:ℝ) ≤ 2)) hlpos.le
    apply (le_of_mul_le_mul_left ?_ hlpos)
    linarith
  have htrig : (∫ s in 0..t, cos (2*A s)) = t - 2 * sinIntegral f l t := by
    unfold sinIntegral
    have heq (s : ℝ) : cos (2*A s) = 1 - 2 * sin (A s)^2 := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (A s)]
    simp_rw [heq]
    have hcont : Continuous (fun s : ℝ => (2 : ℝ) * sin (A s)^2) := by fun_prop
    have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t :=
      continuous_const.intervalIntegrable _ _
    rw [integral_sub hconst (hcont.intervalIntegrable _ _),
      integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one, A]
  linarith

set_option maxHeartbeats 900000 in
private theorem resonant_energy {f : ℝ → ℝ} {a b α μ Q m δ σ : ℝ}
    (hf : ContDiff ℝ 1 f) (hpf : ∀ t, 0 < f t) (hp : Continuous (logSlope f))
    (hm : 0 < m) (hQ : 0 < Q) (hμ : 0 < μ) (ha : 0 < α) (ha' : α < 1)
    (hσ : 2*σ < 1-α) (hlo : ∀ t, m ≤ f t^2) (hhi : ∀ t, f t^2 ≤ Q)
    (ha₀ : 0 < a) (hab : a ≤ b) :
    ∀ᶠ l : ℝ in atTop, ∀ t ∈ Icc a b,
      min (m^2) 1 / (3*Q^2) * exp (μ*l^(1-α)*t - 2*(δ*l^(2*σ))*t) ≤
        modeEnergy l (resonantOrbit f l (μ*l^(1-α)) (δ*l^(2*σ)) t).1
          (resonantOrbit f l (μ*l^(1-α)) (δ*l^(2*σ)) t).2 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hp.continuousOn
  have hsmall : ∀ᶠ l : ℝ in atTop, (2*μ+|δ| + |C|) * l^(-α) < 1 :=
    eventually_scaled_rpow_lt ha zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ), hsmall, sinIntegral_lower hf (fun t => (hpf t).ne') ha₀ hab]
    with l hl hs hS t ht
  have hlp : 0 < l := zero_lt_one.trans_le hl
  let x := l^(-α)
  have hx : 0 < x := Real.rpow_pos_of_pos hlp _
  let k := μ*l^(1-α)
  have hk : 0 < k := by dsimp [k]; positivity
  let d := δ*l^(2*σ)
  let S := sin (phase f l t)
  let U := cos (phase f l t)
  let R := (2*k*S^2 - d - logSlope f t)/l
  let W := f t^2*U + R*S
  have hSd : S^2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq (phase f l t)
    dsimp [S]; nlinarith only [this, sq_nonneg (cos (phase f l t))]
  have hD : |d/l| ≤ |δ| * x := by
    dsimp [d]
    rw [mul_div_assoc, rpow_div_self hlp, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hlp.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (abs_nonneg _)
  have hSlope : |logSlope f t/l| ≤ |C| * x := by
    rw [abs_div, abs_of_pos hlp, div_eq_mul_inv]
    have h := (hC t ht).trans (le_abs_self C)
    exact mul_le_mul h (by simpa only [one_div] using reciprocal_le_rpow hl ha'.le)
      (by positivity) (abs_nonneg _)
  have hKS : |2*k*S^2/l| ≤ 2*μ*x := by
    rw [abs_of_nonneg (by positivity), show 2*k*S^2/l = 2*(k/l)*S^2 by ring]
    have he : k/l = μ*x := by dsimp [k, x]; rw [mul_div_assoc, normalized_growth hlp]
    rw [he]
    calc _ ≤ 2*(μ*x)*1 := mul_le_mul_of_nonneg_left hSd (by positivity)
      _ = _ := by ring
  have hR : |R| ≤ 1 := by
    dsimp [R]
    rw [sub_div, sub_div]
    calc _ ≤ |2*k*S^2/l-d/l| + |logSlope f t/l| := abs_sub _ _
      _ ≤ |2*k*S^2/l| + |d/l| + |logSlope f t/l| := add_le_add_left (abs_sub _ _) _
      _ ≤ 1 := by linarith [hD, hSlope, hKS]
  have hRS : (R*S)^2 ≤ S^2 := by
    rw [mul_pow]
    have hh : R^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hR 2
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (one_mul _)
  let C₀ := min (m^2) 1
  have hC₀ : 0 ≤ C₀ := le_min (sq_nonneg _) zero_le_one
  have hcos : m^2*U^2 ≤ (f t^2*U)^2 := by
    rw [mul_pow]; gcongr; exact hlo t
  have hmix : (f t^2*U)^2 ≤ 2*(W^2+S^2) := by
    have h := sq_nonneg (W+R*S)
    have he : f t^2*U = W-R*S := by dsimp [W]; ring
    rw [he]
    nlinarith only [h, hRS]
  have hquad : C₀ / 3 ≤ S^2+W^2 := by
    have H₁ := mul_le_mul_of_nonneg_right (min_le_left (m^2) 1) (sq_nonneg U)
    have H₂ := mul_le_mul_of_nonneg_right (min_le_right (m^2) 1) (sq_nonneg S)
    have H₃ : S^2+U^2 = 1 := Real.sin_sq_add_cos_sq _
    have H₄ : C₀*S^2+C₀*U^2 = C₀ := by rw [← mul_add,H₃,mul_one]
    linarith [sq_nonneg W]
  let E := exp (2*k*sinIntegral f l t-d*t)
  let D := f 0*f t
  have hDpos : 0 < D := mul_pos (hpf 0) (hpf t)
  have hDQ : D ≤ Q := by
    dsimp [D]
    nlinarith only [hhi 0, hhi t, sq_nonneg (f 0-f t)]
  have hEnergy : (E/D)^2*(S^2+W^2) ≤
      modeEnergy l (resonantOrbit f l k d t).1 (resonantOrbit f l k d t).2 := by
    let z := resonantOrbit f l k d t
    calc
      (E/D)^2*(S^2+W^2) = l^2*z.1^2+z.2^2 := by
        dsimp [z, resonantOrbit, R, W, S, U, E, D]
        field_simp [hlp.ne', (hpf 0).ne', (hpf t).ne']
      _ ≤ modeEnergy l z.1 z.2 := by
        unfold modeEnergy
        gcongr
        linarith
  calc
    _ ≤ (E/Q)^2*(C₀/3) := by
      rw [div_pow, ← Real.exp_nat_mul]
      have he : μ*l^(1-α)*t - 2*d*t ≤ (2:ℝ)*(2*k*sinIntegral f l t-d*t) := by
        change k*t - 2*d*t ≤ _
        nlinarith only [mul_le_mul_of_nonneg_left (hS t ht) hk.le]
      change C₀ / (3*Q^2) * exp (k*t-2*d*t) ≤ _
      have hf' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
        (show 0 ≤ C₀/(3*Q^2) by positivity)
      calc
        _ ≤ C₀/(3*Q^2) * exp (2*(2*k*sinIntegral f l t-d*t)) := hf'
        _ = _ := by push_cast; field_simp [hQ.ne']
    _ ≤ (E/D)^2*(S^2+W^2) := by
      have hE : E/Q ≤ E/D := div_le_div_of_nonneg_left (exp_pos _).le hDpos hDQ
      exact mul_le_mul (pow_le_pow_left₀ (by dsimp [E]; positivity) hE _) hquad (by positivity) (by positivity)
    _ ≤ _ := hEnergy

/- The correction is held constant outside the time interval where the resonant orbit is used. -/
set_option maxHeartbeats 1800000 in
private theorem activation {lower upper α H δ σ radius a b : ℝ}
    (hl : 0 < lower) (hlu : lower < upper) (ha : 0 < α) (ha' : α < 1)
    (hH : 0 < H) (hσ : 2 * σ < 1 - α)
    (ht : 32 * upper ^ ((1 + α) / 2) / H * radius < a)
    (hapos : 0 < a) (hab : a ≤ b) (c : Speed lower upper α H) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∃ c' : Speed lower upper α H, dist c' c < ε ∧
      ∀ t ∈ Icc a b, M < weightedEnergy α radius l (orbit c'.val l (δ * l ^ (2 * σ)) t) := by
  have hu : 0 < upper := hl.trans hlu
  have hb : 0 ≤ b := hapos.le.trans hab
  obtain ⟨g, η, K, L, hg, hη, hK, hKH, hL, hgRange, hgHold, hgLip, hgClose⟩ :=
    smooth_near hlu ha hH hε c
  have hgPos (t : ℝ) : 0 < g t := by linarith [(hgRange t).1]
  let f := fun t => (g t) ^ (1 / 4 : ℝ)
  have hf : ContDiff ℝ 3 f := hg.rpow_const_of_ne fun t => (hgPos t).ne'
  have hfPos (t : ℝ) : 0 < f t := Real.rpow_pos_of_pos (hgPos t) _
  have hf4 (t : ℝ) : f t ^ 4 = g t := by
    dsimp [f]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hgPos t).le]
    norm_num
  let Q := sqrt upper
  let m := sqrt lower
  have hQ : 0 < Q := sqrt_pos.2 hu
  have hm : 0 < m := sqrt_pos.2 hl
  have hQ2 : Q^2 = upper := sq_sqrt hu.le
  have hm2 : m^2 = lower := sq_sqrt hl.le
  have hf2 (t : ℝ) : (f t ^ 2)^2 = g t := by rw [← pow_mul]; exact hf4 t
  have hlo (t : ℝ) : m ≤ f t^2 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (sq_nonneg (f t))
    rw [hm2, hf2]; linarith [(hgRange t).1]
  have hhi (t : ℝ) : f t^2 ≤ Q := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hQ.le
    rw [hQ2, hf2]; linarith [(hgRange t).2]
  have hfOne : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hp : ContDiff ℝ 2 (logSlope f) := by
    have hdf : ContDiff ℝ 2 (deriv f) := by
      have hthree : (2 : WithTop ℕ∞) + 1 = 3 := by decide
      exact ContDiff.deriv' (by rw [hthree]; exact hf)
    exact hdf.div (hf.of_le (by norm_num)) (fun t => (hfPos t).ne')
  let μ := H / (16*upper ^ ((1+α)/2))
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hQa : Q*Q^α = upper ^ ((1+α)/2) := by
    dsimp [Q]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    congr 1
    ring
  have htime : 2*radius < μ*a := by
    have he : 32 * upper ^ ((1+α)/2) / H * radius * μ = 2*radius := by
      dsimp [μ]; field_simp [hH.ne', (Real.rpow_pos_of_pos hu _).ne']; ring
    have H₀ := mul_lt_mul_of_pos_right ht hμ
    rwa [he, mul_comm a] at H₀
  let γ := (μ*a-2*radius)/2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let θ := (H/(4*(L+1)))^(1/(1-α))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθL : L*θ^(1-α) ≤ H/4 := by
    have hθ' : θ^(1-α) = H/(4*(L+1)) := by
      dsimp [θ]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 1-α ≠ 0), Real.rpow_one]
    rw [hθ']
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 4*(L+1) by positivity)).2
    nlinarith only [hL, hH]
  let E := min (min η (ε/4)) ((H-K)*θ^α/2)
  have hE : 0 < E := lt_min (lt_min hη (by positivity)) (by positivity)
  have hsmall : ∀ᶠ l : ℝ in atTop, 6*μ*Q*l^(-α) < E := eventually_scaled_rpow_lt ha hE
  have hcor : Tendsto (fun l : ℝ => 2*|δ| * b*l^(2*σ-(1-α)) + 2/(log (2+l))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun l : ℝ => l^(2*σ-(1-α))) atTop (𝓝 0) := by
      rw [show 2*σ-(1-α) = -((1-α)-2*σ) by ring]
      exact tendsto_rpow_neg_atTop (by linarith)
    have h₂ : Tendsto (fun l : ℝ => log (2+l)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_atTop_mono (fun l : ℝ => show l ≤ 2+l by linarith) tendsto_id)
    have h₃ := (tendsto_inv_atTop_zero.comp h₂).const_mul 2
    simpa only [Function.comp_apply, mul_zero, add_zero, div_eq_mul_inv] using
      (h₁.const_mul (2*|δ| * b)).add h₃
  have hcor' : ∀ᶠ l : ℝ in atTop, 2*|δ| * b*l^(2*σ-(1-α)) + 2/log (2+l) < γ :=
    hcor.eventually (gt_mem_nhds hγ)
  let C := min (m^2) 1 / (3*Q^2)
  have hC : 0 < C := div_pos (lt_min (by positivity) zero_lt_one) (by positivity)
  have htail : ∀ᶠ l : ℝ in atTop, M < C*exp (γ*l^(1-α)) := by
    have H₁ : Tendsto (fun l : ℝ => γ*l^(1-α)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr ha')).const_mul_atTop hγ
    have H₂ := (Real.tendsto_exp_atTop.comp H₁).const_mul_atTop hC
    exact H₂.eventually (eventually_gt_atTop M)
  filter_upwards [eventually_ge_atTop (1:ℝ), hsmall, hcor', htail,
      modulation_bounds hf.continuous hQ hμ ha ha' hσ hhi (hfOne.pow 2) hp,
      resonant_energy hfOne hfPos hp.continuous hm hQ hμ ha ha' hσ hlo hhi hapos hab] with
    l hl₁ hsmall hcor htail hmod henergy
  have hlp : 0 < l := zero_lt_one.trans_le hl₁
  let k := μ*l^(1-α)
  let d := δ*l^(2*σ)
  let A := 6*μ*Q*l^(-α)
  have hA : 0 < A := by dsimp [A]; positivity
  have hclip : (0 : ℝ) ≤ b := hb
  let clip := projIcc 0 b hclip
  let v := fun t => modulation f l k d (clip t).val
  have hv (t : ℝ) : |v t| ≤ A := (hmod _ (clip t).property).choose_spec.2.1
  have hvLip (s t : ℝ) : |v s-v t| ≤ 2*A*(l*Q)*|s-t| := by
    have hlip := hmod.lipschitz (by positivity : 0 ≤ 12*μ*Q^2*l^(-α)*l)
    have H₁ := hlip.dist_le_mul _ (clip s).property _ (clip t).property
    have H₂ := (LipschitzWith.projIcc hclip).dist_le_mul s t
    change dist (clip s).val (clip t).val ≤ (↑(1 : ℝ≥0) : ℝ)*dist s t at H₂
    rw [NNReal.coe_one, one_mul] at H₂
    change dist (v s) (v t) ≤ (12*μ*Q^2*l^(-α)*l)*dist (clip s).val (clip t).val at H₁
    have H₃ := H₁.trans (mul_le_mul_of_nonneg_left H₂ (by positivity))
    change dist (v s) (v t) ≤ (12*μ*Q^2*l^(-α)*l)*dist s t at H₃
    rw [Real.dist_eq, Real.dist_eq] at H₃
    convert H₃ using 1
    dsimp [A]; ring
  have hvH : HolderBound α (3*H/4) v := by
    have h := clipped_holder ha ha' hA.le (mul_pos hlp hQ) hv hvLip
    have he : 2*A*(l*Q)^α = 3*H/4 := by
      dsimp [A]
      rw [Real.mul_rpow hlp.le hQ.le, Real.rpow_neg hlp.le]
      have hn : l^α ≠ 0 := (Real.rpow_pos_of_pos hlp _).ne'
      calc _ = 12*μ*(Q*Q^α) := by field_simp [hn]; ring
        _ = _ := by rw [hQa]; dsimp [μ]; field_simp [(Real.rpow_pos_of_pos hu _).ne']; ring
    rwa [he] at h
  let y := fun t => g t + v t
  have hyB (t : ℝ) : lower ≤ y t ∧ y t ≤ upper := by
    have hv' := abs_le.mp (hv t)
    have hAη : A ≤ η := hsmall.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hgg := hgRange t
    dsimp [y]
    constructor <;> linarith [hv'.1,hv'.2,hgg.1,hgg.2]
  have hyH : HolderBound α H y := by
    intro s t
    by_cases hst : s = t
    · subst t; simp [Real.zero_rpow ha.ne']
    have hdist : 0 < |s-t| := abs_pos.2 (sub_ne_zero.mpr hst)
    have H₁ : |y s-y t| ≤ |g s-g t| + |v s-v t| := by
      dsimp [y]
      rw [show g s + v s - (g t+v t) = (g s-g t)+(v s-v t) by ring]
      exact abs_add_le ..
    by_cases hst' : |s-t| ≤ θ
    · have hG : |g s-g t| ≤ H/4*|s-t| ^α := by
        refine (hgLip s t).trans ?_
        have he : |s-t| = |s-t| ^ (1-α)*|s-t| ^ α := by
          rw [← Real.rpow_add hdist, show 1-α+α = 1 by ring, Real.rpow_one]
        conv_lhs => rw [he]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdist.le hst' (sub_nonneg.mpr ha'.le)) hL).trans hθL)
          (by positivity)
      linarith [hvH s t]
    · have hs : θ^α ≤ |s-t| ^α := Real.rpow_le_rpow hθ.le (le_of_not_ge hst') ha.le
      have H₂ : 2*A ≤ (H-K)*|s-t| ^α := by
        have hs' : A ≤ (H-K)*θ^α/2 := hsmall.le.trans (min_le_right _ _)
        linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hKH.le)]
      have H₃ := (abs_sub (v s) (v t)).trans (add_le_add (hv s) (hv t))
      linarith [hgHold s t]
  have hyCont : Continuous y := by
    apply hg.continuous.add
    have H' := (hmod.lipschitz (by positivity : 0 ≤ 12*μ*Q^2*l^(-α)*l)).continuousOn
    exact H'.comp_continuous (continuous_subtype_val.comp (continuous_projIcc : Continuous clip))
      (fun t => (clip t).property)
  let c₀ : BoundedContinuousFunction HalfLine ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => y t.val)
      (hyCont.comp continuous_subtype_val) upper (fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hl.le.trans (hyB t.val).1)]
        exact (hyB t.val).2)
  let c' : Speed lower upper α H := ⟨c₀, fun t => hyB t.val, fun s t => hyH s.val t.val⟩
  refine ⟨c', ?_, ?_⟩
  · change dist c₀ c.val < ε
    apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (show 0 ≤ 3*ε/4 by positivity)).2 ?_) (by linarith)
    intro t
    rw [Real.dist_eq]
    change |y t.val - c.val t| ≤ _
    rw [← extendSpeed_eq _ t.property]
    have hAε : A ≤ ε/4 := hsmall.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    dsimp [y]
    rw [show g t.val+v t.val-extendSpeed c.val t.val = (g t.val-extendSpeed c.val t.val)+v t.val by ring]
    exact (abs_add_le ..).trans (by linarith [hgClose t.val, hv t.val])
  · have hEq (t : ℝ) (ht' : t ∈ Icc 0 b) : extendSpeed c₀ t = f t^4 + modulation f l k d t := by
      rw [extendSpeed_eq _ ht'.1]
      change g t + modulation f l k d (clip t).val = _
      rw [hf4, show (clip t).val = t from congrArg Subtype.val (projIcc_of_mem hclip ht')]
    have hder (t : ℝ) (ht' : t ∈ Icc 0 b) :=
      resonantOrbit_deriv (hfOne.differentiable one_ne_zero) (hp.differentiable (by norm_num))
        (fun s => (hfPos s).ne') hlp.ne' k d t
    have hODE (t : ℝ) (ht' : t ∈ Icc 0 b) : HasDerivAt (resonantOrbit f l k d)
        (wave c₀ l d t (resonantOrbit f l k d t)) t := by
      rw [wave_eval, hEq t ht']
      exact hder t ht'
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 b)
      (continuous_wave c₀ l d).continuousOn
    have huniq : EqOn (orbit c₀ l d) (resonantOrbit f l k d) (Icc 0 b) := by
      apply ODE_solution_unique_of_mem_Icc_right (v := fun t => wave c₀ l d t) (s := fun _ => univ)
        (K := B.toNNReal)
      · intro t ht'
        apply LipschitzWith.lipschitzOnWith
        refine (wave c₀ l d t).lipschitz.weaken ?_
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hB t ⟨ht'.1, ht'.2.le⟩).trans (Real.le_coe_toNNReal _)
      · exact HasDerivAt.continuousOn (fun t _ => orbit_deriv c₀ l d t)
      · exact fun t _ => (orbit_deriv c₀ l d t).hasDerivWithinAt
      · exact fun _ _ => trivial
      · exact HasDerivAt.continuousOn hODE
      · exact fun t ht' => (hODE t ⟨ht'.1, ht'.2.le⟩).hasDerivWithinAt
      · exact fun _ _ => trivial
      · rw [orbit_zero, resonantOrbit_zero (hfPos 0).ne' hlp.ne']
    intro t ht'
    change M < weightedEnergy α radius l (orbit c₀ l d t)
    rw [huniq ⟨hapos.le.trans ht'.1,ht'.2⟩]
    have hpow : l^(2*σ-(1-α))*l^(1-α) = l^(2*σ) := by
      rw [← Real.rpow_add hlp]
      congr 1
      ring
    have hd : d*t ≤ |δ| * b*l^(2*σ) := by
      dsimp [d]
      have h := mul_le_mul (le_abs_self δ) ht'.2 (hapos.le.trans ht'.1) (abs_nonneg δ)
      convert mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hlp.le _) using 1 <;> first | rfl | ring
    have hexp : γ*l^(1-α) ≤ k*t-2*d*t-2*radius*l^(1-α)-2*l^(1-α)/log (2+l) := by
      have hth := mul_le_mul_of_nonneg_left ht'.1 (show 0 ≤ k by dsimp [k]; positivity)
      have H₀ := mul_le_mul_of_nonneg_right hcor.le (Real.rpow_nonneg hlp.le (1-α))
      have H₁ : (2*|δ| * b*l^(2*σ-(1-α))+2/log (2+l))*l^(1-α) =
          2*|δ| * b*l^(2*σ)+2*l^(1-α)/log (2+l) := by
        rw [add_mul, mul_assoc (2*|δ| * b), hpow]
        ring
      rw [H₁] at H₀
      dsimp [k] at hth ⊢
      have H₂ : μ*a = 2*γ+2*radius := by dsimp [γ]; ring
      rw [mul_assoc, mul_comm (l^(1-α)) a, ← mul_assoc, H₂, add_mul] at hth
      linarith
    unfold weightedEnergy
    refine htail.trans_le ?_
    calc C * exp (γ*l^(1-α)) ≤
        C * exp (k*t-2*d*t-2*radius*l^(1-α)-2*l^(1-α)/log (2+l)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) hC.le
      _ = C * exp (k*t-2*d*t) * exp (-2*radius*l^(1-α)-2*l^(1-α)/log (2+l)) := by
        rw [mul_assoc C, ← exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (henergy t ht') (exp_pos _).le

private theorem open_forall_compact {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [CompactSpace T] {W : X × T → ℝ} (hW : Continuous W) (r : ℝ) :
    IsOpen {x | ∀ t, r < W (x,t)} := by
  have hclosed : IsClosed (Prod.fst '' {p | W p ≤ r}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hW continuous_const)
  convert hclosed.isOpen_compl using 1
  ext x
  constructor
  · intro hx hImg
    obtain ⟨⟨y,t⟩, hy, rfl⟩ := hImg
    exact (not_le_of_gt (hx t)) hy
  · intro hx t
    exact lt_of_not_ge (fun h => hx ⟨(x,t), h, rfl⟩)

private theorem open_forall_interval {X : Type*} [TopologicalSpace X] {a b r : ℝ}
    (ha : 0 ≤ a) {F : X × HalfLine → ℝ} (hF : Continuous F) :
    IsOpen {x | ∀ t (ht : t ∈ Icc a b), r < F (x, ⟨t, ha.trans ht.1⟩)} := by
  let T := Icc a b
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let j : T → HalfLine := fun t => ⟨t.val, ha.trans t.property.1⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let J : X × T → X × HalfLine := fun p => (p.1, j p.2)
  have hJ : Continuous J := continuous_fst.prodMk (hj.comp continuous_snd)
  have hW : Continuous (F ∘ J) := hF.comp hJ
  have hopen := open_forall_compact hW r
  have heq : {x | ∀ t (ht : t ∈ Icc a b), r < F (x, ⟨t, ha.trans ht.1⟩)} =
      {x | ∀ t : T, r < (F ∘ J) (x,t)} := by
    ext x
    exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t,ht⟩⟩
  rwa [heq]

/- Compact time intervals and mode index thresholds give a countable intersection. -/
set_option maxHeartbeats 1500000 in
private theorem critical_loss (freq : ℕ → ℝ) (hf : Tendsto freq atTop atTop)
    {lower upper α H δ σ radius : ℝ}
    (hl : 0 < lower) (hlu : lower < upper) (ha : 0 < α) (ha' : α < 1)
    (hH : 0 < H) (hσ : 2 * σ < 1 - α) (hr : 0 < radius) :
    let cutoff := 32 * upper ^ ((1 + α) / 2) / H * radius
    ∃ O : ℕ → Set (Speed lower upper α H), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      (⋂ i, O i) ⊆ {c | HasCriticalLoss freq c.val δ σ α radius cutoff} := by
  classical
  dsimp only
  let cutoff := 32 * upper ^ ((1 + α) / 2) / H * radius
  have huPos : 0 < upper := hl.trans hlu
  have hcut : 0 < cutoff := by dsimp [cutoff]; positivity
  let a := fun n : ℕ => cutoff + 1 / ((n : ℝ) + 1)
  let b := fun n : ℕ => cutoff + (n : ℝ) + 1
  let weight := fun n : ℕ => (1 / 2 : ℝ) ^ n
  have hw (n : ℕ) : 0 < weight n := by dsimp [weight]; positivity
  have haCut (n : ℕ) : cutoff < a n := by
    change cutoff < cutoff + 1 / ((n : ℝ) + 1)
    exact lt_add_of_pos_right _ (by positivity)
  have hab (n : ℕ) : a n ≤ b n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h₁ : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    dsimp [a, b]; linarith
  let d := fun i => δ * (freq i) ^ (2 * σ)
  let W := fun (c : Speed lower upper α H) i t =>
    weightedEnergy α radius (freq i) (orbit c.val (freq i) (d i) t)
  let G := fun n i => {c : Speed lower upper α H |
    ∀ t ∈ Icc (a n) (b n), 1 / weight n ^ 2 < W c i t}
  have hG (n i : ℕ) : IsOpen (G n i) := by
    let Z : Speed lower upper α H × HalfLine → Phase := fun p =>
      orbit p.1.val (freq i) (d i) p.2.val
    let F : Speed lower upper α H × HalfLine → ℝ := weightedEnergy α radius (freq i) ∘ Z
    have hZ : Continuous Z := continuous_orbit hl.le huPos.le (freq i) (d i)
    have hF : Continuous F := (continuous_weightedEnergy α radius (freq i)).comp hZ
    have hOpen := open_forall_interval (b := b n) (r := 1 / weight n ^ 2)
      (hcut.trans (haCut n)).le hF
    exact hOpen
  let O := fun n : ℕ => ⋃ m : ℕ, G n.unpair.1 (m + n.unpair.2)
  refine ⟨O, fun n => ⟨isOpen_iUnion (fun m => hG n.unpair.1 (m + n.unpair.2)), ?_⟩, ?_⟩
  · rw [Metric.dense_iff]
    intro c ε hε
    have hlarge := hf.eventually (activation (δ := δ) hl hlu ha ha' hH hσ (haCut n.unpair.1)
      (hcut.trans (haCut n.unpair.1)) (hab n.unpair.1) c hε (1 / weight n.unpair.1 ^ 2))
    obtain ⟨i, hi, c', hc', hW'⟩ := ((eventually_ge_atTop n.unpair.2).and hlarge).exists
    refine ⟨c', hc', mem_iUnion.mpr ⟨i - n.unpair.2, ?_⟩⟩
    rwa [Nat.sub_add_cancel hi]
  · intro c hc
    have pick (n k : ℕ) : ∃ i, k ≤ i ∧ c ∈ G n i := by
      have hm : c ∈ O (Nat.pair n k) := mem_iInter.mp hc _
      simp only [O, Nat.unpair_pair] at hm
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      exact ⟨i + k, Nat.le_add_left _ _, hi⟩
    choose next hnext using pick
    let idx : ℕ → ℕ := fun n => Nat.rec (next 0 0) (fun n i => next (n+1) (i+1)) n
    have hidx : StrictMono idx := strictMono_nat_of_lt_succ fun n => (hnext (n+1) (idx n+1)).1
    have hgidx (n : ℕ) : c ∈ G n (idx n) := by
      cases n with
      | zero => exact (hnext 0 0).2
      | succ n => exact (hnext (n+1) (idx n+1)).2
    let amplitude := Function.extend idx
      (fun n => weight n * exp (-radius * (freq (idx n)) ^ (1 - α))) (fun _ => 0)
    have hamp (n : ℕ) : amplitude (idx n) =
        weight n * exp (-radius * (freq (idx n)) ^ (1 - α)) :=
      hidx.injective.extend_apply _ _ _
    let z := fun i t => orbit c.val (freq i) (d i) t
    let u := fun i t => amplitude i * (z i t).1
    let v := fun i t => amplitude i * (z i t).2
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro i t
      have hz := orbit_deriv c.val (freq i) (d i) t.val
      rw [wave_eval, extendSpeed_eq _ t.property] at hz
      have hu := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hz
      have hv := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hz
      constructor
      · exact ((hu.const_mul (amplitude i)).hasDerivWithinAt)
      · convert (hv.const_mul (amplitude i)).hasDerivWithinAt using 1 <;> try rfl
        change -(2 * δ * (freq i) ^ (2*σ) * (amplitude i * (z i t.val).2) +
          c.val t * (freq i)^2 * (amplitude i * (z i t.val).1)) =
          amplitude i * (-(2 * d i * (z i t.val).2 + c.val t * (freq i)^2 * (z i t.val).1))
        dsimp only [d]
        ring
    · let F := fun i => modeEnergy (freq i) (u i 0) (v i 0) *
        exp (2 * radius * (freq i) ^ (1 - α))
      change Summable F
      apply (hidx.injective.summable_iff (f := F) (fun i hi => ?_)).1
      · have heq : F ∘ idx = fun n => (1 / 4 : ℝ) ^ n := by
          funext n
          simp only [Function.comp_apply, F, u, v, z, orbit_zero,
            mul_zero, mul_one, modeEnergy, zero_pow (by decide : 2 ≠ 0), zero_add, hamp, mul_pow]
          rw [← exp_nat_mul, mul_assoc, ← exp_add]
          rw [show (↑(2 : ℕ) : ℝ) * (-radius * freq (idx n) ^ (1 - α)) +
            2 * radius * freq (idx n) ^ (1 - α) = 0 by push_cast; ring, exp_zero, mul_one]
          change ((1/2 : ℝ)^n)^2 = _
          rw [← pow_mul, mul_comm n, pow_mul]
          norm_num
        rw [heq]
        exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
      · have hzA : amplitude i = 0 := Function.extend_apply' _ _ _ hi
        simp [F, u, v, hzA, modeEnergy]
    · intro t ht hsum
      have hlim := hsum.tendsto_atTop_zero.comp hidx.tendsto_atTop
      have hlt : ∀ᶠ n : ℕ in atTop,
          modeEnergy (freq (idx n)) (u (idx n) t.val) (v (idx n) t.val) *
            exp (-2 * (freq (idx n)) ^ (1 - α) / log (2 + freq (idx n))) < 1 :=
        hlim.eventually (gt_mem_nhds zero_lt_one)
      have hta : ∀ᶠ n : ℕ in atTop, a n < t.val := by
        have hlimA : Tendsto a atTop (𝓝 cutoff) := by
          simpa [a] using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact hlimA.eventually (gt_mem_nhds ht)
      have htb : ∀ᶠ n : ℕ in atTop, t.val ≤ b n := by
        have hlimB : Tendsto b atTop atTop := by
          exact tendsto_atTop_mono (fun n => show ((n : ℕ) : ℝ) ≤ b n from by
            dsimp [b]; linarith) tendsto_natCast_atTop_atTop
        exact hlimB.eventually (eventually_ge_atTop t.val)
      obtain ⟨n, hn₁, hn₂, hn₃⟩ := (hlt.and (hta.and htb)).exists
      have hlarge := hgidx n t.val ⟨hn₂.le, hn₃⟩
      have hscale : modeEnergy (freq (idx n)) (u (idx n) t.val) (v (idx n) t.val) *
          exp (-2 * (freq (idx n)) ^ (1 - α) / log (2 + freq (idx n))) =
            weight n ^ 2 * W c (idx n) t.val := by
        let l := freq (idx n)
        let x := z (idx n) t.val
        let p := l ^ (1-α)
        let j := -2*p/log (2+l)
        change modeEnergy l (amplitude (idx n)*x.1) (amplitude (idx n)*x.2) * exp j =
          weight n^2 * (modeEnergy l x.1 x.2 * exp (-2*radius*p-2*p/log (2+l)))
        rw [show -2*radius*p-2*p/log (2+l) = -2*radius*p+j by dsimp [j]; ring]
        have hmul (A : ℝ) : modeEnergy l (A*x.1) (A*x.2) = A^2 * modeEnergy l x.1 x.2 := by
          unfold modeEnergy; ring
        rw [hmul, hamp n]
        change (weight n * exp (-radius*p))^2 * modeEnergy l x.1 x.2 * exp j = _
        have he : exp (-2*radius*p+j) = exp (-radius*p)^2*exp j := by
          rw [← exp_nat_mul, ← exp_add]
          congr 1
          push_cast
          ring
        rw [he]
        ring
      rw [hscale] at hn₁
      have hf' := (div_lt_iff₀ (pow_pos (hw n) _)).1 hlarge
      linarith [mul_comm (weight n ^ 2) (W c (idx n) t.val)]

end
end OMA.CriticalLoss

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_10020.main := by
  intro freq _ _ hf lower upper α H δ σ radius hl hlu ha ha' hH _ _ hσ hr
  exact OMA.CriticalLoss.critical_loss freq hf hl hlu ha ha' hH hσ hr
