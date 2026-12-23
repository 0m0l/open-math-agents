import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H1.R1.H2
-- Credit: @para1lel

/-! Enclosing disk for critical values on a short arc, as in Zhang, arXiv:2611.12830.
For three points on the unit circle the cosine law factors over ℂ. The
factorization gives the obtuse angle opposite any longest chord shorter than √3. -/

open Polynomial Metric
open scoped ComplexConjugate

private lemma reverse_chord {z v : ℂ} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    conj (z-v) * z * v = v-z := by
  have hz' : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hv' : conj v * v = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hv]
    norm_num
  rw [map_sub]
  linear_combination v * hz' - z * hv'

private lemma chord_factor {z v w : ℂ} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |‖z-v‖^2 + ‖z-w‖^2 - ‖v-w‖^2| = ‖v+w‖ * ‖z-v‖ * ‖z-w‖ := by
  have he : ((↑(‖z-v‖^2 + ‖z-w‖^2 - ‖v-w‖^2 : ℝ) : ℂ) * (z*v*w)) =
      -(v+w) * (z-v) * (z-w) := by
    have hdiff : v-w = (z-w) - (z-v) := by ring
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.sq_norm, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self, hdiff, map_sub _ (z-w) (z-v)]
    linear_combination w * (z-w) * (reverse_chord hz hv) + v * (z-v) * (reverse_chord hz hw)
  simpa only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hz, hv, hw, mul_one]
    using congrArg norm he

private lemma chord_disk {v w z : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hs : 1 < ‖v+w‖) (h₁ : ‖z-v‖ ≤ ‖v-w‖) (h₂ : ‖z-w‖ ≤ ‖v-w‖) :
    ‖z - (v+w)/2‖ ≤ ‖v-w‖/2 := by
  have hsq : ‖z-v‖^2 + ‖z-w‖^2 ≤ ‖v-w‖^2 := by
    by_contra! h
    have he := chord_factor hz hv hw
    rw [abs_of_pos (sub_pos.mpr h), mul_assoc] at he
    have hup : ‖z-v‖^2 + ‖z-w‖^2 - ‖v-w‖^2 ≤ ‖z-v‖ * ‖z-w‖ := by
      rcases le_total ‖z-v‖ ‖z-w‖ with hle | hle
      · linarith only [pow_le_pow_left₀ (norm_nonneg _) h₂ 2,
          mul_le_mul_of_nonneg_left hle (norm_nonneg (z-v))]
      · linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,
          mul_le_mul_of_nonneg_left hle (norm_nonneg (z-w))]
    have hp := (sub_pos.mpr h).trans_le hup
    linarith only [he, hup, mul_lt_mul_of_pos_right hs hp]
  have hp := parallelogram_law_with_norm ℂ (z-w) (z-v)
  rw [show z-w+(z-v) = 2*(z-(v+w)/2) by ring, show z-w-(z-v) = v-w by ring,
    norm_mul, Complex.norm_ofNat] at hp
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  linarith only [hsq,hp]

private lemma enclose {S : Set ℂ} (hfin : S.Finite) (hu : ∀ v ∈ S, ‖v‖ = 1)
    (hsmall : diam S / 2 ≤ 4/5) :
    ∃ c : ℂ, ‖c‖^2 + (diam S / 2)^2 = 1 ∧ ∀ z ∈ S, ‖z-c‖ ≤ diam S / 2 := by
  rcases S.eq_empty_or_nonempty with he | hne
  · subst S
    exact ⟨1, by simp⟩
  obtain ⟨⟨v,w⟩, ⟨hv,hw⟩, hmax⟩ := (hfin.isCompact.prod hfin.isCompact).exists_isMaxOn
    (hne.prod hne) (continuous_fst.dist continuous_snd).continuousOn
  have he : diam S = ‖v-w‖ := by
    rw [← dist_eq_norm]
    apply le_antisymm _ (dist_le_diam_of_mem hfin.isBounded hv hw)
    exact diam_le_of_forall_dist_le dist_nonneg fun a ha b hb => hmax (a := (a,b)) ⟨ha,hb⟩
  rw [he] at hsmall ⊢
  have hp := parallelogram_law_with_norm ℂ v w
  rw [hu v hv, hu w hw] at hp
  have hs : 1 < ‖v+w‖ := by
    have hb : ‖v-w‖ ≤ 8/5 := by linarith
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2, norm_nonneg (v+w)]
  refine ⟨(v+w)/2, ?_, ?_⟩
  · rw [norm_div, Complex.norm_ofNat]
    linarith
  · intro z hz
    apply chord_disk (hu v hv) (hu w hw) (hu z hz) hs
    · rw [← he, ← dist_eq_norm]
      exact dist_le_diam_of_mem hfin.isBounded hz hv
    · rw [← he, ← dist_eq_norm]
      exact dist_le_diam_of_mem hfin.isBounded hz hw

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro n hn q _ hd hu δ hδ hs
  subst δ
  have hne : q.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  obtain ⟨c,hc,hball⟩ := enclose ((finite_setOfPred_isRoot hne).image q.eval)
    (by rintro _ ⟨z,hz,rfl⟩; exact hu z hz) hs
  exact ⟨c,hc,fun z hz => hball _ ⟨z,hz,rfl⟩⟩
