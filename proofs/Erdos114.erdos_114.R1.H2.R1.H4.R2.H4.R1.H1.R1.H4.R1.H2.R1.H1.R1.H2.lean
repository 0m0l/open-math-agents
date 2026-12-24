import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H1.R1.H2
-- Credit: @para1lel

/-! Enclosing disk for critical values on a short arc, as in Zhang, arXiv:2611.12830.
For three points on the unit circle the cosine law factors over ℂ. The
factorization gives the obtuse angle opposite any longest chord shorter than √3. -/

section
open Polynomial Metric
open scoped ComplexConjugate

private lemma enclose {S : Set ℂ} (hfin : S.Finite) (hu : ∀ v ∈ S, ‖v‖ = 1)
    (hsmall : diam S / 2 ≤ 4/5) :
    ∃ c : ℂ, ‖c‖^2 + (diam S / 2)^2 = 1 ∧ ∀ z ∈ S, ‖z-c‖ ≤ diam S / 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, by simp⟩
  obtain ⟨⟨v,w⟩, ⟨hv,hw⟩, hmax⟩ := (S ×ˢ S).exists_max_image (fun p => ‖p.1 - p.2‖)
    (hfin.prod hfin) (hne.prod hne)
  have he : diam S = ‖v-w‖ := le_antisymm (diam_le_of_forall_dist_le (norm_nonneg _)
    fun a ha b hb => (dist_eq_norm a b).trans_le (hmax (a,b) ⟨ha,hb⟩))
    ((dist_eq_norm v w).symm.trans_le (dist_le_diam_of_mem hfin.isBounded hv hw))
  have hp := parallelogram_law_with_norm ℂ v w
  rw [hu v hv, hu w hw] at hp
  rw [he] at hsmall ⊢
  refine ⟨(v+w)/2, by rw [norm_div, Complex.norm_ofNat]; linarith, fun z hz => ?_⟩
  have hs : 1 < ‖v+w‖ := by nlinarith [norm_nonneg (v+w), norm_nonneg (v-w)]
  have hq := parallelogram_law_with_norm ℂ (z-w) (z-v)
  rw [show z-w+(z-v) = 2*(z-(v+w)/2) by ring, show z-w-(z-v) = v-w by ring,
    norm_mul, Complex.norm_ofNat] at hq
  by_contra! h
  have hX : 0 < ‖z-v‖^2 + ‖z-w‖^2 - ‖v-w‖^2 := by nlinarith [norm_nonneg (v-w)]
  have h1 : ∀ x ∈ S, conj x * x = 1 := fun x hx => by simp [Complex.conj_mul', hu x hx]
  have he : ((‖z-v‖^2 + ‖z-w‖^2 - ‖v-w‖^2 : ℝ) : ℂ) * (z*v*w) = -(v+w) * (z-v) * (z-w) := by
    push_cast
    simp only [← Complex.conj_mul', map_sub]
    linear_combination v*w*(2*z-v-w)*h1 z hz + z*w*(w-z)*h1 v hv + z*v*(v-z)*h1 w hw
  replace he := congrArg norm he
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hu z hz, hu v hv, hu w hw,
    mul_one, abs_of_pos hX] at he
  nlinarith [show ‖z-v‖^2 + ‖z-w‖^2 - ‖v-w‖^2 ≤ ‖z-v‖ * ‖z-w‖ by
    nlinarith [norm_nonneg (z-v), norm_nonneg (z-w), hmax (z,v) ⟨hz,hv⟩, hmax (z,w) ⟨hz,hw⟩]]

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  rintro n hn q - hd hu _ rfl hs
  obtain ⟨c,hc,hball⟩ := enclose ((finite_setOfPred_isRoot (derivative_ne_zero.mpr
    (by omega))).image q.eval) (by rintro _ ⟨z,hz,rfl⟩; exact hu z hz) hs
  exact ⟨c,hc,fun z hz => hball _ ⟨z,hz,rfl⟩⟩

end
