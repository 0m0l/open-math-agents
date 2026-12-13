import OMAStatements.S_arxiv_2206_01726
import Mathlib

namespace OMA.X220601726
open Metric Module

theorem finL {k : ℕ} (F : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (x y : EuclideanSpace ℝ (Fin k))
    (hx : x ∈ F ⊔ ℝ ∙ y) : finrank ℝ ↥(F ⊔ Submodule.span ℝ {x, y}) ≤ finrank ℝ F + 1 := by
  have hle : F ⊔ Submodule.span ℝ {x, y} ≤ F ⊔ ℝ ∙ y := by
    refine sup_le le_sup_left ?_
    rw [Submodule.span_le]
    intro z hz
    rcases hz with rfl | hz
    · exact hx
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank F (ℝ ∙ y)
  have h3 : finrank ℝ ↥(ℝ ∙ y) ≤ 1 := by
    exact (finrank_span_le_card ({y} : Set (EuclideanSpace ℝ (Fin k)))).trans (by simp)
  omega

theorem nsq {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (s : ℝ) :
    ‖v - s • u‖ ^ 2 = ‖v‖ ^ 2 - 2 * s * @inner ℝ _ _ u v + s ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm]
  ring

theorem lb {k : ℕ} (F : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (x y w : EuclideanSpace ℝ (Fin k))
    (hw : w ∈ F ⊔ ℝ ∙ y) :
    ‖x - F.starProjection x‖ ^ 2 * ‖y - F.starProjection y‖ ^ 2 -
      (@inner ℝ _ _ (x - F.starProjection x) (y - F.starProjection y)) ^ 2 ≤
      ‖y - F.starProjection y‖ ^ 2 * dist x w ^ 2 := by
  obtain ⟨f, hf, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  set ux := x - F.starProjection x
  set uy := y - F.starProjection y
  have hg : F.starProjection x - f - c • F.starProjection y ∈ F :=
    F.sub_mem (F.sub_mem (F.starProjection_apply_mem x) hf)
      (F.smul_mem c (F.starProjection_apply_mem y))
  have hdec : x - (f + c • y) = (ux - c • uy) + (F.starProjection x - f - c • F.starProjection y) := by
    simp only [ux, uy, smul_sub]; abel
  have horth : @inner ℝ _ _ (ux - c • uy) (F.starProjection x - f - c • F.starProjection y) = 0 := by
    rw [inner_sub_left, real_inner_smul_left, Submodule.starProjection_inner_eq_zero _ _ hg,
      Submodule.starProjection_inner_eq_zero _ _ hg]
    ring
  have hD : ‖ux - c • uy‖ ^ 2 ≤ dist x (f + c • y) ^ 2 := by
    rw [dist_eq_norm, hdec, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖F.starProjection x - f - c • F.starProjection y‖]
  rw [nsq] at hD
  rw [real_inner_comm] at hD
  nlinarith [mul_le_mul_of_nonneg_left hD (sq_nonneg ‖uy‖),
    sq_nonneg (c * ‖uy‖ ^ 2 - @inner ℝ _ _ ux uy)]

theorem ub {k : ℕ} (F : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (x y : EuclideanSpace ℝ (Fin k))
    (hx : 0 < ‖x - F.starProjection x‖) :
    infDist x (F : Set (EuclideanSpace ℝ (Fin k))) ^ 2 *
        infDist y ((F ⊔ ℝ ∙ x : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
          Set (EuclideanSpace ℝ (Fin k))) ^ 2 ≤
      ‖x - F.starProjection x‖ ^ 2 * ‖y - F.starProjection y‖ ^ 2 -
        (@inner ℝ _ _ (x - F.starProjection x) (y - F.starProjection y)) ^ 2 := by
  set ux := x - F.starProjection x
  set uy := y - F.starProjection y
  set s := @inner ℝ _ _ ux uy / ‖ux‖ ^ 2
  have h1 : infDist x (F : Set (EuclideanSpace ℝ (Fin k))) ≤ ‖ux‖ := by
    have := infDist_le_dist_of_mem (x := x) (F.starProjection_apply_mem x)
    rwa [dist_eq_norm] at this
  have hmem : F.starProjection y + s • ux ∈ F ⊔ ℝ ∙ x := by
    refine Submodule.mem_sup.2 ⟨F.starProjection y - s • F.starProjection x,
      F.sub_mem (F.starProjection_apply_mem y) (F.smul_mem s (F.starProjection_apply_mem x)),
      s • x, Submodule.mem_span_singleton.2 ⟨s, rfl⟩, ?_⟩
    simp only [ux, smul_sub]; abel
  have h2 : infDist y ((F ⊔ ℝ ∙ x : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
      Set (EuclideanSpace ℝ (Fin k))) ≤ ‖uy - s • ux‖ := by
    have := infDist_le_dist_of_mem (x := y) hmem
    rw [dist_eq_norm] at this
    have e : y - (F.starProjection y + s • ux) = uy - s • ux := by simp only [uy]; abel
    rwa [e] at this
  have h3 : ‖ux‖ ^ 2 * ‖uy - s • ux‖ ^ 2 =
      ‖ux‖ ^ 2 * ‖uy‖ ^ 2 - (@inner ℝ _ _ ux uy) ^ 2 := by
    rw [nsq]
    have : ‖ux‖ ^ 2 ≠ 0 := by positivity
    simp only [s]
    field_simp
    ring
  rw [← h3]
  apply mul_le_mul (pow_le_pow_left₀ infDist_nonneg h1 2) (pow_le_pow_left₀ infDist_nonneg h2 2)
    (by positivity) (by positivity)

end OMA.X220601726

open OMA.X220601726 Metric Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main := by
  intro k F v₁ v₂ hdim
  set u1 := v₁ - F.starProjection v₁ with hu1
  set u2 := v₂ - F.starProjection v₂ with hu2
  set G := ‖u1‖ ^ 2 * ‖u2‖ ^ 2 - (@inner ℝ _ _ u1 u2) ^ 2 with hGdef
  have hG : 0 < G := by
    by_contra hG
    push Not at hG
    by_cases ha : ‖u1‖ = 0
    · have : v₁ ∈ F := by
        have h0 : u1 = 0 := norm_eq_zero.1 ha
        have : v₁ = F.starProjection v₁ := sub_eq_zero.1 h0
        rw [this]; exact F.starProjection_apply_mem v₁
      have := finL F v₁ v₂ (Submodule.mem_sup_left this)
      omega
    · have ha' : 0 < ‖u1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
      set s := @inner ℝ _ _ u1 u2 / ‖u1‖ ^ 2
      have h3 : ‖u1‖ ^ 2 * ‖u2 - s • u1‖ ^ 2 = G := by
        rw [nsq]
        have : ‖u1‖ ^ 2 ≠ 0 := by positivity
        simp only [s, hGdef]
        field_simp
        ring
      have h4 : ‖u2 - s • u1‖ ^ 2 ≤ 0 := by
        by_contra h5
        push Not at h5
        have : 0 < ‖u1‖ ^ 2 * ‖u2 - s • u1‖ ^ 2 := by positivity
        linarith
      have h5 : u2 - s • u1 = 0 := by
        have : ‖u2 - s • u1‖ = 0 := by nlinarith [norm_nonneg (u2 - s • u1)]
        exact norm_eq_zero.1 this
      have hmem : v₂ ∈ F ⊔ ℝ ∙ v₁ := by
        refine Submodule.mem_sup.2 ⟨F.starProjection v₂ - s • F.starProjection v₁,
          F.sub_mem (F.starProjection_apply_mem v₂) (F.smul_mem s (F.starProjection_apply_mem v₁)),
          s • v₁, Submodule.mem_span_singleton.2 ⟨s, rfl⟩, ?_⟩
        have e : v₂ = F.starProjection v₂ + s • u1 := by
          rw [← sub_eq_zero, ← h5]; simp only [u2]; abel
        conv_rhs => rw [e]
        simp only [u1, smul_sub]; abel
      have := finL F v₂ v₁ hmem
      rw [Set.pair_comm] at this
      omega
  have ha : 0 < ‖u1‖ := by
    by_contra h
    have h0 : ‖u1‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [hGdef, h0] at hG
    nlinarith [sq_nonneg (@inner ℝ _ _ u1 u2)]
  have hU := ub F v₁ v₂ ha
  have hcl1 : IsClosed (((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k)))) :
      Set (EuclideanSpace ℝ (Fin k))) := Submodule.closed_of_finiteDimensional _
  have hcl2 : IsClosed (((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k)))) :
      Set (EuclideanSpace ℝ (Fin k))) := Submodule.closed_of_finiteDimensional _
  obtain ⟨w1, hw1, hd1⟩ := hcl1.exists_infDist_eq_dist ⟨0, Submodule.zero_mem _⟩ v₁
  obtain ⟨w2, hw2, hd2⟩ := hcl2.exists_infDist_eq_dist ⟨0, Submodule.zero_mem _⟩ v₂
  have hL1 := lb F v₁ v₂ w1 hw1
  have hL2 := lb F v₂ v₁ w2 hw2
  rw [real_inner_comm] at hL2
  rw [← hd1] at hL1
  rw [← hd2] at hL2
  simp only [← hu1, ← hu2] at hU hL1 hL2
  set d1 := infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k)))
  set d3 := infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    Set (EuclideanSpace ℝ (Fin k)))
  set δ := infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    Set (EuclideanSpace ℝ (Fin k)))
  have hd3 : 0 < d3 := by
    by_contra hc
    have h0 : d3 = 0 := le_antisymm (not_lt.1 hc) infDist_nonneg
    rw [h0] at hL2
    nlinarith
  have hb : ‖u2‖ ^ 2 ≤ ‖v₂‖ ^ 2 := by
    have e : v₂ = u2 + F.starProjection v₂ := by simp only [u2]; abel
    have ho : @inner ℝ _ _ u2 (F.starProjection v₂) = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (F.starProjection_apply_mem v₂)
    have : ‖v₂‖ ^ 2 = ‖u2‖ ^ 2 + ‖F.starProjection v₂‖ ^ 2 := by
      conv_lhs => rw [e]
      rw [norm_add_sq_real, ho]; ring
    nlinarith [sq_nonneg ‖F.starProjection v₂‖]
  have hsq : (d1 * d3) ^ 2 ≤ (δ * ‖v₂‖) ^ 2 := by
    have hδ : 0 ≤ δ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hb hδ]
  have hfin : d1 * d3 ≤ δ * ‖v₂‖ := by
    have h0 : 0 ≤ δ * ‖v₂‖ := mul_nonneg infDist_nonneg (norm_nonneg _)
    nlinarith [mul_nonneg (infDist_nonneg (x := v₁) (s := (F : Set (EuclideanSpace ℝ (Fin k)))))
      hd3.le]
  rw [le_div_iff₀ hd3]
  exact hfin
