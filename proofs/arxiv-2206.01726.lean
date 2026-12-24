import OMAStatements.S_arxiv_2206_01726
import Mathlib

-- Lemma distInductive of arXiv:2206.01726. With w_i = v_i - P_F v_i ∈ Fᗮ and c = ⟪w₁, w₂⟫:
-- dist(v₁, F) ≤ ‖w₁‖; dist(v₂, F₁)² ≤ ‖w₂‖² - c²/‖w₁‖² (the point P_F v₂ + (c/‖w₁‖²) w₁ of F₁);
-- every point of F₂ is f + t v₂, and ‖v₁ - f - t v₂‖² ‖w₂‖² ≥ ‖w₁ - t w₂‖² ‖w₂‖² ≥ ‖w₁‖²‖w₂‖² - c²;
-- ‖w₂‖ ≤ ‖v₂‖. Multiplying out gives dist(v₁,F) dist(v₂,F₁) ≤ dist(v₁,F₂) ‖v₂‖; the dimension
-- hypothesis gives v₂ ∉ F₁, so dist(v₂, F₁) > 0.

namespace OMA.Proof_arxiv_2206_01726

open Metric

lemma pyth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : Submodule ℝ E)
    {w g : E} (hw : w ∈ Fᗮ) (hg : g ∈ F) : ‖w + g‖ ^ 2 = ‖w‖ ^ 2 + ‖g‖ ^ 2 := by
  have h : inner ℝ w g = 0 := Submodule.inner_left_of_mem_orthogonal hg hw
  rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real h]

lemma gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Submodule ℝ E) (v₁ v₂ : E)
    (hdim : Module.finrank ℝ ↥(F ⊔ Submodule.span ℝ {v₁, v₂}) = Module.finrank ℝ F + 2) :
    infDist v₁ (F : Set E) ≤
      infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ E) : Set E) * ‖v₂‖ /
      infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ E) : Set E) := by
  set p := F.starProjection
  set w₁ := v₁ - p v₁ with hw₁
  set w₂ := v₂ - p v₂ with hw₂
  have m₁ : w₁ ∈ Fᗮ := F.sub_starProjection_mem_orthogonal v₁
  have m₂ : w₂ ∈ Fᗮ := F.sub_starProjection_mem_orthogonal v₂
  set c := inner ℝ w₁ w₂ with hc
  set F₁ : Submodule ℝ E := F ⊔ ℝ ∙ v₁
  set F₂ : Submodule ℝ E := F ⊔ ℝ ∙ v₂
  set A := infDist v₁ (F : Set E)
  set B := infDist v₂ (F₁ : Set E)
  set C := infDist v₁ (F₂ : Set E)
  have hA0 : 0 ≤ A := infDist_nonneg
  have hB0 : 0 ≤ B := infDist_nonneg
  have hC0 : 0 ≤ C := infDist_nonneg
  -- dist(v₁, F) ≤ ‖w₁‖
  have hA : A ≤ ‖w₁‖ := by
    have := infDist_le_dist_of_mem (x := v₁) (F.starProjection_apply_mem v₁)
    rwa [dist_eq_norm] at this
  -- ‖w₂‖ ≤ ‖v₂‖
  have hN : ‖w₂‖ ≤ ‖v₂‖ := by
    have h := pyth F m₂ (F.starProjection_apply_mem v₂)
    rw [hw₂, sub_add_cancel] at h
    nlinarith [norm_nonneg (v₂ - p v₂), norm_nonneg v₂, sq_nonneg ‖p v₂‖]
  -- v₂ ∉ F₁, so B > 0
  have hnot : v₂ ∉ F₁ := by
    intro hv
    have hle : F ⊔ Submodule.span ℝ {v₁, v₂} ≤ F₁ := by
      refine sup_le le_sup_left ?_
      rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
      · exact hv
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℝ F₁ ≤ Module.finrank ℝ F + Module.finrank ℝ (ℝ ∙ v₁) :=
      Submodule.finrank_add_le_finrank_add_finrank F _
    have h3 : Module.finrank ℝ (ℝ ∙ v₁) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({v₁} : Set E)
      simpa using this
    omega
  have hB : 0 < B := by
    have hcl : IsClosed (F₁ : Set E) := F₁.closed_of_finiteDimensional
    exact (hcl.notMem_iff_infDist_pos ⟨0, F₁.zero_mem⟩).1 hnot
  -- the lower bound for C
  have hC : ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - c ^ 2 ≤ C ^ 2 * ‖w₂‖ ^ 2 := by
    have hcl : IsClosed (F₂ : Set E) := F₂.closed_of_finiteDimensional
    obtain ⟨z, hz, hzd⟩ := hcl.exists_infDist_eq_dist ⟨0, F₂.zero_mem⟩ v₁
    rw [show C = dist v₁ z from hzd, dist_eq_norm]
    obtain ⟨f, hf, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have e : v₁ - (f + t • v₂) = (w₁ - t • w₂) + (p v₁ - f - t • p v₂) := by
      rw [hw₁, hw₂, smul_sub]; abel
    have hg : p v₁ - f - t • p v₂ ∈ F :=
      F.sub_mem (F.sub_mem (F.starProjection_apply_mem v₁) hf)
        (F.smul_mem t (F.starProjection_apply_mem v₂))
    have hm : w₁ - t • w₂ ∈ Fᗮ := Fᗮ.sub_mem m₁ (Fᗮ.smul_mem t m₂)
    rw [e, pyth F hm hg]
    have hn : ‖w₁ - t • w₂‖ ^ 2 = ‖w₁‖ ^ 2 - 2 * t * c + t ^ 2 * ‖w₂‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [hn]
    nlinarith [sq_nonneg (t * ‖w₂‖ ^ 2 - c), sq_nonneg ‖p v₁ - f - t • p v₂‖,
      sq_nonneg ‖w₂‖, mul_nonneg (sq_nonneg ‖p v₁ - f - t • p v₂‖) (sq_nonneg ‖w₂‖)]
  rw [le_div_iff₀ hB]
  rcases eq_or_lt_of_le (norm_nonneg w₁) with h0 | hpos
  · have : A = 0 := le_antisymm (h0 ▸ hA) hA0
    rw [this, zero_mul]; positivity
  -- the upper bound for B
  have hBu : B ^ 2 * ‖w₁‖ ^ 2 ≤ ‖w₂‖ ^ 2 * ‖w₁‖ ^ 2 - c ^ 2 := by
    set s := c / ‖w₁‖ ^ 2
    have hz : p v₂ + s • w₁ ∈ F₁ :=
      F₁.add_mem (Submodule.mem_sup_left (F.starProjection_apply_mem v₂))
        (F₁.smul_mem s (F₁.sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₁))
          (Submodule.mem_sup_left (F.starProjection_apply_mem v₁))))
    have h1 := infDist_le_dist_of_mem (x := v₂) hz
    rw [dist_eq_norm, show v₂ - (p v₂ + s • w₁) = w₂ - s • w₁ by rw [hw₂]; abel] at h1
    have h2 : B ^ 2 ≤ ‖w₂ - s • w₁‖ ^ 2 := pow_le_pow_left₀ hB0 h1 2
    have hn : ‖w₂ - s • w₁‖ ^ 2 = ‖w₂‖ ^ 2 - 2 * s * c + s ^ 2 * ‖w₁‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_comm]
      ring
    have hs : s * ‖w₁‖ ^ 2 = c := div_mul_cancel₀ _ (by positivity)
    rw [hn] at h2
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖w₁‖)
    nlinarith [hs]
  have key : (A * B) ^ 2 ≤ (C * ‖v₂‖) ^ 2 := by
    have hA2 : A ^ 2 ≤ ‖w₁‖ ^ 2 := pow_le_pow_left₀ hA0 hA 2
    have hN2 : ‖w₂‖ ^ 2 ≤ ‖v₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
    calc (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
      _ ≤ ‖w₁‖ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
      _ ≤ ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 - c ^ 2 := by linarith
      _ ≤ C ^ 2 * ‖w₂‖ ^ 2 := hC
      _ ≤ C ^ 2 * ‖v₂‖ ^ 2 := mul_le_mul_of_nonneg_left hN2 (sq_nonneg _)
      _ = (C * ‖v₂‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key

theorem main_proof : ∀ (k : ℕ) (F : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin k)),
    Module.finrank ℝ ↥(F ⊔ Submodule.span ℝ {v₁, v₂}) = Module.finrank ℝ F + 2 →
    Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) ≤
      Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) * ‖v₂‖ /
      Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) :=
  fun _ F v₁ v₂ h => gen F v₁ v₂ h

end OMA.Proof_arxiv_2206_01726

open OMA.Proof_arxiv_2206_01726 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main := main_proof
