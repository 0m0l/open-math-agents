import OMAStatements.S_mo_51343
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_51343.Pf
open OMA.S_mo_51343 MeasureTheory Set

theorem ineq (c Cu Su Cv Sv K : ℝ) (hc : 1 ≤ c) (hK : 1 ≤ K) (hCv1 : 1 ≤ Cv) (hCvK : Cv ≤ K)
    (hSv : Sv ^ 2 = Cv ^ 2 - 1) (hSu : Su ^ 2 = Cu ^ 2 - 1) (hCu : 4 * K + 4 ≤ Cu) :
    1 / 2 ≤ -((((c - 1) * Sv + (c + 1) * Su) / 2) * (((c - 1) * Sv - (c + 1) * Su) / 2) /
      ((((c - 1) * Cv + (c + 1) * Cu) / 2) ^ 2 - 1)) := by
  obtain ⟨α, hα⟩ : ∃ α, α = c - 1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = c + 1 := ⟨_, rfl⟩
  rw [← hα, ← hβ]
  have hα0 : 0 ≤ α := by linarith
  have hβ2 : 2 ≤ β := by linarith
  have hαβ : α ≤ β := by linarith
  have hCu8 : 8 ≤ Cu := by linarith
  have hαCv0 : 0 ≤ α * Cv := mul_nonneg hα0 (by linarith)
  have hβCu16 : 16 ≤ β * Cu := by nlinarith
  have hW8 : 8 ≤ (α * Cv + β * Cu) / 2 := by linarith
  have hD : 0 < ((α * Cv + β * Cu) / 2) ^ 2 - 1 := by nlinarith
  rw [← neg_div, le_div_iff₀ hD]
  have hnum : -((α * Sv + β * Su) / 2 * ((α * Sv - β * Su) / 2)) =
      (β ^ 2 * (Cu ^ 2 - 1) - α ^ 2 * (Cv ^ 2 - 1)) / 4 := by
    rw [← hSu, ← hSv]; ring
  rw [hnum]
  have hCv2 : Cv ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by linarith) hCvK 2
  have hαCv2 : α ^ 2 * Cv ^ 2 ≤ α ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hCv2 (sq_nonneg α)
  have hαCv : α * Cv ≤ α * K := mul_le_mul_of_nonneg_left hCvK hα0
  have hWK : (α * Cv + β * Cu) ^ 2 ≤ (α * K + β * Cu) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hβCu : β * (4 * K + 4) ≤ β * Cu := mul_le_mul_of_nonneg_left hCu (by linarith)
  have hβCu0 : 0 ≤ β * Cu := by linarith
  have h1 : β * Cu * (β * (4 * K + 4)) ≤ β * Cu * (β * Cu) :=
    mul_le_mul_of_nonneg_left hβCu hβCu0
  have hβK : α * K ≤ β * K := mul_le_mul_of_nonneg_right hαβ (by linarith)
  have h2 : β * Cu * (α * K) ≤ β * Cu * (β * K) := mul_le_mul_of_nonneg_left hβK hβCu0
  have hKC : β * (4 * K + 4) * (β * K) ≤ β * Cu * (β * K) :=
    mul_le_mul_of_nonneg_right hβCu (by nlinarith)
  have hα2 : α ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hα0 hαβ 2
  have h4 : α ^ 2 * K ^ 2 ≤ β ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right hα2 (sq_nonneg K)
  have h5 : β * 16 ≤ β * (β * Cu) := mul_le_mul_of_nonneg_left hβCu16 (by linarith)
  have hK2 : 0 ≤ β ^ 2 * K := by positivity
  nlinarith

theorem kernel_eq (x : ℝ) (p : ℝ × ℝ) : kernel x p =
    -(-((((Real.cosh x - 1) * Real.sinh (p.1 + p.2) + (Real.cosh x + 1) * Real.sinh (p.1 - p.2)) / 2) *
      (((Real.cosh x - 1) * Real.sinh (p.1 + p.2) - (Real.cosh x + 1) * Real.sinh (p.1 - p.2)) / 2) /
      ((((Real.cosh x - 1) * Real.cosh (p.1 + p.2) + (Real.cosh x + 1) * Real.cosh (p.1 - p.2)) / 2) ^ 2
        - 1))) := by
  simp only [kernel, Real.cosh_sub, Real.sinh_sub, Real.cosh_add, Real.sinh_add]
  ring

/-- The linear change of variables `(a, b) ↦ (a + b, a - b)`. -/
noncomputable def Le : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.2 + p.1, p.1 - p.2)
  invFun q := ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  left_inv p := by ext <;> simp <;> ring
  right_inv q := by ext <;> simp <;> ring

theorem le_cosh (u : ℝ) : (u + 1) / 2 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  have := Real.add_one_le_exp u
  have := Real.exp_pos (-u)
  linarith

theorem strip_top (x y : ℝ) (hy : 0 < y) :
    (∫⁻ p in strip y, ENNReal.ofReal (-kernel x p)) = ⊤ := by
  set K := Real.cosh y with hKdef
  have hK : 1 ≤ K := Real.one_le_cosh y
  set S : Set (ℝ × ℝ) := Icc (-y) y ×ˢ Ici (8 * K + 8) with hSdef
  set R : Set (ℝ × ℝ) := ⇑(Le : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ⁻¹' S with hRdef
  have hRmeas : MeasurableSet R := by
    have hm : Measurable (fun p : ℝ × ℝ => (p.2 + p.1, p.1 - p.2)) := by fun_prop
    exact hm (measurableSet_Icc.prod measurableSet_Ici)
  have hRsub : R ⊆ strip y := by
    intro p hp
    have hp' : (p.2 + p.1, p.1 - p.2) ∈ S := hp
    exact ⟨hp'.1.1, hp'.1.2⟩
  have hbound : ∀ p ∈ R, ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (-kernel x p) := by
    intro p hp
    have hp' : (p.2 + p.1, p.1 - p.2) ∈ S := hp
    obtain ⟨⟨hv1, hv2⟩, hu⟩ := hp'
    simp only [mem_Ici] at hu
    apply ENNReal.ofReal_le_ofReal
    rw [kernel_eq, neg_neg]
    have hCu : 4 * K + 4 ≤ Real.cosh (p.1 - p.2) := by
      have := le_cosh (p.1 - p.2); linarith
    have hCvK : Real.cosh (p.1 + p.2) ≤ K := by
      rw [hKdef, Real.cosh_le_cosh, abs_of_pos hy, abs_le]
      constructor <;> linarith
    apply ineq _ _ _ _ _ K (Real.one_le_cosh x) hK (Real.one_le_cosh _) hCvK
    · rw [Real.cosh_sq]; ring
    · rw [Real.cosh_sq]; ring
    · exact hCu
  have hdet : LinearMap.det (Le : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 := (Le.isUnit_det').ne_zero
  have hvolS : volume S = ⊤ := by
    rw [hSdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ici]
    apply ENNReal.mul_top
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hvolR : volume R = ⊤ := by
    rw [hRdef, Measure.addHaar_preimage_linearMap volume hdet, hvolS]
    apply ENNReal.mul_top
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr (inv_ne_zero hdet)
  rw [eq_top_iff]
  calc (⊤ : ENNReal) = ENNReal.ofReal (1 / 2) * volume R := by
        rw [hvolR, ENNReal.mul_top]
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        norm_num
    _ = ∫⁻ p in R, ENNReal.ofReal (1 / 2) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ p in R, ENNReal.ofReal (-kernel x p) := setLIntegral_mono' hRmeas hbound
    _ ≤ ∫⁻ p in strip y, ENNReal.ofReal (-kernel x p) := lintegral_mono_set hRsub

theorem full : type_of% @OMA.S_mo_51343.main := by
  intro x
  refine ⟨fun y hy => strip_top x y hy, ?_⟩
  rw [eq_top_iff]
  calc (⊤ : ENNReal) = ∫⁻ p in strip 1, ENNReal.ofReal (-kernel x p) :=
        (strip_top x 1 one_pos).symm
    _ ≤ ∫⁻ p, ENNReal.ofReal (-kernel x p) := setLIntegral_le_lintegral _ _

end OMA.S_mo_51343.Pf

theorem OMA.solution : type_of% @OMA.S_mo_51343.main := OMA.S_mo_51343.Pf.full
