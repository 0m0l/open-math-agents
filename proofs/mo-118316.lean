import OMAStatements.S_mo_118316
import Mathlib

namespace OMA.W238
open MeasureTheory

noncomputable def w0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

noncomputable def f0 : EuclideanSpace ℝ (Fin 1) → ℂ :=
  fun x => Complex.exp ((↑(2 * Real.pi * inner ℝ x w0) * Complex.I))

theorem f0_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖f0 x‖ = 1 := by
  unfold f0
  exact Complex.norm_exp_ofReal_mul_I _

theorem f0_cont : Continuous f0 := by
  unfold f0
  fun_prop

theorem f0_int (φ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) :
    (∫ x, f0 x * (FourierTransform.fourier (φ : EuclideanSpace ℝ (Fin 1) → ℂ)) x) = φ w0 := by
  have h := φ.continuous.fourierInv_fourier_eq φ.integrable (FourierTransform.fourier φ).integrable
  have h2 := congrFun h w0
  rw [Real.fourierInv_eq'] at h2
  rw [← h2]
  rfl

end OMA.W238

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118316.main) := by
  intro h
  obtain ⟨C, hC, hf⟩ := h 1 0 ⊤ 1 one_pos le_top le_rfl
  have hmem : MemLp OMA.W238.f0 ⊤ volume :=
    memLp_top_of_bound OMA.W238.f0_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (OMA.W238.f0_norm x).le)
  have key := hf OMA.W238.f0 hmem (by
    intro φ _ hdisj
    rw [OMA.W238.f0_int]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    refine Set.disjoint_left.mp hdisj hmem ?_
    have hn : ‖OMA.W238.w0‖ = 1 := by simp [OMA.W238.w0]
    simp only [Set.mem_ofPred_eq, hn]
    norm_num)
  have h1 : eLpNorm OMA.W238.f0 1 volume = ⊤ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have : ∀ x, ‖OMA.W238.f0 x‖ₑ = 1 := fun x => by
      rw [← ofReal_norm, OMA.W238.f0_norm]; simp
    simp [this]
  have h2 : eLpNorm OMA.W238.f0 ⊤ volume ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound
      (Filter.Eventually.of_forall fun x => (OMA.W238.f0_norm x).le)
  rw [h1] at key
  have h3 : ENNReal.ofReal C * eLpNorm OMA.W238.f0 ⊤ volume < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top)
  exact absurd (lt_of_le_of_lt key h3) (lt_irrefl _)
