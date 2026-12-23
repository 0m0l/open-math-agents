import OMAStatements.S_mo_373409
import Mathlib
-- Credit: @pankajarm
open Filter MeasureTheory
open scoped Topology FourierTransform

namespace OMA.X373409

open OMA.S_mo_373409

abbrev XX := Spacetime 0

theorem spatialSq_zero (ξ : XX) : spatialSq ξ = 0 := by
  simp [spatialSq]

noncomputable def rr (ξ : XX) : ℝ :=
  |(2 * Real.pi * time ξ) ^ 2 - 2 * Real.pi * Real.sqrt (spatialSq ξ)| ^
    ((0 : ℝ) - ((0 : ℕ) + 1 : ℝ) / 2)

noncomputable def DD (A B C : ℂ) (ξ : XX) : ℂ :=
  density 0 0 A B C (2 * Real.pi * time ξ) (2 * Real.pi * Real.sqrt (spatialSq ξ))

theorem DD_eq (A B C : ℂ) (ξ : XX) : DD A B C ξ = (rr ξ : ℂ) *
    (A * step ((2 * Real.pi * time ξ) ^ 2) * step (2 * Real.pi * time ξ) +
     B * step ((2 * Real.pi * time ξ) ^ 2) * step (-(2 * Real.pi * time ξ)) +
     C * step (-((2 * Real.pi * time ξ) ^ 2))) := by
  unfold DD density rr
  simp only [spatialSq_zero, Real.sqrt_zero, mul_zero, sub_zero]

theorem DD_pos (A B C : ℂ) (ξ : XX) (h : 0 < ξ 0) : DD A B C ξ = (rr ξ : ℂ) * A := by
  rw [DD_eq]
  have h1 : 0 < 2 * Real.pi * time ξ := mul_pos (by positivity) h
  have h2 : 0 < (2 * Real.pi * time ξ) ^ 2 := pow_pos h1 2
  simp [step, h1, h2, not_lt.mpr h1.le, not_lt.mpr (neg_nonpos.mpr h2.le)]

theorem DD_neg (A B C : ℂ) (ξ : XX) (h : ξ 0 < 0) : DD A B C ξ = (rr ξ : ℂ) * B := by
  rw [DD_eq]
  have h1 : 2 * Real.pi * time ξ < 0 := by
    unfold time
    have := Real.pi_pos
    nlinarith
  have h2 : 0 < (2 * Real.pi * time ξ) ^ 2 := by nlinarith
  have h3 : 0 < -(2 * Real.pi * time ξ) := by linarith
  simp [step, h2, h3, not_lt.mpr h1.le, not_lt.mpr (neg_nonpos.mpr h2.le)]

theorem DD_zero (C : ℂ) (ξ : XX) : DD 0 0 C ξ = 0 := by
  rw [DD_eq]
  have h2 : 0 ≤ (2 * Real.pi * time ξ) ^ 2 := by positivity
  simp [step, not_lt.mpr (neg_nonpos.mpr h2)]

theorem rr_pos (ξ : XX) (h : ξ 0 ≠ 0) : 0 < rr ξ := by
  unfold rr
  apply Real.rpow_pos_of_pos
  rw [spatialSq_zero, Real.sqrt_zero, mul_zero, sub_zero]
  have : time ξ ≠ 0 := h
  positivity

/-- bump function supported in an open set around a point -/
theorem bump (S : Set XX) (hS : IsOpen S) (x : XX) (hx : x ∈ S) :
    ∃ ψ : SchwartzMap XX ℂ, ∃ u : XX → ℝ, Continuous u ∧ (∀ ξ, ψ ξ = (u ξ : ℂ)) ∧
      (∀ ξ, 0 ≤ u ξ) ∧ (∀ ξ, ξ ∉ S → u ξ = 0) ∧ u x = 1 := by
  obtain ⟨u, h₁, h₂, h₃, h₅, h₄⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hS.mem_nhds hx)
  have h₂' : HasCompactSupport (Complex.ofRealCLM ∘ u) := h₂.comp_left rfl
  refine ⟨h₂'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp h₃), u, h₃.continuous,
    fun ξ => rfl, fun ξ => (h₅ ⟨ξ, rfl⟩).1, ?_, h₄⟩
  intro ξ hξ
  exact image_eq_zero_of_notMem_tsupport (fun h => hξ (h₁ h))

theorem coeff_zero (A B C : ℂ)
    (hyp : ∀ ψ : SchwartzMap XX ℂ, Integrable (fun ξ => DD A B C ξ * ψ ξ) ∧
      ψ 0 = ∫ ξ, DD A B C ξ * ψ ξ)
    (S : Set XX) (hS : IsOpen S) (x : XX) (hx : x ∈ S) (h0 : (0 : XX) ∉ S)
    (K : ℂ) (hK : ∀ ξ ∈ S, DD A B C ξ = (rr ξ : ℂ) * K) (hr : ∀ ξ ∈ S, 0 < rr ξ) :
    K = 0 := by
  by_contra hKne
  obtain ⟨ψ, u, hu, hψ, hu0, huS, hux⟩ := bump S hS x hx
  obtain ⟨hint, heq⟩ := hyp ψ
  have hfun : (fun ξ => DD A B C ξ * ψ ξ) = fun ξ => K * ((rr ξ * u ξ : ℝ) : ℂ) := by
    funext ξ
    rw [hψ]
    by_cases hξ : ξ ∈ S
    · rw [hK ξ hξ]; push_cast; ring
    · rw [huS ξ hξ]; simp
  rw [hfun] at hint heq
  rw [hψ, huS 0 h0, integral_const_mul, integral_complex_ofReal] at heq
  have hI : ∫ ξ, rr ξ * u ξ = 0 := by
    have := heq.symm
    rw [Complex.ofReal_zero, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h hKne
    · exact_mod_cast h
  have hint' : Integrable (fun ξ => rr ξ * u ξ) := by
    have := (hint.const_mul K⁻¹).re
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp [← mul_assoc, inv_mul_cancel₀ hKne]
  have hnn : 0 ≤ᵐ[volume] (fun ξ => rr ξ * u ξ) := Eventually.of_forall fun ξ => by
    by_cases hξ : ξ ∈ S
    · exact mul_nonneg (hr ξ hξ).le (hu0 ξ)
    · simp [huS ξ hξ]
  have hpos : 0 < ∫ ξ, rr ξ * u ξ := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint']
    have hU : IsOpen (u ⁻¹' Set.Ioi (1 / 2)) := isOpen_Ioi.preimage hu
    have hxU : x ∈ u ⁻¹' Set.Ioi (1 / 2) := by
      show (1 / 2 : ℝ) < u x
      rw [hux]; norm_num
    refine lt_of_lt_of_le (hU.measure_pos volume ⟨x, hxU⟩) (measure_mono ?_)
    intro ξ hξ
    have hξ' : (1 / 2 : ℝ) < u ξ := hξ
    have hS' : ξ ∈ S := by
      by_contra hn
      rw [huS ξ hn] at hξ'
      norm_num at hξ'
    exact mul_ne_zero (hr ξ hS').ne' (by linarith)
  linarith

theorem key (A B C : ℂ)
    (hyp : ∀ ψ : SchwartzMap XX ℂ, Integrable (fun ξ => DD A B C ξ * ψ ξ) ∧
      ψ 0 = ∫ ξ, DD A B C ξ * ψ ξ) : False := by
  have hcont : Continuous (fun ξ : XX => ξ 0) := by fun_prop
  let e : XX := EuclideanSpace.single 0 1
  have he : e 0 = 1 := by simp [e]
  have hA : A = 0 := by
    refine coeff_zero A B C hyp {ξ | 0 < ξ 0} (isOpen_lt continuous_const hcont) e
      (by show (0 : ℝ) < e 0; rw [he]; norm_num) (by simp) A
      (fun ξ hξ => DD_pos A B C ξ hξ) (fun ξ hξ => rr_pos ξ (ne_of_gt hξ))
  have hB : B = 0 := by
    refine coeff_zero A B C hyp {ξ | ξ 0 < 0} (isOpen_lt hcont continuous_const) (-e)
      (by show (-e) 0 < (0 : ℝ); simp [he]) (by simp) B
      (fun ξ hξ => DD_neg A B C ξ hξ) (fun ξ hξ => rr_pos ξ (ne_of_lt hξ))
  subst hA hB
  obtain ⟨ψ, u, -, hψ, -, -, hux⟩ := bump Set.univ isOpen_univ 0 trivial
  have := (hyp ψ).2
  simp only [DD_zero, zero_mul, integral_zero] at this
  rw [hψ, hux] at this
  norm_num at this

theorem integral_fourier_eq (ψ : SchwartzMap XX ℂ) : ∫ ξ, (𝓕 ψ) ξ = ψ 0 := by
  have h0 : 𝓕⁻ (𝓕 ψ) = ψ := FourierTransform.fourierInv_fourier_eq ψ
  have h := congrArg (fun g : SchwartzMap XX ℂ => g 0) h0
  rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp [SchwartzMap.fourier_coe]

theorem disproof' : ¬ (type_of% @OMA.S_mo_373409.main) := by
  intro h
  obtain ⟨a, b, c, h1, -⟩ := h 0
  obtain ⟨T, hT1, hT2⟩ := h1 0 0
  have hTφ : ∀ φ : SchwartzMap XX ℂ, T φ = ∫ x, φ x := by
    intro φ
    have ht := (hT1 φ).2
    have hk : ∀ ε : ℝ, (∫ x, kernel 0 0 ε x * φ x) = ∫ x, φ x := by
      intro ε
      congr 1
      funext x
      simp [kernel]
    simp only [hk] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  apply key (a 0 0) (b 0 0) (c 0 0)
  intro ψ
  obtain ⟨hi, he⟩ := hT2 ψ
  refine ⟨hi, ?_⟩
  have he' : (𝓕 T) ψ = ∫ ξ, DD (a 0 0) (b 0 0) (c 0 0) ξ * ψ ξ := he
  rw [← he', TemperedDistribution.fourier_apply, hTφ, integral_fourier_eq]

end OMA.X373409

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373409.main) := OMA.X373409.disproof'
