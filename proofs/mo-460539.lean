import OMAStatements.S_mo_460539
import Mathlib

open Polynomial CategoryTheory OMA.S_mo_460539

theorem OMA.exroot : ∃ z : K, z ^ 2 + z + 1 = 0 := by
  have hs : Splits (definingPolynomial.map (algebraMap ℚ K)) := SplittingField.splits _
  have hne : definingPolynomial.map (algebraMap ℚ K) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero]
    unfold definingPolynomial thirdRootPolynomial
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hd : thirdRootPolynomial.map (algebraMap ℚ K) ∣ definingPolynomial.map (algebraMap ℚ K) :=
    Polynomial.map_dvd _ (by unfold definingPolynomial; exact dvd_mul_right _ _)
  have h3 := hs.of_dvd hne hd
  have hdeg : (thirdRootPolynomial.map (algebraMap ℚ K)).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    unfold thirdRootPolynomial
    have : ((X : ℚ[X]) ^ 2 + X + 1).degree = 2 := by compute_degree!
    rw [this]; decide
  obtain ⟨a, ha⟩ := h3.exists_eval_eq_zero hdeg
  refine ⟨a, ?_⟩
  unfold thirdRootPolynomial at ha
  simpa using ha

theorem OMA.noRat (q : ℚ) : q ^ 2 + q + 1 ≠ 0 := by
  intro h; nlinarith [sq_nonneg (2*q+1)]

theorem OMA.prim (z : K) (hz : z ^ 2 + z + 1 = 0) : IsPrimitiveRoot z 3 := by
  have h1 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  refine IsPrimitiveRoot.mk_of_lt z (by norm_num) h1 ?_
  intro l hl hlt
  interval_cases l
  · rintro h
    rw [pow_one] at h
    subst h
    norm_num at hz
  · intro h
    have hz2 : z = -2 := by linear_combination hz - h
    rw [hz2] at h
    norm_num at h


theorem OMA.solution : type_of% @OMA.S_mo_460539.main := by
  have instN : Normal ℚ K := Polynomial.SplittingField.instNormal _
  have hG : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨z, hz⟩ := OMA.exroot
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hσ : ∃ σ : G, σ z ≠ z := by
    by_contra hc
    push Not at hc
    have hb : z ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed z).mpr hc
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hb
    apply OMA.noRat q
    apply (algebraMap ℚ K).injective
    simpa using hz
  obtain ⟨σ, hσ⟩ := hσ
  refine ⟨hG, inferInstance, Units.mk0 z hz0, ?_, ⟨σ, hσ⟩, ?_⟩
  · rw [← IsPrimitiveRoot.coe_units_iff]
    exact OMA.prim z hz
  · intro n ρ ⟨φ, hφ⟩
    have h2 := Rep.hom_comm_apply φ σ (1 : ZMod 3)
    have h3 : (@Additive.toMul Kˣ (φ.hom 1)) = σ • (@Additive.toMul Kˣ (φ.hom 1)) := congrArg Additive.toMul h2
    have h4 : (@Additive.toMul Kˣ (φ.hom 1)) = Units.mk0 z hz0 := by
      rw [hφ]; rfl
    rw [h4] at h3
    apply hσ
    have h5 := congrArg Units.val h3
    simpa using h5.symm
