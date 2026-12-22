import OMAStatements.S_mo_366916
import Mathlib

namespace OMA.W3011.mo366916

open Filter OMA.S_mo_366916
open scoped Topology

theorem partA : ∀ x, (∀ y, lefschetzQuadratic (x + y) -
      lefschetzQuadratic x - lefschetzQuadratic y = 0) → x = 0 := by
  intro x h
  have e : ∀ y, lefschetzQuadratic (x + y) - lefschetzQuadratic x - lefschetzQuadratic y =
      x 0 * y 1 + y 0 * x 1 + 2 * x 2 * y 2 := by
    intro y
    simp only [lefschetzQuadratic, Pi.add_apply]
    ring
  have h0 := h (Pi.single 1 1)
  have h1 := h (Pi.single 0 1)
  have h2 := h (Pi.single 2 1)
  rw [e] at h0 h1 h2
  simp at h0 h1 h2
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

theorem partB (R : Type) [CommRing R] (p : Fin 5 → R) (b t : R) :
    chartLiesInFiber p b t ↔
      b = -(p 2 + (p 4) ^ 2) * p 1 - 2 * p 3 * p 4 ∧ t = chartProjection p := by
  unfold chartLiesInFiber chartProjection
  simp only [QuadraticAlgebra.ext_iff, pow_two, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination h2
    · linear_combination -h1
  · rintro ⟨h1, h2⟩
    constructor
    · rw [h2]; ring
    · rw [h1]; ring

theorem partD : HasFDerivAt (chartProjection (R := ℂ)) (0 : (Fin 5 → ℂ) →L[ℂ] ℂ) 0 := by
  have h0 := hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 5) (0 : Fin 5 → ℂ)
  have h2 := hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) (0 : Fin 5 → ℂ)
  have h3 := hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) (0 : Fin 5 → ℂ)
  have h4 := hasFDerivAt_apply (𝕜 := ℂ) (4 : Fin 5) (0 : Fin 5 → ℂ)
  have hall := (h3.mul h3).add ((h2.add (h4.mul h4)).mul h0)
  have hfun : chartProjection (R := ℂ) = fun p : Fin 5 → ℂ =>
      p 3 * p 3 + (p 2 + p 4 * p 4) * p 0 := by
    funext p
    simp [chartProjection, pow_two]
  rw [hfun]
  exact hall.congr_fderiv (by ext v; simp)

theorem key (g h : (Fin 5 → ℂ) → ℂ) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg : DifferentiableAt ℂ g 0) (hh : DifferentiableAt ℂ h 0)
    (hf : ∀ᶠ p in 𝓝 0, chartProjection p = g p * h p) (v : Fin 5 → ℂ) :
    v 3 ^ 2 + v 2 * v 0 = fderiv ℂ g 0 v * fderiv ℂ h 0 v := by
  have hl : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have hg' : HasDerivAt (fun t : ℂ => g (t • v)) (fderiv ℂ g 0 v) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  have hh' : HasDerivAt (fun t : ℂ => h (t • v)) (fderiv ℂ h 0 v) 0 :=
    hh.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  have t1 := hg'.tendsto_slope_zero
  have t2 := hh'.tendsto_slope_zero
  have tprod := t1.mul t2
  let φ : ℂ → ℂ := fun t => v 3 ^ 2 + (v 2 + t * v 4 ^ 2) * v 0
  have hφc : Continuous φ := by fun_prop
  have tφ : Tendsto φ (𝓝[≠] 0) (𝓝 (v 3 ^ 2 + v 2 * v 0)) := by
    have := hφc.tendsto 0
    simp only [φ, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun t : ℂ => t • v := continuous_id.smul continuous_const
    exact hc.tendsto' 0 0 (by simp)
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (t⁻¹ • (g ((0 + t) • v) - g ((0 : ℂ) • v))) * (t⁻¹ • (h ((0 + t) • v) - h ((0 : ℂ) • v)))
        = φ t := by
    have e1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), chartProjection (t • v) = g (t • v) * h (t • v) :=
      nhdsWithin_le_nhds (hmap.eventually hf)
    filter_upwards [e1, self_mem_nhdsWithin] with t ht htne
    have htne' : t ≠ 0 := htne
    simp only [zero_add, zero_smul, hg0, hh0, sub_zero, smul_eq_mul]
    have : g (t • v) * h (t • v) = t ^ 2 * φ t := by
      rw [← ht]
      simp only [chartProjection, φ, Pi.smul_apply, smul_eq_mul]
      ring
    calc t⁻¹ * g (t • v) * (t⁻¹ * h (t • v)) = (t⁻¹) ^ 2 * (g (t • v) * h (t • v)) := by ring
      _ = φ t := by rw [this]; field_simp
  exact tendsto_nhds_unique tφ (Tendsto.congr' hev tprod)

theorem partE : ¬ HasNodalFactorization (chartProjection (R := ℂ)) := by
  rintro ⟨g, h, hg0, hh0, hg, hh, hf⟩
  have K := key g h hg0 hh0 hg hh hf
  let e : Fin 5 → (Fin 5 → ℂ) := fun i => Pi.single i 1
  have k3 := K (e 3)
  have k2 := K (e 2)
  have k0 := K (e 0)
  have k23 := K (e 2 + e 3)
  have k02 := K (e 0 + e 2)
  rw [map_add, map_add] at k23 k02
  have v3 : (e 3) 3 ^ 2 + (e 3) 2 * (e 3) 0 = 1 := by simp [e]
  have v2 : (e 2) 3 ^ 2 + (e 2) 2 * (e 2) 0 = 0 := by simp [e]
  have v0 : (e 0) 3 ^ 2 + (e 0) 2 * (e 0) 0 = 0 := by simp [e]
  have v23 : (e 2 + e 3) 3 ^ 2 + (e 2 + e 3) 2 * (e 2 + e 3) 0 = 1 := by simp [e]
  have v02 : (e 0 + e 2) 3 ^ 2 + (e 0 + e 2) 2 * (e 0 + e 2) 0 = 1 := by simp [e]
  rw [v3] at k3
  rw [v2] at k2
  rw [v0] at k0
  rw [v23] at k23
  rw [v02] at k02
  generalize fderiv ℂ g 0 (e 0) = a0 at *
  generalize fderiv ℂ g 0 (e 2) = a2 at *
  generalize fderiv ℂ g 0 (e 3) = a3 at *
  generalize fderiv ℂ h 0 (e 0) = b0 at *
  generalize fderiv ℂ h 0 (e 2) = b2 at *
  generalize fderiv ℂ h 0 (e 3) = b3 at *
  have ha3 : a3 ≠ 0 := left_ne_zero_of_mul_eq_one k3.symm
  have hb3 : b3 ≠ 0 := right_ne_zero_of_mul_eq_one k3.symm
  have hz : a2 = 0 ∧ b2 = 0 := by
    rcases mul_eq_zero.mp k2.symm with h2 | h2
    · subst h2
      have : a3 * b2 = 0 := by linear_combination k3 - k23
      exact ⟨rfl, (mul_eq_zero.mp this).resolve_left ha3⟩
    · subst h2
      have : a2 * b3 = 0 := by linear_combination k3 - k23
      exact ⟨(mul_eq_zero.mp this).resolve_right hb3, rfl⟩
  obtain ⟨rfl, rfl⟩ := hz
  have : (1 : ℂ) = 0 := by linear_combination k02 - k0
  exact one_ne_zero this

end OMA.W3011.mo366916

theorem OMA.solution : type_of% @OMA.S_mo_366916.main :=
  ⟨OMA.W3011.mo366916.partA, OMA.W3011.mo366916.partB, by simp [OMA.S_mo_366916.chartProjection],
   OMA.W3011.mo366916.partD, OMA.W3011.mo366916.partE⟩
