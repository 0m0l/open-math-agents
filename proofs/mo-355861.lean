import OMAStatements.S_mo_355861
import Mathlib

namespace P355861
open OMA.S_mo_355861 MeasureTheory

def sq (p : ℤ × ℤ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Set.Ico (p.1:ℝ) (p.1 + 1) ×ˢ Set.Ico (p.2:ℝ) (p.2 + 1))

theorem mem_sq (p : ℤ × ℤ) (z : ℂ) :
    z ∈ sq p ↔ ((p.1:ℝ) ≤ z.re ∧ z.re < p.1 + 1) ∧ ((p.2:ℝ) ≤ z.im ∧ z.im < p.2 + 1) := by
  simp [sq]

theorem sq_meas (p : ℤ × ℤ) : MeasurableSet (sq p) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem vol_sq (p : ℤ × ℤ) : volume (sq p) = 1 := by
  rw [sq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

theorem sq_disj (p q : ℤ × ℤ) (h : p ≠ q) : Disjoint (sq p) (sq q) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [mem_sq] at hz hz'
  apply h
  have e1 : ⌊z.re⌋ = p.1 := Int.floor_eq_iff.2 ⟨hz.1.1, hz.1.2⟩
  have e2 : ⌊z.re⌋ = q.1 := Int.floor_eq_iff.2 ⟨hz'.1.1, hz'.1.2⟩
  have e3 : ⌊z.im⌋ = p.2 := Int.floor_eq_iff.2 ⟨hz.2.1, hz.2.2⟩
  have e4 : ⌊z.im⌋ = q.2 := Int.floor_eq_iff.2 ⟨hz'.2.1, hz'.2.2⟩
  exact Prod.ext (e1.symm.trans e2) (e3.symm.trans e4)

theorem norm_pt (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]

theorem vol_ball (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball (0:ℂ) r)).toReal = Real.pi * r ^ 2 := by
  rw [Complex.volume_ball]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  ring

end P355861

open OMA.S_mo_355861 P355861 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_355861.main := by
  refine ⟨Real.pi * (2 * Real.sqrt 2 + 2), fun R hR => ?_⟩
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := by positivity
  have hpi := Real.pi_pos
  set P := ((Finset.Icc (-⌈R⌉) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉) ⌈R⌉).filter
    (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2)) with hP
  have hN : (latticeCount R : ℝ) = P.card := rfl
  set U := ⋃ p ∈ P, sq p with hU
  have hvolU : volume U = P.card := by
    rw [hU, measure_biUnion_finset (fun p _ q _ hpq => sq_disj p q hpq) (fun p _ => sq_meas p)]
    simp [vol_sq]
  have hUfin : volume U ≠ ⊤ := by rw [hvolU]; exact ENNReal.natCast_ne_top _
  have hUreal : (volume U).toReal = P.card := by rw [hvolU]; simp
  -- upper inclusion
  have hsub1 : U ⊆ Metric.ball (0:ℂ) (R + Real.sqrt 2) := by
    intro z hz
    rw [hU, Set.mem_iUnion₂] at hz
    obtain ⟨p, hp, hzp⟩ := hz
    rw [mem_sq] at hzp
    rw [hP, Finset.mem_filter] at hp
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_add_le (⟨(p.1:ℝ), (p.2:ℝ)⟩ : ℂ) (z - ⟨(p.1:ℝ), (p.2:ℝ)⟩)
    rw [add_sub_cancel] at htri
    have h1 : ‖(⟨(p.1:ℝ), (p.2:ℝ)⟩ : ℂ)‖ ≤ R := by
      rw [norm_pt, Real.sqrt_le_left (by linarith)]
      exact hp.2
    have h2 : ‖z - ⟨(p.1:ℝ), (p.2:ℝ)⟩‖ < Real.sqrt 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      apply Real.sqrt_lt_sqrt (by positivity)
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [hzp.1.1, hzp.1.2, hzp.2.1, hzp.2.2]
    linarith
  -- lower inclusion
  have hsub2 : Metric.ball (0:ℂ) (R - Real.sqrt 2) ⊆ U := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [hU, Set.mem_iUnion₂]
    refine ⟨(⌊z.re⌋, ⌊z.im⌋), ?_, ?_⟩
    · have htri := norm_add_le z ((⟨(⌊z.re⌋:ℝ), (⌊z.im⌋:ℝ)⟩ : ℂ) - z)
      rw [add_sub_cancel] at htri
      have h2 : ‖(⟨(⌊z.re⌋:ℝ), (⌊z.im⌋:ℝ)⟩ : ℂ) - z‖ < Real.sqrt 2 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        apply Real.sqrt_lt_sqrt (by positivity)
        simp only [Complex.sub_re, Complex.sub_im]
        have a1 := Int.floor_le z.re
        have a2 := Int.lt_floor_add_one z.re
        have a3 := Int.floor_le z.im
        have a4 := Int.lt_floor_add_one z.im
        nlinarith
      have hlt : ‖(⟨(⌊z.re⌋:ℝ), (⌊z.im⌋:ℝ)⟩ : ℂ)‖ < R := by linarith
      rw [norm_pt] at hlt
      have hsq : (⌊z.re⌋:ℝ) ^ 2 + (⌊z.im⌋:ℝ) ^ 2 < R ^ 2 := by
        have h0 := Real.sqrt_nonneg ((⌊z.re⌋:ℝ) ^ 2 + (⌊z.im⌋:ℝ) ^ 2)
        have := Real.sq_sqrt (show 0 ≤ (⌊z.re⌋:ℝ) ^ 2 + (⌊z.im⌋:ℝ) ^ 2 by positivity)
        nlinarith
      rw [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have hc := Int.le_ceil R
      have hRp : 0 < R := by linarith
      have sa : (⌊z.re⌋:ℝ) ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (⌊z.im⌋:ℝ)]
      have sb : (⌊z.im⌋:ℝ) ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (⌊z.re⌋:ℝ)]
      have b11 : (⌊z.re⌋:ℝ) ≤ R := by nlinarith
      have b12 : -R ≤ (⌊z.re⌋:ℝ) := by nlinarith
      have b21 : (⌊z.im⌋:ℝ) ≤ R := by nlinarith
      have b22 : -R ≤ (⌊z.im⌋:ℝ) := by nlinarith
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hsq.le⟩
      · have : (-(⌈R⌉:ℝ)) ≤ (⌊z.re⌋:ℝ) := by linarith
        exact_mod_cast this
      · have : (⌊z.re⌋:ℝ) ≤ (⌈R⌉:ℝ) := by linarith
        exact_mod_cast this
      · have : (-(⌈R⌉:ℝ)) ≤ (⌊z.im⌋:ℝ) := by linarith
        exact_mod_cast this
      · have : (⌊z.im⌋:ℝ) ≤ (⌈R⌉:ℝ) := by linarith
        exact_mod_cast this
    · rw [mem_sq]
      exact ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩, ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
  -- real inequalities
  have hup : (P.card : ℝ) ≤ Real.pi * (R + Real.sqrt 2) ^ 2 := by
    rw [← hUreal, ← vol_ball _ (by linarith)]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub1)
  have hNnn : (0:ℝ) ≤ P.card := Nat.cast_nonneg _
  have e1 : Real.pi * (R + Real.sqrt 2) ^ 2 =
      Real.pi * R ^ 2 + Real.pi * (2 * Real.sqrt 2 * R + 2) := by
    have : (R + Real.sqrt 2) ^ 2 = R ^ 2 + 2 * Real.sqrt 2 * R + Real.sqrt 2 ^ 2 := by ring
    rw [this, hs2]; ring
  rw [hN, abs_sub_le_iff]
  constructor
  · have h2R : Real.pi * 2 ≤ Real.pi * (2 * R) := by nlinarith
    nlinarith
  · by_cases h : Real.sqrt 2 ≤ R
    · have hlow : Real.pi * (R - Real.sqrt 2) ^ 2 ≤ (P.card : ℝ) := by
        rw [← hUreal, ← vol_ball _ (by linarith)]
        exact ENNReal.toReal_mono hUfin (measure_mono hsub2)
      have e2 : Real.pi * (R - Real.sqrt 2) ^ 2 =
          Real.pi * R ^ 2 - Real.pi * (2 * Real.sqrt 2 * R - 2) := by
        have : (R - Real.sqrt 2) ^ 2 = R ^ 2 - 2 * Real.sqrt 2 * R + Real.sqrt 2 ^ 2 := by ring
        rw [this, hs2]; ring
      have hpR : 0 ≤ Real.pi * R := by nlinarith
      nlinarith
    · push Not at h
      have hRR : R ^ 2 ≤ Real.sqrt 2 * R := by nlinarith
      have : Real.pi * R ^ 2 ≤ Real.pi * (Real.sqrt 2 * R) := by nlinarith
      nlinarith
