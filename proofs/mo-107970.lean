import OMAStatements.S_mo_107970
import Mathlib

namespace OMA_H_S
open OMA.S_mo_107970

lemma d1 (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    HasDerivAt (ehPot c) (Real.sqrt (u ^ 2 + c ^ 2) / u) u := by
  have hX : 0 < u ^ 2 + c ^ 2 := by positivity
  have hs : 0 < Real.sqrt (u ^ 2 + c ^ 2) := Real.sqrt_pos.2 hX
  have hsq : Real.sqrt (u ^ 2 + c ^ 2) ^ 2 = u ^ 2 + c ^ 2 := Real.sq_sqrt hX.le
  have h1 : HasDerivAt (fun v : ℝ => Real.sqrt (v ^ 2 + c ^ 2)) (u / Real.sqrt (u ^ 2 + c ^ 2)) u := by
    have := ((hasDerivAt_pow 2 u).add_const (c ^ 2)).sqrt hX.ne'
    refine this.congr_deriv ?_
    norm_num
    field_simp
  have hsc : 0 < Real.sqrt (u ^ 2 + c ^ 2) + c := by positivity
  have h2 := (hasDerivAt_id u).div (h1.add_const c) hsc.ne'
  have h3 := h2.log (div_pos hu hsc).ne'
  have h4 := h1.add (h3.const_mul c)
  refine h4.congr_deriv ?_
  simp only [id, Pi.div_apply]
  generalize hS : Real.sqrt (u ^ 2 + c ^ 2) = s at *
  have hu' := hu.ne'
  have hs' := hs.ne'
  have hsc' := hsc.ne'
  field_simp
  linear_combination (-s) * hsq

lemma d2 (c u : ℝ) (hc : 0 < c) (hu : 0 < u) :
    HasDerivAt (deriv (ehPot c)) (-(c ^ 2) / (u ^ 2 * Real.sqrt (u ^ 2 + c ^ 2))) u := by
  have hX : 0 < u ^ 2 + c ^ 2 := by positivity
  have hs : 0 < Real.sqrt (u ^ 2 + c ^ 2) := Real.sqrt_pos.2 hX
  have hsq : Real.sqrt (u ^ 2 + c ^ 2) ^ 2 = u ^ 2 + c ^ 2 := Real.sq_sqrt hX.le
  have h1 : HasDerivAt (fun v : ℝ => Real.sqrt (v ^ 2 + c ^ 2)) (u / Real.sqrt (u ^ 2 + c ^ 2)) u := by
    have := ((hasDerivAt_pow 2 u).add_const (c ^ 2)).sqrt hX.ne'
    refine this.congr_deriv ?_
    norm_num
    field_simp
  have h2 := h1.div (hasDerivAt_id u) hu.ne'
  have h3 : HasDerivAt (deriv (ehPot c)) _ u := h2.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact (d1 c v hc hv).deriv)
  refine h3.congr_deriv ?_
  simp only [id]
  generalize Real.sqrt (u ^ 2 + c ^ 2) = s at *
  have hu' := hu.ne'
  have hs' := hs.ne'
  field_simp
  linear_combination (-1) * hsq

end OMA_H_S

open OMA_H_S OMA.S_mo_107970 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_107970.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c u hc hu
    have hX : 0 < u ^ 2 + c ^ 2 := by positivity
    have hs : 0 < Real.sqrt (u ^ 2 + c ^ 2) := Real.sqrt_pos.2 hX
    have hsq : Real.sqrt (u ^ 2 + c ^ 2) ^ 2 = u ^ 2 + c ^ 2 := Real.sq_sqrt hX.le
    rw [(d1 c u hc hu).deriv, (d2 c u hc hu).deriv]
    have e : Real.sqrt (u ^ 2 + c ^ 2) / u + u * (-(c ^ 2) / (u ^ 2 * Real.sqrt (u ^ 2 + c ^ 2)))
        = u / Real.sqrt (u ^ 2 + c ^ 2) := by
      generalize Real.sqrt (u ^ 2 + c ^ 2) = s at *
      have hu' := hu.ne'
      have hs' := hs.ne'
      field_simp
      linear_combination hsq
    have m : Real.sqrt (u ^ 2 + c ^ 2) / u * (u / Real.sqrt (u ^ 2 + c ^ 2)) = 1 := by
      have hu' := hu.ne'
      have hs' := hs.ne'
      field_simp
    refine ⟨rfl, div_pos hs hu, rfl, e, ?_, ?_, ?_, ?_⟩
    · rw [e]; exact div_pos hu hs
    · rw [e, m]
    · rw [e, m, Real.log_one]
    · simp [ehPot, Real.sqrt_sq hu.le]
  · intro n c u hn hc hu
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hX : 0 < u ^ n + c ^ n := by
      have := pow_pos hu n
      have := pow_nonneg hc n
      linarith
    have hpsi : 0 < calabiPsi n c u := div_pos (Real.rpow_pos_of_pos hX _) hu
    have hd : HasDerivAt (fun v => v * calabiPsi n c v)
        (u ^ (n - 1) * (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ) - 1)) u := by
      have h := ((hasDerivAt_pow n u).add_const (c ^ n)).rpow_const (p := (1 : ℝ) / (n : ℝ)) (Or.inl hX.ne')
      have h' : HasDerivAt (fun v => v * calabiPsi n c v) _ u := h.congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds hu] with v hv
        unfold calabiPsi
        rw [mul_div_cancel₀ _ hv.ne'])
      refine h'.congr_deriv ?_
      field_simp
    have hpos : 0 < u ^ (n - 1) * (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ) - 1) :=
      mul_pos (pow_pos hu _) (Real.rpow_pos_of_pos hX _)
    have m : (calabiPsi n c u) ^ (n - 1) * (u ^ (n - 1) * (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ) - 1)) = 1 := by
      unfold calabiPsi
      rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hu.ne'), ← Real.rpow_natCast,
        ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      have : 1 / (n : ℝ) * ((n : ℝ) - ((1 : ℕ) : ℝ)) + (1 / (n : ℝ) - 1) = 0 := by
        push_cast; field_simp; ring
      rw [this, Real.rpow_zero]
    rw [hd.deriv]
    exact ⟨hpsi, rfl, hpos, m, by rw [m, Real.log_one]⟩
  · intro a r ha
    refine ⟨?_, ?_, ?_⟩
    · simp [ehF, div_self ha.ne']
    · intro har
      have hr : 0 < r := ha.trans har
      have h0 : 0 < a / r := div_pos ha hr
      have h1 : a / r < 1 := (div_lt_one hr).2 har
      have h4 : (a / r) ^ 4 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
      have h5 : 0 < (a / r) ^ 4 := pow_pos h0 4
      refine ⟨by unfold ehF; linarith, by unfold ehF; linarith, ?_⟩
      have hd := ((((hasDerivAt_const r a).div (hasDerivAt_id r) hr.ne').pow 4).const_sub 1)
      have hd' : HasDerivAt (ehF a) _ r := hd
      rw [hd'.deriv]
      simp only [ehF, id, Pi.div_apply]
      have := hr.ne'
      rw [div_pow, div_pow]
      norm_num
      field_simp
      ring
    · have h : Tendsto (fun r : ℝ => a / r) atTop (nhds 0) :=
        Tendsto.div_atTop tendsto_const_nhds tendsto_id
      have := (h.pow 4).const_sub 1
      rw [show (1 : ℝ) = 1 - 0 ^ 4 by norm_num]
      exact this
