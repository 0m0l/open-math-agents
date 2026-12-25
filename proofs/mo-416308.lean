import OMAStatements.S_mo_416308
import Mathlib

namespace OMA_H_S
open OMA.S_mo_416308

lemma integ (a : ℝ) (ha : a ≠ 0) (h : Real.sin (a * Real.pi) = 0) :
    (∫ t in (0 : ℝ)..Real.pi, Real.cos (a * t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) ha]
  simp [h]

lemma sinint (k : ℤ) : Real.sin ((k:ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_416308.main := by
  unfold OMA.S_mo_416308.wRayleigh OMA.S_mo_416308.wInner OMA.S_mo_416308.dirEig
  refine ⟨?_, ?_, ?_⟩
  · intro m L ρ φ ψ l1 l2 hL hpsd hρ hφ h1 h2
    have hpos : 0 < ∑ i, ρ i * φ i * φ i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hφ
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · rw [mul_assoc]; exact mul_nonneg (hρ j).le (mul_self_nonneg _)
      · rw [mul_assoc]; exact mul_pos (hρ i) (mul_self_pos.2 hi)
    have hq : dotProduct φ (L.mulVec φ) = l1 * ∑ i, ρ i * φ i * φ i := by
      rw [h1, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h0 : 0 ≤ l1 := by
      have := hpsd φ
      rw [hq] at this
      exact nonneg_of_mul_nonneg_left this hpos
    refine ⟨hpos, h0, ?_, ?_, ?_⟩
    · rw [hq, mul_div_assoc, div_self hpos.ne', mul_one]
    · rw [hq]; constructor
      · intro h; rw [h, zero_mul]
      · intro h; exact (mul_eq_zero.1 h).resolve_right hpos.ne'
    · intro hne
      have hs : dotProduct ψ (L.mulVec φ) = dotProduct φ (L.mulVec ψ) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL, dotProduct_comm]
      rw [h1, h2] at hs
      have a : dotProduct ψ (fun i => l1 * (ρ i * φ i)) = l1 * ∑ i, ρ i * φ i * ψ i := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have b : dotProduct φ (fun i => l2 * (ρ i * ψ i)) = l2 * ∑ i, ρ i * φ i * ψ i := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [a, b] at hs
      have : (l1 - l2) * ∑ i, ρ i * φ i * ψ i = 0 := by rw [sub_mul, hs, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  · intro m L r1 r2 u hpsd h1 h12 hu
    have hpos : 0 < ∑ i, r1 i * u i * u i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · rw [mul_assoc]; exact mul_nonneg (h1 j).le (mul_self_nonneg _)
      · rw [mul_assoc]; exact mul_pos (h1 i) (mul_self_pos.2 hi)
    refine div_le_div_of_nonneg_left (hpsd u) hpos (Finset.sum_le_sum (fun i _ => ?_))
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (h12 i) (mul_self_nonneg _)
  · intro c j k x hc hk
    have hk0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hd : deriv (fun x : ℝ => Real.sin ((k:ℝ) * x)) = fun x => (k:ℝ) * Real.cos ((k:ℝ) * x) := by
      funext y
      have := ((hasDerivAt_id y).const_mul (k:ℝ)).sin
      simpa [mul_comm] using this.deriv
    have hd2 : deriv (fun x : ℝ => (k:ℝ) * Real.cos ((k:ℝ) * x)) x = -((k:ℝ)^2 * Real.sin ((k:ℝ) * x)) := by
      have := (((hasDerivAt_id x).const_mul (k:ℝ)).cos).const_mul (k:ℝ)
      simp only [id_eq] at this
      rw [this.deriv]; ring
    refine ⟨by simp, Real.sin_nat_mul_pi k, ?_, ?_, ?_, ?_, ?_⟩
    · have e : (fun x : ℝ => OMA.S_mo_416308.dirEig k x) = fun x => Real.sin ((k:ℝ) * x) := rfl
      change -(deriv (deriv (fun x : ℝ => Real.sin ((k:ℝ) * x))) x) = _
      rw [hd, hd2]; field_simp
    · field_simp
    · intro hjk
      have e : ∀ t : ℝ, c * Real.sin ((j:ℝ) * t) * Real.sin ((k:ℝ) * t) =
          c/2 * (Real.cos ((((j:ℤ) - k : ℤ) : ℝ) * t) - Real.cos ((((j:ℤ) + k : ℤ) : ℝ) * t)) := by
        intro t
        push_cast
        rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
      simp only [e]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        OMA_H_S.integ _ (Int.cast_ne_zero.2 (by omega)) (OMA_H_S.sinint _),
        OMA_H_S.integ _ (Int.cast_ne_zero.2 (by omega)) (OMA_H_S.sinint _)]
      simp
    · have e : ∀ t : ℝ, c * Real.sin ((k:ℝ) * t) ^ 2 =
          c/2 * (1 - Real.cos ((((2*k:ℤ)) : ℝ) * t)) := by
        intro t
        push_cast
        rw [mul_assoc, Real.cos_two_mul, Real.cos_sq']; ring
      simp only [e]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        OMA_H_S.integ _ (Int.cast_ne_zero.2 (by omega)) (OMA_H_S.sinint _)]
      simp; ring
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
