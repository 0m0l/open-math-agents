import OMAStatements.S_mo_279991
import Mathlib

namespace OMA_H_S
open Real

lemma sin_zero_iff' (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 2 * π) : sin x = 0 ↔ x = 0 ∨ x = π := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
    have hp := pi_pos
    have a : (0:ℝ) ≤ n := by
      by_contra c
      push Not at c
      have : (n:ℝ) * π < 0 := mul_neg_of_neg_of_pos c hp
      linarith
    have b : (n:ℝ) < 2 := by
      by_contra c
      push Not at c
      have := mul_le_mul_of_nonneg_right c hp.le
      linarith
    have a' : 0 ≤ n := by exact_mod_cast a
    have b' : n < 2 := by exact_mod_cast b
    interval_cases n
    · left; simpa using hn.symm
    · right; simpa using hn.symm
  · rintro (rfl | rfl) <;> simp

lemma r1 (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 2 * π) :
    sin (2*x) = 0 ↔ x = 0 ∨ x = π / 2 ∨ x = π ∨ x = 3 * π / 2 := by
  have hp := pi_pos
  constructor
  · intro h
    by_cases c : x < π
    · rcases (sin_zero_iff' (2*x) (by linarith) (by linarith)).1 h with h | h
      · left; linarith
      · right; left; linarith
    · have h' : sin (2*x - 2*π) = 0 := by rw [sin_sub_two_pi]; exact h
      rcases (sin_zero_iff' (2*x-2*π) (by linarith) (by linarith)).1 h' with h | h
      · right; right; left; linarith
      · right; right; right; linarith
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · rw [show 2 * (π/2) = π by ring, sin_pi]
    · exact sin_two_pi
    · rw [show 2 * (3*π/2) = π + 2*π by ring, sin_add_two_pi, sin_pi]

lemma r2 (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 2 * π) :
    -sin (2*x) + sin x = 0 ↔ x = 0 ∨ x = π / 3 ∨ x = π ∨ x = 5 * π / 3 := by
  have hp := pi_pos
  have c5 : cos (5*π/3) = 1/2 := by
    rw [show 5*π/3 = 2*π - π/3 by ring, cos_two_pi_sub, cos_pi_div_three]
  have key : -sin (2*x) + sin x = sin x * (1 - 2 * cos x) := by rw [sin_two_mul]; ring
  rw [key, mul_eq_zero, sin_zero_iff' x h0 h1]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · have hc : cos x = cos (π/3) := by rw [cos_pi_div_three]; linarith
      by_cases c : x ≤ π
      · right; left
        exact injOn_cos ⟨h0, c⟩ ⟨by linarith, by linarith⟩ hc
      · right; right; right
        have : 2*π - x = π/3 :=
          injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by rw [cos_two_pi_sub]; exact hc)
        linarith
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · right; rw [h, cos_pi_div_three]; ring
    · exact Or.inl (Or.inr h)
    · right; rw [h, c5]; ring

lemma d1 (x : ℝ) : deriv OMA.S_mo_279991.f1 x = cos (2*x) * 2 := by
  have : HasDerivAt (fun y => sin (2*y)) (cos (2*x) * 2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sin
  exact this.deriv

lemma d2 (x : ℝ) : deriv OMA.S_mo_279991.f2 x = -(cos (2*x) * 2) + cos x := by
  have : HasDerivAt (fun y => sin (2*y)) (cos (2*x) * 2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sin
  exact (this.neg.add (hasDerivAt_sin x)).deriv

end OMA_H_S

open Real OMA.S_mo_279991 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_279991.main := by
  have hp := pi_pos
  refine ⟨fun f x => by ring, ⟨?_, ?_, r1, ?_, r2, ?_, ?_, sin_zero_iff', ?_, ?_⟩, ?_, ?_⟩
  · unfold f1
    rw [intervalIntegral.integral_comp_mul_left (fun t => sin t) two_ne_zero, integral_sin]
    rw [show 2 * (2*π) = (2:ℕ) * (2*π) by norm_num, cos_nat_mul_two_pi]
    simp
  · unfold f2
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_mul_left (fun t => sin t) two_ne_zero, integral_sin, integral_sin]
    rw [show 2 * (2*π) = (2:ℕ) * (2*π) by norm_num, cos_nat_mul_two_pi]
    simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [d1]
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · rw [show 2 * (π/2) = π by ring, cos_pi]; norm_num
    · rw [cos_two_pi]; norm_num
    · rw [show 2 * (3*π/2) = π + 2*π by ring, cos_add_two_pi, cos_pi]; norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have c23 : cos (2 * (π/3)) = -(1/2) := by
      rw [show 2 * (π/3) = π - π/3 by ring, cos_pi_sub, cos_pi_div_three]
    have c5 : cos (5*π/3) = 1/2 := by
      rw [show 5*π/3 = 2*π - π/3 by ring, cos_two_pi_sub, cos_pi_div_three]
    have c10 : cos (2 * (5*π/3)) = -(1/2) := by
      rw [cos_two_mul, c5]; norm_num
    rw [d2]
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · rw [c23, cos_pi_div_three]; norm_num
    · rw [cos_two_pi, cos_pi]; norm_num
    · rw [c10, c5]; norm_num
  · intro p
    simp only [vShear, f1, f2]
    ext
    · rfl
    · simp; ring
  · simp
  · simp
  · rintro ⟨a, b, c⟩
    simp only [rotX90, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hc, hb⟩
      subst hc hb
      have : (a-1)*(a+1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; exact ⟨by linarith, rfl, rfl⟩
      · right; exact ⟨by linarith, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  · intro p h
    simp [rotX90, h]
