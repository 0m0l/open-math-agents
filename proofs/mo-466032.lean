import OMAStatements.S_mo_466032
import Mathlib

-- Problem: mo-466032
-- Upstream: https://mathoverflow.net/questions/466032
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_466032 in
theorem OMA.solution : type_of% @OMA.S_mo_466032.main := by
  have hh : halfPeriod + halfPeriod = 0 := by
    unfold halfPeriod
    rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have hne : halfPeriod ≠ 0 := by
    unfold halfPeriod
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨k, hk⟩
    have h2 : (2 * k : ℝ) = 1 := by simp at hk; linarith
    have : (2 * k : ℤ) = 1 := by exact_mod_cast h2
    omega
  have e2' : (1 + 1 : G) = 0 := by decide
  have two : ∀ a : G, a = 0 ∨ a = 1 := by decide
  have o0 : (1 : G) ≠ 0 := by decide
  refine ⟨measurable_of_countable _, ?_, ?_, ?_⟩
  · intro a b c d
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
      rcases two c with rfl | rfl <;> rcases two d with rfl | rfl <;>
      simp [generator, e2', o0, hh]
  · rintro ⟨f, -, hf⟩
    have e1 := hf 1 1 1
    have e2 := hf 0 1 1
    have e3 := hf 1 1 0
    simp only [generator, deltaTwo, e2', zero_add, add_zero] at e1 e2 e3
    simp at e1 e2 e3
    apply hne
    rw [e1]
    have h1 : f 0 0 = f 0 1 := by
      linear_combination (norm := abel) -e2
    have h2 : f 1 0 = f 0 0 := by
      linear_combination (norm := abel) -e3
    rw [h2, h1]; abel
  · intro w _ hw
    have h0 := hw 0 0 0 0
    have h1 := hw 0 1 0 0
    have h2 := hw 0 0 1 1
    have h3 := hw 1 1 0 0
    have h4 := hw 1 0 1 1
    have h5 := hw 1 1 1 1
    simp only [e2', zero_add, add_zero] at h0 h1 h2 h3 h4 h5
    have w0 : w 0 0 0 = 0 := by linear_combination (norm := abel) h0
    have w1 : w 0 1 0 = 0 := by linear_combination (norm := abel) h1
    have w2 : w 0 1 1 = - w 0 0 1 := by
      rw [w0] at h2; linear_combination (norm := abel) h2
    have w3 : w 1 1 0 = - w 1 0 0 := by
      rw [w0] at h3; linear_combination (norm := abel) h3
    have w4 : w 1 0 1 = w 1 0 0 + w 0 0 1 := by
      rw [w2] at h4; linear_combination (norm := abel) h4
    have ht : (2 : ℤ) • (w 1 1 1 + w 1 0 0 + w 0 0 1) = 0 := by
      linear_combination (norm := abel) h5 + w2 + w3 - w4
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (w 1 1 1 + w 1 0 0 + w 0 0 1)
    have hr' : (w 1 1 1 + w 1 0 0 + w 0 0 1) = ((r : ℝ) : Coeff) := hr.symm
    rw [hr', ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at ht
    obtain ⟨k, hk⟩ := ht
    have hkg : k • halfPeriod = w 1 1 1 + w 1 0 0 + w 0 0 1 := by
      rw [hr', halfPeriod, ← AddCircle.coe_zsmul]
      congr 1
      simp at hk ⊢
      linarith
    refine ⟨k, fun a b => if a = 0 then (if b = 0 then 0 else w 0 0 1)
      else (if b = 0 then - w 1 0 0 else w 0 0 1 - w 1 0 1), measurable_of_countable _, ?_⟩
    intro a b c
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
      rcases two c with rfl | rfl <;>
      simp [generator, deltaTwo, w0, w1, w2, w3, w4, e2', o0] <;>
      first | (rw [hkg]; abel) | abel | skip
