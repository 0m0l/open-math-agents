import OMAStatements.S_mo_141826
import Mathlib

open MvPolynomial OMA.S_mo_141826 in
theorem OMA.solution : type_of% @OMA.S_mo_141826.main := by
  refine ⟨fun t => ⟨?_, ?_⟩, fun t w ht hw => ?_⟩
  · rintro ⟨p, hp, -, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp [hesse, pderiv_X, Pi.single_apply] at h0 h1 h2
    have e0 : p 0 ^ 2 = t * p 1 * p 2 := by linear_combination h0 / 3
    have e1 : p 1 ^ 2 = t * p 0 * p 2 := by linear_combination h1 / 3
    have e2 : p 2 ^ 2 = t * p 0 * p 1 := by linear_combination h2 / 3
    by_cases h : p 0 * p 1 * p 2 = 0
    · exfalso
      apply hp
      have : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 := by
        rcases mul_eq_zero.1 h with h | h
        rcases mul_eq_zero.1 h with h | h
        · have a : p 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [e1, h]; ring)
          have b : p 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [e2, h]; ring)
          exact ⟨h, a, b⟩
        · have a : p 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [e0, h]; ring)
          have b : p 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [e2, h]; ring)
          exact ⟨a, h, b⟩
        · have a : p 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [e0, h]; ring)
          have b : p 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [e1, h]; ring)
          exact ⟨a, b, h⟩
      funext i
      fin_cases i
      exacts [this.1, this.2.1, this.2.2]
    · have : (p 0 * p 1 * p 2) ^ 2 * (t ^ 3 - 1) = 0 := by
        have : p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 2 = (t * p 1 * p 2) * (t * p 0 * p 2) * (t * p 0 * p 1) := by
          rw [e0, e1, e2]
        linear_combination -this
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h') h
      · linear_combination h'
  · intro ht
    refine ⟨![1, 1, t^2], fun h => ?_, ?_, fun i => ?_⟩
    · have := congrFun h 0
      simp at this
    · simp [hesse]
      linear_combination (t^3 - 2) * ht
    · fin_cases i <;> simp [hesse, pderiv_X, Pi.single_apply]
      · linear_combination (-3 : ℂ) * ht
      · linear_combination (-3 : ℂ) * ht
      · linear_combination (3 * t) * ht
  · have s : w ^ 2 + w + 1 = 0 := by
      have := hw.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at this
      linear_combination this
    have t0 : t ≠ 0 := by
      rintro rfl
      norm_num at ht
    refine ⟨?_, fun p h1 h2 h3 => ?_⟩
    · apply MvPolynomial.funext
      intro p
      simp [hesse, linForm]
      linear_combination (-(p 0)^3) * ht - (t * p 0 + p 1 + p 2) * (t * p 0 * (p 1 + p 2) + (w - 1) * (p 1 ^ 2 + p 2 ^ 2) + (w^2 - w + 1) * p 1 * p 2) * s
    · simp [linForm] at h1 h2 h3
      have a : t * p 0 = 0 := by
        linear_combination (h1 + h2 + h3) / 3 - (p 1 + p 2) / 3 * s
      have x : p 0 = 0 := (mul_eq_zero.1 a).resolve_left t0
      have w1 : w ≠ 1 := hw.ne_one (by norm_num)
      have w0 : w ≠ 0 := hw.ne_zero (by norm_num)
      have hz : p 2 = -p 1 := by linear_combination h1 - a
      have : w * (1 - w) * p 1 = 0 := by
        rw [hz] at h2
        linear_combination h2 - a
      have y : p 1 = 0 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero w0 (sub_ne_zero.2 w1.symm))
      funext i
      fin_cases i
      · exact x
      · exact y
      · simp [hz, y]
