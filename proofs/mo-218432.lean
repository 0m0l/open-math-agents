import OMAStatements.S_mo_218432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218432.main := by
  intro q a b hq ha hb
  unfold OMA.S_mo_218432.HasLine
  constructor
  · rintro ⟨x, y, t, s, hne, h1, h2, h3, h4⟩
    have hx : x ≠ 0 := by
      intro hx
      subst hx
      have hy : y ≠ 0 := by
        rcases hne with h | h
        · exact absurd rfl h
        · exact h
      rw [mul_zero] at h1
      exact (mul_ne_zero hq hy) h1
    have ht : (t - q) * (t + 1) = 0 := by
      have : x * ((t - q) * (t + 1)) = 0 := by
        linear_combination (-(t - (q-1))) * h1 - q * h2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hx
      · exact h
    rcases mul_eq_zero.1 ht with h | h
    · have ht' : t = q := sub_eq_zero.1 h
      subst ht'
      have hxy : x = y := by
        have : t * (y - x) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hq
        · exact (sub_eq_zero.1 h).symm
      subst hxy
      have hs : s = b := by
        have : (b - s) * x = 0 := by linear_combination h4
        rcases mul_eq_zero.1 this with h | h
        · exact (sub_eq_zero.1 h).symm
        · exact absurd h hx
      subst hs
      left
      have : (a - t * s) * x = 0 := by linear_combination h3
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hx
    · have ht' : t = -1 := eq_neg_of_add_eq_zero_left h
      subst ht'
      have hxy : x = -(q * y) := by linear_combination h1
      have hy : y ≠ 0 := by
        intro hy
        apply hx
        rw [hxy, hy]; simp
      have hs : s = b := by
        have : (b - s) * y = 0 := by linear_combination h4
        rcases mul_eq_zero.1 this with h | h
        · exact (sub_eq_zero.1 h).symm
        · exact absurd h hy
      subst hs
      right
      have : (s - q * a) * y = 0 := by
        rw [hxy] at h3
        linear_combination h3
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hy
  · rintro (h | h)
    · refine ⟨1, 1, q, b, Or.inl one_ne_zero, by ring, by ring, ?_, by ring⟩
      rw [h]; ring
    · refine ⟨-q, 1, -1, b, Or.inr one_ne_zero, by ring, by ring, ?_, by ring⟩
      rw [h]; ring
