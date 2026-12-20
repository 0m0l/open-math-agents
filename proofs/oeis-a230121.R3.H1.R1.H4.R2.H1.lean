import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2

/-!
Write `r = 2s + w + 1`, so `Q = r² + rs + s² = 7s² + 5s(w+1) + (w+1)²`, and
put `d = m s²`.

* If `n = m Q`, take `x = m s (w+1) - 1`, `y = m s (3s+w+1)`,
  `z = m (4s² + 3s(w+1) + (w+1)²) + 1` and `t = z + m s²`.
  (`x > 0` needs `m s (w+1) ≥ 2`. It fails only for `n = 13`.)
* If `n + 3 = m Q`, take `x = m s (w+1)`, `y = m s (3s+w+1) - 1`,
  `z = m (4s² + 3s(w+1) + (w+1)²) - 2` and `t = z + m s²`.

In both cases `x(x+1) + y(y+1) + z(z+1) = t(t+1)` is a polynomial identity.
-/

namespace OMA.Sol_oeis_a230121_R3_H1_R1_H4_R2_H1

theorem two_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)

theorem tri_of (x y z t : ℕ) (E : x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1)) :
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  have := two_tri x
  have := two_tri y
  have := two_tri z
  have := two_tri t
  omega

end OMA.Sol_oeis_a230121_R3_H1_R1_H4_R2_H1

open OMA.Sol_oeis_a230121_R3_H1_R1_H4_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H1 := by
  intro n r s hn hs hr hdiv
  obtain ⟨w, rfl⟩ : ∃ w, r = 2 * s + w + 1 := ⟨r - 2 * s - 1, by omega⟩
  have hQ : (2 * s + w + 1) * (2 * s + w + 1) + (2 * s + w + 1) * s + s * s =
      7 * s * s + 5 * s * (w + 1) + (w + 1) * (w + 1) := by ring
  rw [hQ] at hdiv
  have hss : 1 ≤ s * s := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases hdiv with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm0 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        omega
      · exact h
    have hx1 : 2 ≤ m * s * (w + 1) := by
      by_contra hc
      push_neg at hc
      have h1 : m * s * (w + 1) = 1 := by
        have : 0 < m * s * (w + 1) := by positivity
        omega
      have hm1 : m ≤ 1 := Nat.le_of_dvd one_pos ⟨s * (w + 1), by rw [← mul_assoc, h1]⟩
      have hs1 : s ≤ 1 := Nat.le_of_dvd one_pos ⟨m * (w + 1), by rw [show s * (m * (w + 1)) = m * s * (w + 1) by ring, h1]⟩
      have hw1 : w + 1 ≤ 1 := Nat.le_of_dvd one_pos ⟨m * s, by rw [show (w + 1) * (m * s) = m * s * (w + 1) by ring, h1]⟩
      obtain rfl : m = 1 := by omega
      obtain rfl : s = 1 := by omega
      obtain rfl : w = 0 := by omega
      norm_num at hm
      omega
    obtain ⟨x, hx⟩ : ∃ x, x + 1 = m * s * (w + 1) := ⟨_, Nat.sub_add_cancel (by omega)⟩
    refine ⟨x, m * s * (3 * s + w + 1), m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) + 1,
      m * (5 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) + 1, by omega, ?_, ?_, ?_, ?_⟩
    · have e : m * s * (3 * s + w + 1) = m * s * (w + 1) + 3 * (m * (s * s)) := by ring
      omega
    · have e : m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) =
          m * s * (3 * s + w + 1) + m * ((s + w + 1) * (s + w + 1)) := by ring
      omega
    · have e : m * s * (w + 1) + m * s * (3 * s + w + 1) +
          m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) =
          (7 * s * s + 5 * s * (w + 1) + (w + 1) * (w + 1)) * m := by ring
      omega
    · apply tri_of
      have hx' : (x : ℤ) = m * s * (w + 1) - 1 := by
        have := congrArg (Nat.cast : ℕ → ℤ) hx
        push_cast at this
        linarith
      zify
      rw [hx']
      ring
  · have hm0 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        omega
      · exact h
    have hms : 1 ≤ m * (s * s) := Nat.mul_le_mul hm0 hss
    have hK : 2 ≤ m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) := by
      have h4 : 2 ≤ 4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1) := by nlinarith
      have := Nat.mul_le_mul hm0 h4
      omega
    have hY : 1 ≤ m * s * (3 * s + w + 1) := by
      have e : m * s * (3 * s + w + 1) = m * s * (w + 1) + 3 * (m * (s * s)) := by ring
      omega
    obtain ⟨y, hy⟩ : ∃ y, y + 1 = m * s * (3 * s + w + 1) := ⟨_, Nat.sub_add_cancel hY⟩
    obtain ⟨z, hz⟩ : ∃ z, z + 2 = m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) :=
      ⟨_, Nat.sub_add_cancel hK⟩
    have hz2 : z + 2 + m * (s * s) = m * (5 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) := by
      rw [hz]
      ring
    obtain ⟨t, ht⟩ : ∃ t, t = z + m * (s * s) := ⟨_, rfl⟩
    have hx0 : 1 ≤ m * s * (w + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    refine ⟨m * s * (w + 1), y, z, t, hx0, ?_, ?_, ?_, ?_⟩
    · have e : m * s * (3 * s + w + 1) = m * s * (w + 1) + 3 * (m * (s * s)) := by ring
      omega
    · have e : m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) =
          m * s * (3 * s + w + 1) + m * ((s + w + 1) * (s + w + 1)) := by ring
      have hp : 1 ≤ m * ((s + w + 1) * (s + w + 1)) :=
        Nat.mul_le_mul hm0 (Nat.one_le_iff_ne_zero.2 (by positivity))
      omega
    · have e : m * s * (w + 1) + m * s * (3 * s + w + 1) +
          m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) =
          (7 * s * s + 5 * s * (w + 1) + (w + 1) * (w + 1)) * m := by ring
      omega
    · apply tri_of
      have hy' : (y : ℤ) = m * s * (3 * s + w + 1) - 1 := by
        have := congrArg (Nat.cast : ℕ → ℤ) hy
        push_cast at this
        linarith
      have hz' : (z : ℤ) = m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) - 2 := by
        have := congrArg (Nat.cast : ℕ → ℤ) hz
        push_cast at this
        linarith
      have ht' : (t : ℤ) = m * (4 * s * s + 3 * s * (w + 1) + (w + 1) * (w + 1)) - 2 + m * (s * s) := by
        rw [ht]
        push_cast
        rw [hz']
      zify
      rw [hy', hz', ht']
      ring
