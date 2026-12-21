import OMAStatements.S_oeis_a189202
import Mathlib
open OMA.S_oeis_a189202 Nat

lemma X {b x y} (j) (h : 1 < b) (l : x < j) (d : b^j ∣ y) : ds b (x+y) = ds b x + ds b y := by
  obtain ⟨_, rfl⟩ := le.dest ((digits_length_le_iff h x).2 (l.trans (Nat.lt_pow_self h)))
  obtain ⟨_|z, rfl⟩ := d
  · simp [ds]
  simp [ds, ← digits_append_zeroes_append_digits h z.succ_pos, digits_base_pow_mul h]

theorem OMA.solution : type_of% @OMA.S_oeis_a189202.main := by
  intro n hn
  suffices h : ∃ m, admissible n m by
    simp [term, h]
    simp [admissible]
  obtain ⟨v, h⟩ := Finite.exists_infinite_fiber fun i =>
    (Even (ds 2 ((2*n)^i*(n-1))), Even (ds n (2*(2*n)^i*(n-1))/(n-1)))
  rw [Set.infinite_coe_iff] at h
  obtain ⟨i, rfl⟩ := h.nonempty
  obtain ⟨j, q, l⟩ := h.exists_gt (2*(2*n)^i*(n-1))
  use (2*n)^i+(2*n)^j, Nat.add_pos_left (pow_pos (by omega) i) _
  simp only [mul_add, add_mul]
  rw [X j, X j, Nat.add_div_of_dvd_right, even_add, even_add]
  · simpa using q.symm
  · rw [ds, ← ofDigits_one, (ofDigits_modEq' 1 n _ ((modEq_iff_dvd' (by omega)).2 dvd_rfl) _).dvd_iff dvd_rfl, ofDigits_digits]
    simp
  any_goals grind
  · use 2*2^j*(n-1)
    ring
  simp [mul_pow, mul_assoc]
