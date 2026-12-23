import OMAStatements.S_oeis_a364555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a364555.main := by
  intro m hm
  simp [OMA.S_oeis_a364555.InSeq, hm, hm.ne', Nat.div_eq_iff_eq_mul_right two_pos (Nat.two_dvd_mul_add_one _)]
  constructor
  · rintro h d ⟨r, rfl⟩ q hq
    rw [r.mul_div_cancel_left (by grind)]
    have := h (q * d) q hq
    have := h (2 * r) q hq
    have := h (q * (2 * d)) q hq
    have := h r q hq
    cases r <;> grind
  · intro h k p hp hk
    have H d r (e : m = d * r) := Nat.div_eq_of_eq_mul_right (by grind) e ▸ h d ⟨r, e⟩ p hp
    have L a b (e : a * b = 2 * (m * p) ∧ (b = a + 1 ∨ a = b + 1)) : ¬p ∣ a := by
      rintro ⟨d, rfl⟩
      have i : d * b = m + m := Nat.eq_of_mul_eq_mul_left hp.pos (by grind)
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := Nat.even_mul.1 ⟨m, i⟩
      · grind [H c b (by grind)]
      · grind [H d c]
    exact (hp.dvd_mul.1 ⟨2 * m, by grind⟩).elim (L k (k + 1) (by grind)) (L (k + 1) k (by grind))
