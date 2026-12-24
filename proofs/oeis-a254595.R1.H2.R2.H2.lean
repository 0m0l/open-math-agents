import OMAReductions.R_oeis_a254595_R1_H2_R2
import Mathlib

namespace OMA.A254595R1H2R2H2

theorem small13 : ∀ r, r < 13 → ∀ s, s < 13 → (6 * r ^ 2 + s ^ 2) % 13 = 0 → r = 0 ∧ s = 0 := by
  decide

theorem no_boundary (x y m : ℕ) (hm13 : m % 13 = 10) (hm169 : m % 169 ≠ 49)
    (h : 6 * x ^ 2 + y ^ 2 + 1 = 24 * m + 8) : False := by
  have hx := Nat.pow_mod x 2 13
  have hy := Nat.pow_mod y 2 13
  have hr : x % 13 < 13 := Nat.mod_lt _ (by norm_num)
  have hs : y % 13 < 13 := Nat.mod_lt _ (by norm_num)
  have h0 : (6 * (x % 13) ^ 2 + (y % 13) ^ 2) % 13 = 0 := by omega
  obtain ⟨hx0, hy0⟩ := small13 (x % 13) hr (y % 13) hs h0
  obtain ⟨a, rfl⟩ : 13 ∣ x := Nat.dvd_of_mod_eq_zero hx0
  obtain ⟨b, rfl⟩ : 13 ∣ y := Nat.dvd_of_mod_eq_zero hy0
  have he : 6 * (13 * a) ^ 2 + (13 * b) ^ 2 = 169 * (6 * a ^ 2 + b ^ 2) := by ring
  rw [he] at h
  omega

end OMA.A254595R1H2R2H2

theorem OMA.solution : OMA.R_oeis_a254595_R1_H2_R2.H2 := by
  intro m hm13 hm169
  suffices hS : {p : ℕ × ℕ |
      p.1 % 2 = 1 ∧ p.2 % 6 = 1 ∧
      6 * p.1 ^ 2 + p.2 ^ 2 + 1 = 24 * m + 8} = ∅ by
    rw [hS, Set.ncard_empty]
  ext p
  constructor
  · rintro ⟨_, _, h⟩
    exact (OMA.A254595R1H2R2H2.no_boundary p.1 p.2 m hm13 hm169 h).elim
  · intro hp
    simp at hp
