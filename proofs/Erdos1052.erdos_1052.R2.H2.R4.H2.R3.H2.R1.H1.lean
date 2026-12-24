import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1

/-!
Write `d = u * m`; `m` is odd because `d` is. For odd exponents `x + y ∣ x ^ k + y ^ k`, so
`a ^ u + 1 = (a + 1) * k` and `a ^ (u * m) + 1 = (a ^ u + 1) * t`. Both quotients are then
exact: `(a ^ u + 1) / (a + 1) = k > 0` and `(a ^ d + 1) / (a + 1) = k * t` with `t > 0`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R1.H1 := by
  intro a u d ha hu hd hud
  obtain ⟨m, rfl⟩ := hud
  have hm : Odd m := (Nat.odd_mul.mp hd).2
  have h1 : a + 1 ∣ a ^ u + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow a 1 hu
  have h2 : a ^ u + 1 ∣ a ^ (u * m) + 1 := by
    simpa [← pow_mul] using Odd.nat_add_dvd_pow_add_pow (a ^ u) 1 hm
  obtain ⟨k, hk⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  refine ⟨t, ht0, ?_, ?_⟩
  · rw [hk, Nat.mul_div_cancel_left k (by omega : 0 < a + 1)]
    exact hk0
  · rw [ht, hk, Nat.mul_div_cancel_left k (by omega : 0 < a + 1), mul_assoc,
      Nat.mul_div_cancel_left (k * t) (by omega : 0 < a + 1)]
