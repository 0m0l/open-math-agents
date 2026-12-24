import OMAStatements.S_mo_227058

namespace OMA.S_mo_227058.Sol1

theorem zero_of_dvd_all (n z : ℤ) (hn : 2 ≤ n) (h : ∀ k : ℕ, n ^ k ∣ z) : z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h z.natAbs)
  rw [Int.natAbs_pow]
  have h1 : 1 < n.natAbs := by omega
  exact Nat.lt_pow_self h1

theorem lin_zero (n : ℤ) (hn : 2 ≤ n) (u : Localization.Away n →ₗ[ℤ] ℤ) : u = 0 := by
  ext x
  simp only [LinearMap.zero_apply]
  apply zero_of_dvd_all n _ hn
  intro k
  have hx : x = (n ^ k : ℤ) • (IsLocalization.Away.invSelf n ^ k * x) := by
    have hm : (n : Localization.Away n) * IsLocalization.Away.invSelf n = 1 := by
      have := IsLocalization.Away.mul_invSelf (S := Localization.Away n) n
      simpa using this
    rw [zsmul_eq_mul]
    push_cast
    rw [← mul_assoc, ← mul_pow, hm, one_pow, one_mul]
  rw [hx, map_zsmul, smul_eq_mul]
  exact dvd_mul_right _ _

end OMA.S_mo_227058.Sol1

open OMA.S_mo_227058.Sol1

theorem OMA.solution : type_of% @OMA.S_mo_227058.main := by
  have h2 := lin_zero 2 (by norm_num)
  have h3 := lin_zero 3 (by norm_num)
  refine ⟨?_, h2, h3, ?_⟩
  · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    exact ⟨-1, 1, by norm_num⟩
  · intro hs
    obtain ⟨p, hp⟩ := hs 1
    dsimp only at hp
    rw [h2 p.1, h3 p.2] at hp
    simp at hp
