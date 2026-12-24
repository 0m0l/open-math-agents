import OMAStatements.S_mo_254615

open OMA.S_mo_254615

namespace OMA.P_mo_254615

lemma bounds_of_dvd {a : ℤ} {n : ℕ} (hn : n ≠ 0) (ha : a ∣ (n : ℤ)) :
    -(n : ℤ) ≤ a ∧ a ≤ (n : ℤ) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hab := Int.natAbs_le_of_dvd_ne_zero ha hn'
  have hcast : (a.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hab
  obtain h | h := Int.natAbs_eq a <;> omega

end OMA.P_mo_254615

theorem OMA.solution : type_of% @OMA.S_mo_254615.main := by
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hc : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  have hi : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  constructor
  · rw [← hi, ← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn0 le_rfl, hc]
  · have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
    have he :
        ((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          fun p => p.1 * p.2 = (n : ℤ)) = (n : ℤ).divisorsAntidiag := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Int.mem_divisorsAntidiag]
      constructor
      · exact fun h => ⟨h.2, hn'⟩
      · rintro ⟨h, _⟩
        have h₁ : p.1 ∣ (n : ℤ) := ⟨p.2, h.symm⟩
        have h₂ : p.2 ∣ (n : ℤ) := ⟨p.1, by simpa only [mul_comm] using h.symm⟩
        exact ⟨⟨OMA.P_mo_254615.bounds_of_dvd hn0 h₁,
          OMA.P_mo_254615.bounds_of_dvd hn0 h₂⟩, h⟩
    rw [he, Int.divisorsAntidiag_natCast, Finset.card_disjUnion, Finset.card_map,
      Finset.card_map, hc, two_mul]
