import OMAReductions.R_oeis_a369615_R1_H1_R1

-- Step oeis-a369615.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a369615.R1.H1.R1
-- Credit: @zepedroc

namespace A369Repunit

/-- The repunit of index a divides the repunit of index a * b, with the same cofactor as for
3 ^ a - 1 and 3 ^ (a * b) - 1. -/
private theorem repunit_mul (a b : ℕ) :
    ∃ c, (3 ^ (a * b) - 1) / 2 = (3 ^ a - 1) / 2 * c ∧ 3 ^ (a * b) - 1 = (3 ^ a - 1) * c := by
  have hdvd : 3 ^ a - 1 ∣ 3 ^ (a * b) - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow (3 ^ a) 1 b
    rwa [one_pow, ← pow_mul] at h
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, ?_, hc⟩
  have hodd : 3 ^ a % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, 3 ^ a - 1 = 2 * u := ⟨(3 ^ a - 1) / 2, by omega⟩
  have hu' : (3 ^ a - 1) / 2 = u := by omega
  rw [hc, hu', hu, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

end A369Repunit

theorem OMA.solution : OMA.R_oeis_a369615_R1_H1_R1.H1 := by
  intro n hp
  by_contra hn
  have hn2 : 2 ≤ n := by
    by_contra h
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> norm_num at hp
  obtain ⟨a, ⟨b, rfl⟩, ha2, hab⟩ := (Nat.not_prime_iff_exists_dvd_lt hn2).mp hn
  obtain ⟨c, hc, hc'⟩ := A369Repunit.repunit_mul a b
  rw [hc] at hp
  have h9 : 3 ^ 2 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
  have hlt : 3 ^ a < 3 ^ (a * b) := Nat.pow_lt_pow_right (by norm_num) hab
  refine Nat.not_prime_mul ?_ ?_ hp
  · omega
  · rintro rfl
    omega
