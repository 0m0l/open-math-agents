import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_9

/-! Mahler: for a Z-number each floor of `x * (3 / 2) ^ n` determines the next one, so the first floor
determines the Z-number. Hence there are only countably many. -/

open Int Set
theorem OMA.solution : type_of% @Bugeaud09.problem_10_9.variants.measure_zero := by
  let F (x : ℝ) n := ⌊x * 1.5 ^ n * 1.5⌋
  let q x (u : IsZNumber x) n : |4 * F x (n + 1) - 6 * F x n - 1| < 3 := by
    let h := u.2
    rify
    grind [floor_le, fract, h (n + 2)]
  apply ((mapsTo_univ (F · 0) _).countable_of_injOn ?_ countable_univ).measure_zero
  intro a u b v h
  by_contra
  let ⟨n, w⟩ := pow_unbounded_of_one_lt |a - b|⁻¹ (y := 1.5) (by grind)
  let z := abs_sub_lt_one_of_floor_eq_floor (n.rec h (by grind) : F a n = F b n)
  field_simp at w
  simp [← sub_mul] at z
  bound
