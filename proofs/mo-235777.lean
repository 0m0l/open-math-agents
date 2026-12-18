import OMAStatements.S_mo_235777

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  rw [Polynomial.bernoulli_def, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_monomial]
  have key : ∀ j : ℕ, z ^ j = z ^ (j % m) := by
    intro j
    conv_lhs => rw [← Nat.div_add_mod j m, pow_add, pow_mul, hz, one_pow, one_mul]
  simp only [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (n+1)) (t := Finset.range m)
    (g := fun j => j % m) (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [key j, hj.2]
  simp only [map_mul, map_natCast, Rat.coe_castHom]
