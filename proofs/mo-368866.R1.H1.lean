import OMAReductions.R_mo_368866_R1

/-! Credit: @bigdegenenergy. -/

private theorem residueObstruction (x y z m : ℕ) (hm : m = 3 ∨ m = 4)
    (hlarge : 21 < z) (hy : y % m = 1) : x ^ 2 + y ^ 3 ≠ z.factorial := by
  intro h
  have hd : m ∣ z.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hz : z.factorial % m = 0 := Nat.mod_eq_zero_of_dvd hd
  have hxmod : Nat.ModEq m (x % m) x := Nat.mod_mod _ _
  have hymod : Nat.ModEq m 1 y := by
    have hh : Nat.ModEq m (y % m) y := Nat.mod_mod _ _
    simpa only [hy] using hh
  have heq : Nat.ModEq m ((x % m) ^ 2 + 1 ^ 3) (x ^ 2 + y ^ 3) :=
    (hxmod.pow 2).add (hymod.pow 3)
  have he : ((x % m) ^ 2 + 1 ^ 3) % m = 0 := by
    calc
      ((x % m) ^ 2 + 1 ^ 3) % m = (x ^ 2 + y ^ 3) % m := heq
      _ = 0 := by rw [h, hz]
  rcases hm with rfl | rfl
  · have hx : x % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases hrem : x % 3 <;> norm_num [hrem] at he
  · have hx : x % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hrem : x % 4 <;> norm_num [hrem] at he

theorem OMA.solution : OMA.R_mo_368866_R1.H1 := by
  intro x y z hz hy
  rcases hy with hy | hy
  · exact residueObstruction x y z 3 (Or.inl rfl) hz hy
  · exact residueObstruction x y z 4 (Or.inr rfl) hz hy
