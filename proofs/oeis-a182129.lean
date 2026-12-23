import OMAStatements.S_oeis_a182129

/- Michel Lagneau's A182129. First proof #24522, earlier shortening #60714.
   Choose a decimal length L = 10^t. Each value below 10^L has digit sum
   at most 9L, and raising to the n-th power still gives fewer than 10^L. -/
open OMA.S_oeis_a182129

theorem OMA.solution : type_of% @OMA.S_oeis_a182129.main := by
  intro n k hn _
  let t := n + k
  have ht : t ≠ 0 := by dsimp [t]; omega
  have htwo : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have hexp : (t + 1) * n < 10 ^ t := calc
    (t + 1) * n ≤ 2 ^ t * 2 ^ t :=
      Nat.mul_le_mul htwo ((show n ≤ t + 1 by dsimp [t]; omega).trans htwo)
    _ = 4 ^ t := (Nat.mul_pow 2 2 t).symm
    _ < 10 ^ t := Nat.pow_lt_pow_left (by decide) ht
  let B := 10 ^ (10 ^ t)
  have stable : Set.MapsTo (f n) (Set.Iio B) (Set.Iio B) := by
    intro x hx
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx
    have hsum := List.sum_le_card_nsmul (Nat.digits 10 x) 9
      (fun d hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd))
    change (Nat.digits 10 x).sum ^ n < 10 ^ (10 ^ t)
    calc
      _ ≤ (10 ^ (t + 1)) ^ n := by
        apply Nat.pow_le_pow_left
        rw [pow_succ]
        simpa [nsmul_eq_mul] using
          hsum.trans (Nat.mul_le_mul hlen (by decide : 9 ≤ 10))
      _ = 10 ^ ((t + 1) * n) := (pow_mul _ _ _).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) hexp
  have hk : k ∈ Set.Iio B :=
    ((show k ≤ t by dsimp [t]; omega).trans_lt (Nat.lt_pow_self (by decide : 1 < 10))).trans
      (Nat.lt_pow_self (by decide : 1 < 10))
  exact (Set.finite_Iio B).exists_lt_map_eq_of_forall_mem (fun i => stable.iterate i hk)
