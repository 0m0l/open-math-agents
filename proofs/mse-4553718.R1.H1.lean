import OMAReductions.R_mse_4553718_R1

/-! The out-shuffle returns every card to its place after `orderOf 2 (mod 2n - 1)` rounds. -/

open OMA.S_mse_4553718

namespace MSE4553718

/-- Below the last position the out-shuffle is doubling modulo `m = 2n - 1`. -/
theorem shuffle_eq (n m y : ℕ) (hn : 0 < n) (hm : m = 2 * n - 1) (hy : y < m) :
    outShuffle n y = (2 * y) % m := by
  unfold outShuffle
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · have h1 : 2 * y = (2 * (y - n) + 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The last position is fixed. -/
theorem shuffle_last (n m : ℕ) (hn : 0 < n) (hm : m = 2 * n - 1) : outShuffle n m = m := by
  unfold outShuffle
  rw [if_neg (by omega)]
  omega

theorem iterate_eq (n m : ℕ) (hn : 0 < n) (hm : m = 2 * n - 1) (i : ℕ) (hi : i < m) (k : ℕ) :
    (outShuffle n)^[k] i = (2 ^ k * i) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shuffle_eq n m _ hn hm (Nat.mod_lt _ (by omega)),
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    ring

end MSE4553718

/-- `2` is a unit modulo the odd number `m = 2n - 1`, so its order `k` is positive, and
`2 ^ k ≡ 1 (mod m)` makes the `k`-th iterate of the shuffle the identity on all `2n` positions. -/
theorem OMA.solution : OMA.R_mse_4553718_R1.H1 := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * n - 1 := ⟨_, rfl⟩
  rw [← hm, Set.mem_ofPred_eq]
  have : NeZero m := ⟨by omega⟩
  have hodd : Nat.Coprime 2 m := by
    rw [Nat.coprime_two_left]
    exact ⟨n - 1, by omega⟩
  have hpos : 0 < orderOf (2 : ZMod m) := by
    have h := orderOf_pos (ZMod.unitOfCoprime 2 hodd)
    rw [← orderOf_units, ZMod.coe_unitOfCoprime] at h
    exact_mod_cast h
  refine ⟨hpos, ?_⟩
  intro i hi
  have hk : (2 : ZMod m) ^ orderOf (2 : ZMod m) = 1 := pow_orderOf_eq_one _
  have hk' : 2 ^ orderOf (2 : ZMod m) % m = 1 % m := by
    have h2 : ((2 ^ orderOf (2 : ZMod m) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      push_cast
      exact hk
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
  have hiter : (outShuffle n)^[orderOf (2 : ZMod m)] i = i := by
    rcases Nat.lt_or_ge i m with h | h
    · rw [MSE4553718.iterate_eq n m hn hm i h, Nat.mul_mod, hk', ← Nat.mul_mod, one_mul,
        Nat.mod_eq_of_lt h]
    · have hi' : i = m := by omega
      rw [hi']
      exact Function.iterate_fixed (MSE4553718.shuffle_last n m hn hm) _
  rw [hiter]
