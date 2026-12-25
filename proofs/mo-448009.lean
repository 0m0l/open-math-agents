import OMAStatements.S_mo_448009

theorem OMA.solution : type_of% @OMA.S_mo_448009.main := by
  refine ⟨fun k _ _ => ?_, fun k _ p _ hp => ?_, fun r m ⟨a, ha⟩ d hd => ?_,
    fun k _ => ⟨inv_involutive.bijective, neg_involutive.bijective⟩⟩
  · have h := Nat.card_units k
    exact ⟨h, ⟨fun e => by
      have := Nat.card_congr (e.trans Multiplicative.toAdd)
      have := Nat.card_pos (α := k)
      omega⟩⟩
  · have := Fact.mk hp
    have hgm : ∀ u : kˣ, u ^ p = 1 ↔ u = 1 := fun u => ⟨fun h => Units.ext (sub_eq_zero.1
      (eq_zero_of_pow_eq_zero (n := p) (by rw [sub_pow_char, ← Units.val_pow_eq_pow_val, h]; simp))),
      fun h => by simp [h]⟩
    exact ⟨hgm, fun x => by simp, ⟨fun e => by
      have := (hgm (e.symm (.ofAdd 1))).1 (by rw [← map_pow, ← ofAdd_nsmul]; simp)
      simp at this⟩⟩
  · have : (d : ℤ) ∣ 1 := ha ▸ Finset.dvd_sum fun i _ => (Int.natCast_dvd_natCast.2 (hd i)).mul_left _
    exact Nat.dvd_one.1 (mod_cast this)
