import OMAStatements.S_oeis_a134641

/-!
Artur Jasinski's sequence, with the digit-sum observation of Charles R Greathouse IV.
Statement #9092, first Lean proof #10440 (LAPRAI), shorter proof #80416 (VashaTS).
Doubling the digit sum treats both base parities at once.
-/

private def numeral {b : ℕ} (σ : Equiv.Perm (Fin b)) : ℕ :=
  ∑ i : Fin b, (σ i : ℕ) * b ^ (i : ℕ)

private theorem base_bound {d : ℕ} (σ : Equiv.Perm (Fin (d+1))) (hp : (numeral σ).Prime) :
    d ≤ 2 := by
  by_contra! h
  let S := ∑ i : Fin (d+1), (σ i : ℕ)
  have hS : S * 2 = (d+1)*d := by
    dsimp [S]
    rw [Equiv.sum_comp σ (fun i => (i : ℕ)), Fin.sum_univ_eq_sum_range (fun i => i) (d+1)]
    simpa using Finset.sum_range_id_mul_two (d+1)
  have lower : S ≤ numeral σ := Finset.sum_le_sum fun i _ =>
    Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
  have less : d < numeral σ := by nlinarith
  have modEq : (numeral σ : ZMod d) = (S : ZMod d) := by
    simp [numeral, S, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  have dv : d ∣ numeral σ * 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, modEq, ← Nat.cast_mul, hS, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) less)
  have := Nat.le_of_dvd (by decide : 0 < 2) (cop.symm.dvd_of_dvd_mul_left dv)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a134641.main := by
  intro p hp
  constructor
  · rintro ⟨b,hb,σ,rfl⟩
    cases b with
    | zero => omega
    | succ d =>
      change (numeral σ).Prime at hp
      change numeral σ ∈ _
      have bound := base_bound σ hp
      interval_cases d <;> revert σ <;> decide +kernel
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨2, by decide, (by decide : ∃ σ : Equiv.Perm (Fin 2), _ = numeral σ)⟩
      | exact ⟨3, by decide, (by decide : ∃ σ : Equiv.Perm (Fin 3), _ = numeral σ)⟩
