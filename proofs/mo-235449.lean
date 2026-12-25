import OMAStatements.S_mo_235449

open OMA.S_mo_235449

theorem OMA.solution : type_of% @OMA.S_mo_235449.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ I J
    dsimp
    have congruence (K : Ideal R) (u : Rˣ) :
        u ∈ (Units.map (Ideal.Quotient.mk K).toMonoidHom).ker ↔
          (u : R) - 1 ∈ K := by
      rw [MonoidHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact ⟨fun h => congrArg Units.val h, fun h => Units.ext (by simpa using h)⟩
    refine ⟨congruence I, ?_, ?_⟩
    · intro h u hu
      exact (congruence J u).2 (h ((congruence I u).1 hu))
    · intro u hu
      have h := (congruence (I * J) u).1 hu
      exact ⟨(congruence I u).2 (Ideal.mul_le_left h),
        (congruence J u).2 (Ideal.mul_le_right h)⟩
  · intro R _ _ α β
    rw [Ideal.span_singleton_eq_span_singleton]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u⁻¹, by rw [mul_comm (↑u⁻¹ : R) β, ← hu, mul_assoc]; simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u⁻¹, by rw [mul_comm (↑u : R) β, mul_assoc]; simp⟩
  · intro c hc
    haveI : NeZero c := ⟨by omega⟩
    have hcard : Nat.card (ZMod c)ˣ = Nat.totient c := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have hneg : (-1 : (ZMod c)ˣ) ≠ 1 := by
      intro h
      have he : -(1 : ZMod c) = 1 := congrArg Units.val h
      have hz : (2 : ZMod c) = 0 := by
        linear_combination -he
      have hd : c ∣ 2 := (ZMod.natCast_eq_zero_iff 2 c).mp (by exact_mod_cast hz)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    refine ⟨hcard, hneg, ?_⟩
    have hord : orderOf (-1 : (ZMod c)ˣ) = 2 :=
      orderOf_eq_prime (by simp [pow_two]) hneg
    have hs : Nat.card (Subgroup.zpowers (-1 : (ZMod c)ˣ)) = 2 := by
      rw [Nat.card_zpowers, hord]
    rw [← hs, ← hcard]
    exact Subgroup.card_mul_index _
  · exact fun _ _ h => Nat.totient_mul h
