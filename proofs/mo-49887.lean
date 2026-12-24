import OMAStatements.S_mo_49887

theorem OMA.solution : type_of% @OMA.S_mo_49887.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp n R _ _ _ u hu
    have : Fact p.Prime := ⟨hp⟩
    have h1 : ((u : R) - 1) ^ (p ^ n) = 0 := by
      rw [sub_pow_char_pow, one_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, sub_self]
    have h2 : (u : R) - 1 = 0 := IsReduced.eq_zero _ ⟨_, h1⟩
    ext
    simpa [sub_eq_zero] using h2
  · intro p hp n hn
    have : Fact p.Prime := ⟨hp⟩
    let e : TrivSqZeroExt (ZMod p) (ZMod p) := TrivSqZeroExt.inr 1
    have he : e * e = 0 := by
      simp [e]
    refine ⟨⟨1 + e, 1 - e, ?_, ?_⟩, ?_, ?_⟩
    · have : (1 + e) * (1 - e) = 1 - e * e := by ring
      rw [this, he, sub_zero]
    · have : (1 - e) * (1 + e) = 1 - e * e := by ring
      rw [this, he, sub_zero]
    · intro h
      have := congrArg (fun v : (TrivSqZeroExt (ZMod p) (ZMod p))ˣ => TrivSqZeroExt.snd (v : TrivSqZeroExt (ZMod p) (ZMod p))) h
      simp [e] at this
    · ext
      · simp [e, TrivSqZeroExt.fst_pow]
      · rw [Units.val_pow_eq_pow_val]
        simp only [Units.val_one]
        rw [TrivSqZeroExt.snd_pow_of_smul_comm]
        · have hp0 : ((p ^ n : ℕ) : ZMod p) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self p (by omega)
          simp [e, nsmul_eq_mul, hp0]
        · simp [e]
  · intro p l _ hl hlp n
    have : NeZero ((l ^ n : ℕ) : ZMod p) := by
      constructor
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (Fact.out) hl).mp ((Fact.out : p.Prime).dvd_of_dvd_pow h)
      exact hlp this.symm
    have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
    refine (Nat.card_congr (Equiv.subtypeEquivRight (fun u => (mem_rootsOfUnity _ _).symm))).trans ?_
    exact HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure (ZMod p)) (l ^ n)
  · intro p hp hp2 n u hu
    rcases Int.units_eq_one_or u with h | h
    · exact h
    · exfalso
      have hodd : Odd (p ^ n) := (hp.odd_of_ne_two hp2).pow
      rw [h, hodd.neg_one_pow] at hu
      exact absurd hu (by decide)
  · intro n hn
    refine ⟨by decide, ?_⟩
    have : Even (2 ^ n) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact this.neg_one_pow
