import OMAStatements.S_oeis_a246535

namespace OMA.S_oeis_a246535

theorem finite_test (n m : ℕ) :
    Good n m ↔ ∀ b : ℕ, 2 ≤ b → b ^ n ≤ m → distinct b m ≤ n := by
  constructor
  · exact fun h b hb _ => h b hb
  · intro h b hb
    by_cases hpow : b ^ n ≤ m
    · exact h b hb hpow
    · exact (List.toFinset_card_le (l := Nat.digits b m)).trans
        ((Nat.digits_length_le_iff (show 1 < b from hb) m).mpr (Nat.lt_of_not_ge hpow))

end OMA.S_oeis_a246535

open OMA.S_oeis_a246535

theorem OMA.solution : type_of% @OMA.S_oeis_a246535.main := by
  refine ⟨fun n m _ => finite_test n m, ?_, ?_, ?_, ?_⟩
  · apply (finite_test 6 2610787117).mpr
    intro b hb hpow
    have hsmall : b < 38 := by
      by_contra! hlarge
      have h : 38 ^ 6 ≤ 2610787117 := (Nat.pow_le_pow_left hlarge 6).trans hpow
      exact (by decide : ¬ 38 ^ 6 ≤ 2610787117) h
    have hcert : ∀ i : Fin 38, 2 ≤ i.val → distinct i.val 2610787117 ≤ 6 := by decide
    exact hcert ⟨b, hsmall⟩ hb
  · intro h
    exact (by decide : ¬ distinct 8 2610787118 ≤ 6) (h 8 (by decide))
  · decide
  · decide
