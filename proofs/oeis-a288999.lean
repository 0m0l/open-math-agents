import OMAStatements.S_oeis_a288999
open OMA.S_oeis_a288999 Real Nat
lemma l {q} : ∀ k, (sr^[k+6] (0::0::q))[37]? = some 0
  | 0 => rfl
  | k+1 => l k
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288999.main) := fun h => by
  have : round (11 * √2) = 16 := by
    simp [round_eq, Int.floor_eq_iff]
    constructor <;> nlinarith [sq_sqrt zero_le_two, sqrt_nonneg 2]
  have e : nth IsOne 10 = 37 := by grind [a, h.2.2 11]
  have ⟨N, g⟩ := nth_mem_of_ne_zero (e.trans_ne nofun)
  grind [g (N+6), l N]
