import OMAStatements.S_mo_274979

open OMA.S_mo_274979

namespace OMA.P_mo_274979

def model : Rank2FlipData where
  D1 := (0, 1)
  C1 := (1, 0)
  C1plus := (-1, 0)
  C2 := (0, 1)
  C2plus := (0, 1)
  flipScale := 1
  flipScale_pos := by decide
  D1_contracts_C1 := by decide
  D1_pos_C2 := by decide
  D1_pos_C2plus := by decide
  flip_sign_reversal := by
    intro D
    simp only [pair]
    omega
  semiAmplePlus := fun D => 0 ≤ pair D (-1, 0) ∧ 0 ≤ pair D (0, 1)
  semiAmplePlus_implies_nefPlus := fun _ h => h
  amplePlus_implies_semiAmplePlus := fun _ h => ⟨Int.le_of_lt h.1, Int.le_of_lt h.2⟩
  baseLocusInR := fun _ => True
  ampleX_implies_baseLocusInR := fun _ _ => trivial

end OMA.P_mo_274979

theorem OMA.solution : type_of% @OMA.S_mo_274979.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F
    refine ⟨?_, Int.le_of_lt F.D1_pos_C2plus⟩
    rw [F.flip_sign_reversal, F.D1_contracts_C1]
    omega
  · intro F D2 h1 h2
    refine ⟨F.ampleX_implies_baseLocusInR D2 ⟨h1, h2⟩, ?_⟩
    intro hs
    have hn := (F.semiAmplePlus_implies_nefPlus D2 hs).1
    rw [F.flip_sign_reversal, Int.neg_mul] at hn
    have hp := Int.mul_pos F.flipScale_pos h1
    omega
  · intro F D2 h1 h2
    apply F.amplePlus_implies_semiAmplePlus
    refine ⟨?_, h2⟩
    rw [F.flip_sign_reversal, Int.neg_mul]
    have hp := Int.mul_neg_of_pos_of_neg F.flipScale_pos h1
    omega
  · refine ⟨OMA.P_mo_274979.model, (1, 1), (-1, -1), (-1, 1), ?_, ?_, ?_⟩
    · refine ⟨trivial, ?_⟩
      intro h
      have := h.1
      revert this
      decide
    · refine ⟨by decide, ?_⟩
      intro h
      have := h.2
      revert this
      decide
    · exact ⟨by decide, by decide, by decide⟩
