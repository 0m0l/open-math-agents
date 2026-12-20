import OMAStatements.S_mo_274979
import Mathlib

namespace OMA.MO274979

open OMA.S_mo_274979

open OMA.S_mo_274979

theorem main' : 
    (∀ F : Rank2FlipData, pair F.D1 F.C1plus = 0 ∧ 0 ≤ pair F.D1 F.C2plus) ∧
    (∀ (F : Rank2FlipData) (D2 : Int × Int),
      0 < pair D2 F.C1 → 0 < pair D2 F.C2 →
      F.baseLocusInR D2 ∧ ¬ F.semiAmplePlus D2) ∧
    (∀ (F : Rank2FlipData) (D2 : Int × Int),
      pair D2 F.C1 < 0 → 0 < pair D2 F.C2plus →
      F.semiAmplePlus D2) ∧
    (∃ (F : Rank2FlipData) (D2 D2' D2'' : Int × Int),
      (F.baseLocusInR D2 ∧ ¬ F.semiAmplePlus D2) ∧
      (pair D2' F.C1 < 0 ∧ ¬ F.semiAmplePlus D2') ∧
      (pair D2'' F.C1 < 0 ∧ F.semiAmplePlus D2''))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F
    refine ⟨?_, le_of_lt F.D1_pos_C2plus⟩
    rw [F.flip_sign_reversal, F.D1_contracts_C1, mul_zero]
  · intro F D2 h1 h2
    refine ⟨F.ampleX_implies_baseLocusInR D2 ⟨h1, h2⟩, fun hs => ?_⟩
    have h3 := (F.semiAmplePlus_implies_nefPlus D2 hs).1
    rw [F.flip_sign_reversal] at h3
    nlinarith [mul_pos F.flipScale_pos h1]
  · intro F D2 h1 h2
    refine F.amplePlus_implies_semiAmplePlus D2 ⟨?_, h2⟩
    rw [F.flip_sign_reversal]
    nlinarith [mul_pos F.flipScale_pos (neg_pos.mpr h1)]
  · refine ⟨
      { D1 := (0, 1)
        C1 := (1, 0)
        C1plus := (-1, 0)
        C2 := (0, 1)
        C2plus := (0, 1)
        flipScale := 1
        flipScale_pos := Int.one_pos
        D1_contracts_C1 := show (0 : ℤ) * 1 + 1 * 0 = 0 by norm_num
        D1_pos_C2 := show (0 : ℤ) < 0 * 0 + 1 * 1 by norm_num
        D1_pos_C2plus := show (0 : ℤ) < 0 * 0 + 1 * 1 by norm_num
        flip_sign_reversal := fun D =>
          show D.1 * (-1) + D.2 * 0 = -1 * (D.1 * 1 + D.2 * 0) by ring
        semiAmplePlus := fun D =>
          0 ≤ OMA.S_mo_274979.pair D (-1, 0) ∧ 0 ≤ OMA.S_mo_274979.pair D (0, 1)
        semiAmplePlus_implies_nefPlus := fun D h => h
        amplePlus_implies_semiAmplePlus := fun D h => ⟨le_of_lt h.1, le_of_lt h.2⟩
        baseLocusInR := fun _ => True
        ampleX_implies_baseLocusInR := fun _ _ => trivial },
      (1, 1), (-1, -1), (-1, 1), ?_, ?_, ?_⟩
    · refine ⟨trivial, fun h => ?_⟩
      have h1 : (0 : ℤ) ≤ 1 * (-1) + 1 * 0 := h.1
      norm_num at h1
    · refine ⟨?_, fun h => ?_⟩
      · show (-1 : ℤ) * 1 + (-1) * 0 < 0
        norm_num
      · have h1 : (0 : ℤ) ≤ (-1) * 0 + (-1) * 1 := h.2
        norm_num at h1
    · refine ⟨?_, ?_⟩
      · show (-1 : ℤ) * 1 + 1 * 0 < 0
        norm_num
      · show (0 : ℤ) ≤ (-1) * (-1) + 1 * 0 ∧ (0 : ℤ) ≤ (-1) * 0 + 1 * 1
        norm_num

end OMA.MO274979

theorem OMA.solution : type_of% @OMA.S_mo_274979.main := by
  exact OMA.MO274979.main'
