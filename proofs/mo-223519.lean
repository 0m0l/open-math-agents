import OMAStatements.S_mo_223519
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_223519.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x1 x2
    dsimp only [OMA.S_mo_223519.aHat1, OMA.S_mo_223519.aHat2,
      OMA.S_mo_223519.hirzebruchL1, OMA.S_mo_223519.hirzebruchL2]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro p1
    dsimp only [OMA.S_mo_223519.aHat1, OMA.S_mo_223519.hirzebruchL1]
    ring
  · intro ph0 ph4 p1 hph0 hp1 heq
    have h1 := congrArg Prod.fst heq
    dsimp only [OMA.S_mo_223519.phStarAHat, OMA.S_mo_223519.phStarL,
      OMA.S_mo_223519.aHat1, OMA.S_mo_223519.hirzebruchL1] at h1
    have hmul : ph0 * p1 = 0 := by
      have hdiff : (ph4 + ph0 * (-p1 / 24)) - (ph4 + ph0 * (p1 / 3)) = 0 := sub_eq_zero.mpr h1
      have hfac : (ph4 + ph0 * (-p1 / 24)) - (ph4 + ph0 * (p1 / 3)) = -(3 / 8 : ℚ) * (ph0 * p1) := by ring
      rw [hfac] at hdiff
      have hne : (-(3 / 8 : ℚ)) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    exact (mul_ne_zero hph0 hp1) hmul
  · refine ⟨by decide, ?_, ?_⟩
    · dsimp only [OMA.S_mo_223519.hirzebruchL1]
      norm_num
    · dsimp only [OMA.S_mo_223519.aHat1]
      norm_num
  · have hK3 : OMA.S_mo_223519.aHat1 (-48) = 2 := by
      dsimp only [OMA.S_mo_223519.aHat1]
      norm_num
    refine ⟨hK3, ?_, ?_⟩
    · dsimp only [OMA.S_mo_223519.phStarAHat]
      rw [hK3]
      norm_num
    · intro n
      rw [hK3]
      refine ⟨?_, ?_⟩
      · rw [← mul_pow]
        norm_num
      · exact pow_ne_zero n (by norm_num)
