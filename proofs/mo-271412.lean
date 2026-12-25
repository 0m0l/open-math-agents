import OMAStatements.S_mo_271412

namespace OMA.S_mo_271412_Proof

open OMA.S_mo_271412

private lemma isMinTrdeg_main (Q : QuotientStackData) :
    IsMinTrdeg Q (stackDim Q + Q.dimStab) := by
  have horb := Q.orbit_stab
  refine ⟨fun r => ?_, ⟨Q.splitRep, ?_⟩⟩
  · have hr := Q.trdeg_ge_moduli r
    simp only [stackDim]
    omega
  · have hs := Q.splitRep_trdeg
    simp only [stackDim]
    omega

private lemma isMinTrdeg_unique (Q : QuotientStackData) (d : Int) (h : IsMinTrdeg Q d) :
    d = stackDim Q + Q.dimStab := by
  have hm := isMinTrdeg_main Q
  rcases h with ⟨hle1, r1, hr1⟩
  rcases hm with ⟨hle2, r2, hr2⟩
  have h1 := hle1 r2
  have h2 := hle2 r1
  omega

end OMA.S_mo_271412_Proof

theorem OMA.solution : type_of% @OMA.S_mo_271412.main := by
  open OMA.S_mo_271412 OMA.S_mo_271412_Proof in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    refine ⟨isMinTrdeg_main Q, isMinTrdeg_unique Q, ?_, ?_⟩
    · intro d hd; have := isMinTrdeg_unique Q d hd; omega
    · intro h0
      have := isMinTrdeg_main Q
      rw [h0, Int.add_zero] at this
      exact this
  · intro Q1 Q2
    refine ⟨?_, ?_⟩
    · simp only [stackDim, prodStack]; omega
    · have h := isMinTrdeg_main (prodStack Q1 Q2)
      have heq : stackDim (prodStack Q1 Q2) + (prodStack Q1 Q2).dimStab =
          (stackDim Q1 + Q1.dimStab) + (stackDim Q2 + Q2.dimStab) := by
        simp only [stackDim, prodStack]; omega
      rwa [heq] at h
  · intro Q dimZ hZ
    refine ⟨?_, ?_⟩
    · simp only [stackDim, rigidifyStack]; omega
    · have h := isMinTrdeg_main (rigidifyStack Q dimZ hZ)
      have heq : stackDim (rigidifyStack Q dimZ hZ) + (rigidifyStack Q dimZ hZ).dimStab =
          stackDim Q + Q.dimStab := by
        simp only [stackDim, rigidifyStack]; omega
      rwa [heq] at h
  · intro g r dimGL hg hr hGL
    dsimp only
    let B := bunStackData g r hg hr dimGL hGL
    let Brig := rigidifyStack B 1 (Int.le_refl 1)
    have hBdim : stackDim B = ((g : Int) - 1) * (r : Int) ^ 2 := by
      simp only [B, stackDim, bunStackData]; omega
    have hBrigdim : stackDim Brig = ((g : Int) - 1) * (r : Int) ^ 2 + 1 := by
      simp only [Brig, B, stackDim, rigidifyStack, bunStackData]; omega
    refine ⟨hBdim, ?_, hBrigdim, ?_, ?_⟩
    · have h := isMinTrdeg_main B
      rw [hBdim] at h
      exact h
    · simp only [Brig, B, rigidifyStack, bunStackData]; omega
    · have h := isMinTrdeg_main Brig
      have heq : stackDim Brig + Brig.dimStab = ((g : Int) - 1) * (r : Int) ^ 2 + 1 := by
        simp only [Brig, B, stackDim, rigidifyStack, bunStackData]; omega
      rwa [heq] at h
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · simp only [stackDim, trivialGmAction, freeGmAction]
    · have h := isMinTrdeg_main (trivialGmAction n)
      have heq : stackDim (trivialGmAction n) + (trivialGmAction n).dimStab = (n : Int) := by
        simp only [stackDim, trivialGmAction]; omega
      rwa [heq] at h
    · have h := isMinTrdeg_main (freeGmAction n hn)
      have heq : stackDim (freeGmAction n hn) + (freeGmAction n hn).dimStab = (n : Int) - 1 := by
        simp only [stackDim, freeGmAction]; omega
      rwa [heq] at h
