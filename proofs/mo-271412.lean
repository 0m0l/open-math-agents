import OMAStatements.S_mo_271412

/-!
# Proof for Problem mo-271412
-/

namespace OMA.P_mo_271412

open OMA.S_mo_271412

private lemma min_trdeg_formula (Q : QuotientStackData) :
    IsMinTrdeg Q (stackDim Q + Q.dimStab) := by
  have heq : stackDim Q + Q.dimStab = Q.dimX - Q.dimOrbit := by
    unfold stackDim
    have h := Q.orbit_stab
    omega
  rw [heq]
  exact ⟨Q.trdeg_ge_moduli, ⟨Q.splitRep, Q.splitRep_trdeg⟩⟩

private lemma min_trdeg_unique (Q : QuotientStackData) (d : Int) (hd : IsMinTrdeg Q d) :
    d = stackDim Q + Q.dimStab := by
  have hmin := min_trdeg_formula Q
  rcases hd with ⟨hd_le, r1, hr1⟩
  rcases hmin with ⟨hmin_le, r2, hr2⟩
  have h1 : d ≤ stackDim Q + Q.dimStab := by
    have := hd_le r2
    omega
  have h2 : stackDim Q + Q.dimStab ≤ d := by
    have := hmin_le r1
    omega
  omega

end OMA.P_mo_271412

theorem OMA.solution : type_of% @OMA.S_mo_271412.main := by
  open OMA.S_mo_271412 OMA.P_mo_271412 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    refine ⟨min_trdeg_formula Q, min_trdeg_unique Q, ?_, ?_⟩
    · intro d hd
      have h := min_trdeg_unique Q d hd
      omega
    · intro h0
      have h := min_trdeg_formula Q
      rw [h0, Int.add_zero] at h
      exact h
  · intro Q1 Q2
    refine ⟨?_, ?_⟩
    · unfold stackDim prodStack
      dsimp
      omega
    · have h := min_trdeg_formula (prodStack Q1 Q2)
      have heq :
          stackDim (prodStack Q1 Q2) + (prodStack Q1 Q2).dimStab =
            (stackDim Q1 + Q1.dimStab) + (stackDim Q2 + Q2.dimStab) := by
        unfold stackDim prodStack
        dsimp
        omega
      rw [heq] at h
      exact h
  · intro Q dimZ hZ
    refine ⟨?_, ?_⟩
    · unfold stackDim rigidifyStack
      dsimp
      omega
    · have h := min_trdeg_formula (rigidifyStack Q dimZ hZ)
      have heq :
          stackDim (rigidifyStack Q dimZ hZ) + (rigidifyStack Q dimZ hZ).dimStab =
            stackDim Q + Q.dimStab := by
        unfold stackDim rigidifyStack
        dsimp
        omega
      rw [heq] at h
      exact h
  · intro g r dimGL hg hr hGL
    dsimp
    have hdimB : stackDim (bunStackData g r hg hr dimGL hGL) = ((g : Int) - 1) * (r : Int) ^ 2 := by
      unfold stackDim bunStackData
      dsimp
      omega
    have hminB : IsMinTrdeg (bunStackData g r hg hr dimGL hGL) (((g : Int) - 1) * (r : Int) ^ 2 + 1) := by
      have h := min_trdeg_formula (bunStackData g r hg hr dimGL hGL)
      have hstab : (bunStackData g r hg hr dimGL hGL).dimStab = 1 := rfl
      rw [hdimB, hstab] at h
      exact h
    have hdimBrig :
        stackDim (rigidifyStack (bunStackData g r hg hr dimGL hGL) 1 (Int.le_refl 1)) =
          ((g : Int) - 1) * (r : Int) ^ 2 + 1 := by
      unfold stackDim rigidifyStack bunStackData
      dsimp
      omega
    have hstabBrig :
        (rigidifyStack (bunStackData g r hg hr dimGL hGL) 1 (Int.le_refl 1)).dimStab = 0 := rfl
    have hminBrig :
        IsMinTrdeg (rigidifyStack (bunStackData g r hg hr dimGL hGL) 1 (Int.le_refl 1))
          (((g : Int) - 1) * (r : Int) ^ 2 + 1) := by
      have h := min_trdeg_formula (rigidifyStack (bunStackData g r hg hr dimGL hGL) 1 (Int.le_refl 1))
      rw [hdimBrig, hstabBrig, Int.add_zero] at h
      exact h
    exact ⟨hdimB, hminB, hdimBrig, hstabBrig, hminBrig⟩
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · have h := min_trdeg_formula (trivialGmAction n)
      have heq : stackDim (trivialGmAction n) + (trivialGmAction n).dimStab = (n : Int) := by
        unfold stackDim trivialGmAction
        dsimp
        omega
      rw [heq] at h
      exact h
    · have h := min_trdeg_formula (freeGmAction n hn)
      have heq : stackDim (freeGmAction n hn) + (freeGmAction n hn).dimStab = (n : Int) - 1 := by
        unfold stackDim freeGmAction
        dsimp
        omega
      rw [heq] at h
      exact h
