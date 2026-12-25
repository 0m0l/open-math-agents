import OMAStatements.S_mo_271412
import Mathlib

namespace OMA.P_mo_271412
open OMA.S_mo_271412

theorem isMin (Q : QuotientStackData) : IsMinTrdeg Q (Q.dimX - Q.dimOrbit) :=
  ⟨Q.trdeg_ge_moduli, ⟨Q.splitRep, Q.splitRep_trdeg⟩⟩

theorem stack_eq (Q : QuotientStackData) : stackDim Q + Q.dimStab = Q.dimX - Q.dimOrbit := by
  have := Q.orbit_stab; unfold stackDim; omega

theorem uniq (Q : QuotientStackData) (d e : Int) (hd : IsMinTrdeg Q d) (he : IsMinTrdeg Q e) :
    d = e := by
  obtain ⟨hd1, r, hr⟩ := hd
  obtain ⟨he1, s, hs⟩ := he
  have := hd1 s; have := he1 r; omega

end OMA.P_mo_271412

open OMA.S_mo_271412 OMA.P_mo_271412 in
/-- The minimal transcendence degree is attained by the split representative and equals dim X - dim orbit = stack dimension + generic stabilizer dimension; all specific cases are arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_271412.main := by
  refine ⟨fun Q => ?_, fun Q1 Q2 => ?_, fun Q dimZ hZ => ?_, fun g r dimGL hg hr hGL => ?_,
    fun n hn => ?_⟩
  · have hm : IsMinTrdeg Q (stackDim Q + Q.dimStab) := by rw [stack_eq]; exact isMin Q
    refine ⟨hm, fun d hd => uniq Q d _ hd hm, fun d hd => ?_, fun h0 => ?_⟩
    · rw [uniq Q d _ hd hm]; ring
    · rw [h0, add_zero] at hm; exact hm
  · refine ⟨?_, ?_⟩
    · simp only [stackDim, prodStack]; ring
    · convert isMin (prodStack Q1 Q2) using 1
      have := Q1.orbit_stab; have := Q2.orbit_stab
      simp only [stackDim, prodStack]; linarith
  · refine ⟨?_, ?_⟩
    · simp only [stackDim, rigidifyStack]; ring
    · convert isMin (rigidifyStack Q dimZ hZ) using 1
      have := Q.orbit_stab
      simp only [stackDim, rigidifyStack]; linarith
  · intro B Brig
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [B, stackDim, bunStackData]; ring
    · convert isMin B using 1
      simp only [B, bunStackData]; ring
    · simp only [Brig, B, stackDim, rigidifyStack, bunStackData]; ring
    · simp only [Brig, B, rigidifyStack, bunStackData]; ring
    · convert isMin Brig using 1
      simp only [Brig, B, rigidifyStack, bunStackData]; ring
  · refine ⟨?_, ?_, ?_⟩
    · simp only [stackDim, trivialGmAction, freeGmAction]
    · convert isMin (trivialGmAction n) using 1
      simp only [trivialGmAction]; ring
    · convert isMin (freeGmAction n hn) using 1
      simp only [freeGmAction]
