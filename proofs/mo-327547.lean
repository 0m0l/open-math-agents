import OMAStatements.S_mo_327547
import Mathlib

-- Problem: mo-327547
-- Upstream: https://mathoverflow.net/questions/327547
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_327547
open OMA.S_mo_327547

lemma binom_eq (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [binom, Nat.choose_succ_succ, ih, ih]

end OMA.Aux_mo_327547

open OMA.S_mo_327547 OMA.Aux_mo_327547

theorem OMA.solution : type_of% @OMA.S_mo_327547.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    unfold weierC4 weierC6 weierDelta
    refine ⟨by ring, by simp, ?_⟩
    constructor
    · rintro ⟨ha, hb⟩
      have h : A = 0 := by simpa using ha
      subst A
      simpa using hb
    · rintro ⟨rfl, rfl⟩
      simp
  · intro m x
    induction m with
    | zero => simp [gaSeries, gmSeries]
    | succ m ih =>
      constructor
      · rw [gaSeries, ih.1, Nat.cast_succ]
        ring
      · rw [gmSeries, pow_succ, ← ih.2]
        ring
  · intro p hp
    constructor
    · refine ⟨1, le_rfl, ?_⟩
      have hn : p ≠ 0 := by omega
      simp only [pow_one, gmPSeriesCoeff, if_neg hn, binom_eq, Nat.choose_self, Nat.cast_one]
      norm_cast
      exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp
    · rintro ⟨k, _, hk⟩
      apply hk
      unfold gaPSeriesCoeff
      split <;> simp
