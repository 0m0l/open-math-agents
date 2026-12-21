import OMAStatements.S_mo_309113
import Mathlib

-- Problem: mo-309113
-- Upstream: https://mathoverflow.net/questions/309113
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_309113

namespace OMA.Aux_mo_309113

lemma bound {p : Nat → Nat} (hp : IsPerversity p) (k : Nat) (hk : 2 ≤ k) :
    p k ≤ k - 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp [hp.1]
  | succ k hk ih =>
    have := (hp.2 k hk).2
    omega

end OMA.Aux_mo_309113

open OMA.Aux_mo_309113

theorem OMA.solution : type_of% @OMA.S_mo_309113.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i x
    fin_cases i <;> fin_cases x <;> simp [cwNotStratified]
  · intro h
    have bad := h 1 0 ⟨0, rfl, by simp [cwNotStratified]⟩ 1 rfl
    exact (by simp [cwNotStratified] : ¬ cwNotStratified.inClosure 1 1) bad
  · intro p hp
    refine ⟨bound hp, ⟨by simp [dualPerv], ?_⟩, ?_, ?_⟩
    · intro k hk
      have := hp.2 k hk
      unfold dualPerv
      omega
    · intro k hk
      have := bound hp k hk
      unfold dualPerv
      omega
    · intro k hk
      have := bound hp k hk
      unfold dualPerv
      omega
  · unfold IsPerversity dualPerv zeroPerv topPerv lowerMidPerv upperMidPerv
    repeat' first | apply And.intro | (intro h) | omega
  · intro n p b hn hp symm i hi
    have := bound hp n hn
    have hd : dualPerv p n = n - 2 - p n := rfl
    simp only [ihSuspBetti]
    split_ifs <;> first | rfl | omega | (apply (symm _ (by omega)).trans; congr 1; omega)
  · decide
  · intro i hi
    interval_cases i <;> decide
