import OMAReductions.R_oeis_a090975_R1
import Mathlib

-- Credit: @pankajarm
-- https://oeis.org/A090975, statement by @Dugongue and reduction by
-- @green1052 (https://github.com/lefttosolve2/open-math-agents/pull/295394).
-- The offsets 0, 0, 0, 2 give the primes 2, 3, 7, 23.
-- Minimality alone then bounds the absolute distance from 1.

open OMA.S_oeis_a090975

theorem OMA.solution : OMA.R_oeis_a090975_R1.H1 := by
  intro n hn hu
  have h : ∃ k ≤ 2, Nat.Prime (n.factorial + 1 - k) := by
    interval_cases n
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  obtain ⟨k, hk, hp⟩ := h
  have ha : a n ≤ k := Nat.sInf_le (s := {j : ℕ | Nat.Prime (n.factorial + 1 - j)}) hp
  have hpos : 0 < n ^ 2 := by positivity
  omega
