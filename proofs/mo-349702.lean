import OMAStatements.S_mo_349702
import Mathlib

-- Problem: mo-349702
-- Upstream: https://mathoverflow.net/questions/349702
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_349702.main := by
  intro R _
  rw [connectedSpace_iff_clopen, PrimeSpectrum.nonempty_iff_nontrivial]
  apply and_congr_right
  intro _
  constructor
  · intro h e he
    have hc : IsClopen (basicOpen e : Set (PrimeSpectrum R)) :=
      PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
    rcases h _ hc with hz | ho
    · left
      apply basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero
      rw [basicOpen_zero]
      exact SetLike.ext' hz
    · right
      apply basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one
      rw [basicOpen_one]
      exact SetLike.ext' ho
  · intro h s hs
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    rcases h e he with rfl | rfl
    · left
      rw [basicOpen_zero]
      rfl
    · right
      rw [basicOpen_one]
      rfl
