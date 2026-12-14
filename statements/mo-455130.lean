import Mathlib

/-!
# Contractibility of the pseudo-boundary of the Hilbert cube

Source: https://mathoverflow.net/questions/455130
Credit: @Aryan-Poonacha

I wonder whether B(Q) is a contractible and locally contractible space.
The coordinate n below is the source's positive index n+1. The topology is
the subspace topology of the real Hilbert space ℓ². I use local
contractibility in the sense of null-homotopic neighborhood inclusions.
Both asks are included. There was no accepted answer on 2026-11-29 UTC.
The affirmative answers and the coordinate homotopy here are my own.
-/

namespace OMA.S_mo_455130

open scoped lp

noncomputable def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)^2

def pseudoBoundary : Set ℓ²(ℕ, ℝ) :=
  {x | (∀ n, 0 ≤ x n ∧ x n ≤ width n) ∧ ∃ n, x n = 0 ∨ x n = width n}

theorem main : ContractibleSpace pseudoBoundary ∧ LocallyContractibleSpace pseudoBoundary := by
  sorry

end OMA.S_mo_455130
