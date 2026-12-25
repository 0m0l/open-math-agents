import OMAReductions.R_oeis_a282561_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

private lemma norm_identity (x y t : ℕ) (h : t^2 + y = 2*x) :
    5*(x^2+y^2) = t^4 + (x+2*y)^2 := by
  zify at h ⊢
  linear_combination -(t^2+2*x-y) * h

private theorem diag (x y : ℕ) (h : IsSquare (2 * (x : ℤ) - y)) :
    ∃ t b : ℕ, t^2 ≤ 2*b ∧ 5 ∣ 2*t^2+b ∧ 5*(x^2+y^2) = t^4+b^2 := by
  obtain ⟨a, ha⟩ := h
  have ht : a.natAbs^2 + y = 2*x := by
    zify
    rw [sq_abs, sq]
    omega
  exact ⟨a.natAbs, x+2*y, by omega, ⟨x, by omega⟩, norm_identity x y _ ht⟩

private theorem undiag (t b : ℕ) (hle : t^2 ≤ 2*b) (hd : 5 ∣ 2*t^2+b) :
    ∃ x y : ℕ, IsSquare (2 * (x : ℤ) - y) ∧ 5*(x^2+y^2) = t^4+b^2 := by
  obtain ⟨x, hx⟩ := hd
  let y := (2*b - t^2)/5
  have ht : t^2 + y = 2*x := by dsimp [y]; omega
  have hb : b = x + 2*y := by omega
  refine ⟨x, y, ⟨(t : ℤ), ?_⟩, hb.symm ▸ norm_identity x y t ht⟩
  zify at ht
  rw [← sq]
  omega

theorem OMA.solution : OMA.R_oeis_a282561_R1_H1_R1.H1 :=
  ⟨diag, undiag⟩
