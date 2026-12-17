import OMAStatements.S_oeis_a103621
import Mathlib
open OMA.S_oeis_a103621
theorem OMA.disproof : ¬(type_of% @OMA.S_oeis_a103621.main) := by
  intro h
  have shift (n : ℕ) : orbit (n+8) = orbit n+64 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have e := h.1 (n+10) (by omega)
      simp only [show n+10-9 = n+1 by omega,show n+10-1 = n+9 by omega,show n+10-8 = n+2 by omega,a] at e
      change orbit (n+9)+orbit n = orbit (n+8)+orbit (n+1) at e
      change orbit (n+9) = orbit (n+1)+64
      rw [ih] at e; omega
  have block (t r : ℕ) : orbit (8*t+r) = 64*t+orbit r := by
    induction t with
    | zero => simp
    | succ t ih => rw [show 8*(t+1)+r = (8*t+r)+8 by omega,shift,ih]; omega
  have jump (t : ℕ) : sloping (64*t+27) = 64*t+61 := by
    have l := block t 6
    have r := block t 7
    simp only [show orbit 6 = 27 by decide,show orbit 7 = 61 by decide] at l r
    rw [←l]; exact r
  exact absurd (jump 2147483647) (by decide)
