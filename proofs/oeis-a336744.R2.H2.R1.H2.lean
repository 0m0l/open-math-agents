import OMAReductions.R_oeis_a336744_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Four fixed progressions and a family indexed by a quartic modulus.
theorem OMA.solution : OMA.R_oeis_a336744_R2_H2_R1.H2 := by
  intro b hb
  rcases hb with h | h | h | h | h
  · let t := b / 65
    rw [show b = 65*t+50 by unfold t; omega]
    refine ⟨53*t+41, 31*t+24, 58*t+45, 9*t+7, ?_, ?_, ?_, ?_, ?_, by ring, by ring⟩
    all_goals omega
  · let t := b / 101
    rw [show b = 101*t+31 by unfold t; omega]
    refine ⟨25*t+8, 53*t+17, 34*t+11, 37*t+12, ?_, ?_, ?_, ?_, ?_, by ring, by ring⟩
    all_goals omega
  · let t := b / 101
    rw [show b = 101*t+88 by unfold t; omega]
    refine ⟨65*t+57, 57*t+50, 74*t+65, 33*t+29, ?_, ?_, ?_, ?_, ?_, by ring, by ring⟩
    all_goals omega
  · let t := b / 205
    rw [show b = 205*t+124 by unfold t; omega]
    refine ⟨74*t+45, 133*t+81, 113*t+69, 49*t+30, ?_, ?_, ?_, ?_, ?_, by ring, by ring⟩
    all_goals omega
  · obtain ⟨j, t, rfl⟩ := h
    refine ⟨2*t+1, (8*j^3+20*j^2+22*j+9)*t + (4*j^3+12*j^2+13*j+5),
      (4*j^2+8*j+5)*t + (2*j^2+5*j+3), (4*j^2+4*j+3)*t + (2*j^2+3*j+2),
      ?_, ?_, ?_, ?_, by omega, by ring, by ring⟩
    all_goals (ring_nf; omega)
