import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
import Mathlib

/-!
Write `m = p * a`. Then `a < p` (from `m < p ^ 2`) and `p ≤ 2 * a` (from `p * (p + 1) ≤ 2 * m`).
So `p` divides `(2a)!` but not `a!`, and `(2a)! = centralBinom a * a! * a!` gives
`p ∣ centralBinom a`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H3 := by
  intro p m hp hpm hm hpp
  obtain ⟨a, rfl⟩ := hpm
  have hp0 : 0 < p := hp.pos
  rw [Nat.mul_div_cancel_left a hp0]
  have ha : a < p := by
    by_contra h
    push_neg at h
    have h1 : p * p ≤ p * a := Nat.mul_le_mul_left p h
    rw [sq] at hm
    omega
  have h2a : p ≤ 2 * a := by
    have h1 : p * (p + 1) ≤ p * (2 * a) := by
      calc p * (p + 1) ≤ 2 * (p * a) := hpp
        _ = p * (2 * a) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hp0
    omega
  have hfac : (2 * a).choose a * a.factorial * a.factorial = (2 * a).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
    rwa [show 2 * a - a = a by omega] at h
  have hdvd : p ∣ (2 * a).choose a * a.factorial * a.factorial := by
    rw [hfac]
    exact Nat.dvd_factorial hp0 h2a
  have hna : ¬ p ∣ a.factorial := by
    rw [hp.dvd_factorial]
    omega
  rw [Nat.centralBinom_eq_two_mul_choose]
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
    · exact h'
    · exact absurd h' hna
  · exact absurd h hna
