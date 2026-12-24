import OMAReductions.R_oeis_a182481_R1_H2_R1

open Nat

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 1442401 && Nat.beq (Nat.gcd p (Nat.factorial 1200)) 1

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  have := (coprime_factorial_iff (by omega)).1 h.2
  by_contra d
  nlinarith [minFac_sq_le_self (by omega) d]

theorem OMA.solution : OMA.R_oeis_a182481_R1_H2_R1.H1 := by
  have : (List.range' 1001 1500).all fun n => (List.range' 1 99).any fun k => Q (Nat.sub (Nat.mul (Nat.mul 6 k) n) 1) && Q (Nat.add (Nat.mul (Nat.mul 6 k) n) 1) := by decide +kernel
  intro n _ a b
  simp [List.mem_range'_1] at this
  obtain ⟨k, ⟨c, -⟩, e, f⟩ := this n a (by omega)
  exact ⟨k, c, P e, P f⟩
