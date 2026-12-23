import OMAReductions.R_oeis_a182481_R1

open Nat

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 491401 && Nat.beq (Nat.gcd p (Nat.factorial (Nat.sub (Nat.sub p 1) (Nat.sub (Nat.sub p 1) 700)))) 1

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  have := (coprime_factorial_iff (by omega)).1 h.2
  by_contra d
  rcases (by omega : 700 < minFac p ∨ p ≤ minFac p) with e | e <;> nlinarith [minFac_sq_le_self (by omega) d]

theorem OMA.solution : OMA.R_oeis_a182481_R1.H1 := by
  have : (List.range' 1 1000).all fun n => (List.range' 1 139).any fun k => Q (Nat.sub (Nat.mul (Nat.mul 6 k) n) 1) && Q (Nat.add (Nat.mul (Nat.mul 6 k) n) 1) := by decide +kernel
  intro n a b
  simp [List.mem_range'_1] at this
  obtain ⟨k, ⟨c, -⟩, e, f⟩ := this n a (by omega)
  exact ⟨k, c, P e, P f⟩
