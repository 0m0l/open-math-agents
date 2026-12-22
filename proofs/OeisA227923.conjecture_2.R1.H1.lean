import OMAReductions.R_OeisA227923_conjecture_2_R1

open Nat

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 6561 && Nat.beq (Nat.gcd p (Nat.factorial (Nat.sub (Nat.sub p 1) (Nat.sub (Nat.sub p 1) 80)))) 1

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  have := (coprime_factorial_iff (by omega)).1 h.2
  by_contra d
  rcases (by omega : 80 < minFac p ∨ p ≤ minFac p) with e | e <;> nlinarith [minFac_sq_le_self (by omega) d]

def F (Y : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x c => c ||| Y <<< x) 0

theorem K (Y) (l : List ℕ) n (h : (F Y l).testBit n) : ∃ x ∈ l, x ≤ n ∧ Y.testBit (n - x) := by
  induction l <;> simp [F] at * <;> aesop

def X := (List.range' 2 1003).filter fun x => Q (6*x-1) && Q (12*x-1)
def Y := (List.range' 2 1003).filter fun y => Q (6*y-1) && Q (6*y+1)

theorem OMA.solution : OMA.R_OeisA227923_conjecture_2_R1.H1 := by
  have : (List.range' 5 1000).all fun n => n == 13 || X.any fun x => x != n - x && (F 1 Y).testBit (n - x) := by decide +kernel
  intro n a b c
  simp [List.mem_range'_1] at this
  obtain ⟨x, d, e, f⟩ := (this n a (by omega)).resolve_left b
  obtain ⟨y, g, h, i⟩ := K _ _ _ f
  simp [X, Y, List.mem_range'_1, testBit_one_eq_true_iff_self_eq_zero] at d g i
  exact ⟨x, y, by omega, by omega, by omega, by omega, P d.2.1, P d.2.2, P g.2.1, P g.2.2⟩
