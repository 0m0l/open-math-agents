import OMAReductions.R_OeisA227923_conjecture_3_R1_H2_R1

open Nat

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 48841 && Nat.beq (Nat.gcd p (Nat.factorial (Nat.sub (Nat.sub p 1) (Nat.sub (Nat.sub p 1) 220)))) 1

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  have := (coprime_factorial_iff (by omega)).1 h.2
  by_contra d
  rcases (by omega : 220 < minFac p ∨ p ≤ minFac p) with e | e <;> nlinarith [minFac_sq_le_self (by omega) d]

def F (Y : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x c => c ||| Y <<< x) 0

theorem K (Y) (l : List ℕ) n (h : (F Y l).testBit n) : ∃ x ∈ l, x ≤ n ∧ Y.testBit (n - x) := by
  induction l <;> simp [F] at * <;> aesop

def X := (List.range' 1 4000).filter fun x => Q (6*x-1) && Q (12*x-1)
def Y := (List.range' 1 4000).filter fun y => Q (6*y+1) && Q (6*y+5)

theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R1_H2_R1.H1 := by
  have : (List.range' 1002 2999).all (F (F 1 Y) X).testBit := by decide +kernel
  intro n _ a b
  obtain ⟨x, c, d, e⟩ := K _ _ _ (List.all_eq_true.1 this n (List.mem_range'_1.2 ⟨a, by omega⟩))
  obtain ⟨y, f, g, i⟩ := K _ _ _ e
  simp [X, Y, List.mem_range'_1, testBit_one_eq_true_iff_self_eq_zero] at c f i
  exact ⟨x, y, by omega, by omega, by omega, P c.2.1, P c.2.2, P f.2.1, P f.2.2⟩
