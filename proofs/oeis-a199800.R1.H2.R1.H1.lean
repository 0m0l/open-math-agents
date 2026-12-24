import OMAReductions.R_oeis_a199800_R1_H2_R1

open Nat

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 32761 && Nat.beq (Nat.gcd p (Nat.factorial (Nat.sub (Nat.sub p 1) (Nat.sub (Nat.sub p 1) 180)))) 1

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  have := (coprime_factorial_iff (by omega)).1 h.2
  by_contra d
  rcases (by omega : 180 < minFac p ∨ p ≤ minFac p) with e | e <;> nlinarith [minFac_sq_le_self (by omega) d]

def F (Y : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x c => c ||| Y <<< x) 0

theorem K (Y) (l : List ℕ) n (h : (F Y l).testBit n) : ∃ x ∈ l, x ≤ n ∧ Y.testBit (n - x) := by
  induction l <;> simp [F] at * <;> aesop

def T := (List.range' 1 5000).filter fun q => Q (6*q-1) && Q (6*q+1)
def R := (List.range' 1 5000).filter Q

theorem OMA.solution : OMA.R_oeis_a199800_R1_H2_R1.H1 := by
  have : (List.range' 1012 3989).all (F (F 1 R) T).testBit := by decide +kernel
  intro n _ a b
  obtain ⟨q, c, d, e⟩ := K _ _ _ (List.all_eq_true.1 this n (List.mem_range'_1.2 ⟨a, by omega⟩))
  obtain ⟨p, f, g, i⟩ := K _ _ _ e
  simp [T, R, List.mem_range'_1, testBit_one_eq_true_iff_self_eq_zero] at c f i
  exact ⟨p, q, by omega, by omega, P f.2, P c.2.1, P c.2.2⟩
