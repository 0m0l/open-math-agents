import OMAReductions.R_mo_439892_R1_H1_R1

/-! Goldbach for every even `p + 1 ≤ 3001`: an odd `q` is searched with `q` and `p + 1 - q` prime. Primality of
`x < 55 ^ 2` is checked by `x` coprime to `(min (x - 1) 54)!`, written `(54 - (54 - (x - 1)))!`. -/

def T (x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x 3025 && Nat.beq (Nat.gcd x (54 - (54 - (x - 1))).factorial) 1

theorem P {p : ℕ} : T p → p.Prime := by
  simp [T]
  intro a b c
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_factorial_iff (by omega)] at c
  by_contra d
  have := Nat.minFac_sq_le_self (by omega) d
  have := (Nat.not_prime_iff_minFac_lt a).1 d
  have : 54 < p.minFac := by omega
  nlinarith

def E (g : ℕ → Bool) (f : ℕ) : ℕ → Bool := Nat.rec (fun _ => false) (fun _ r x => g x || r (Nat.add x 2)) f

theorem R {g : ℕ → Bool} : ∀ {f x}, E g f x → ∃ y, g y
  | 0, _, h => nomatch h
  | _ + 1, x, h => (Bool.or_eq_true_iff.1 h).elim (⟨x, ·⟩) R

theorem M : (List.range' 7 499 6).all fun p => E (fun q => T q && T (p + 1 - q)) p 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_439892_R1_H1_R1.H1 := by
  intro _ p a h _ e
  have := a.two_le
  obtain ⟨q, h⟩ := R (List.all_eq_true.1 M p (List.mem_range'.2 ⟨p / 6 - 1, by omega, by omega⟩))
  simp at h
  exact ⟨q, _, P h.1, P h.2, by have := (P h.2).pos; omega⟩
