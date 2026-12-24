import OMAReductions.R_oeis_a083382_R1_H2_R1

/-! Each row has a prime in `(row * n, (row + 1) * n]`, found by a search over odd numbers. Primality of `x < 61 ^ 2`
is checked by `x` coprime to `(min (x - 1) 60)!`, written `(60 - (60 - (x - 1)))!`. -/

def T (x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x 3721 && Nat.beq (Nat.gcd x (60 - (60 - (x - 1))).factorial) 1

theorem P {p : ℕ} : T p → p.Prime := by
  simp [T]
  intro a b c
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_factorial_iff (by omega)] at c
  by_contra d
  have := Nat.minFac_sq_le_self (by omega) d
  have := (Nat.not_prime_iff_minFac_lt a).1 d
  have : 60 < p.minFac := by omega
  nlinarith

def E (g : ℕ → Bool) (f : ℕ) : ℕ → Bool := Nat.rec (fun _ => false) (fun _ r x => g x || r (Nat.add x 2)) f

theorem R {g : ℕ → Bool} : ∀ {f x}, E g f x → ∃ y, g y
  | 0, _, h => nomatch h
  | _ + 1, x, h => (Bool.or_eq_true_iff.1 h).elim (⟨x, ·⟩) R

theorem M : (List.range' 2 59).all fun n => (List.range' 2 (n - 2)).all fun r => E (fun p => T p && Nat.blt (r * n) p && Nat.ble p ((r + 1) * n)) n (r * n + 1 ||| 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1.H1 := by
  intro n a b r c d
  have := M
  simp at this
  obtain ⟨p, h⟩ := R (this n a (by omega) r c (by omega))
  simp at h
  exact ⟨p, P h.1.1, h.1.2, h.2⟩
