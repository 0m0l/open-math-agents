import OMAReductions.R_oeis_a047949_R1

def G (n : ℕ) : ℕ := Nat.rec 1 (fun k r => Nat.mul (k + 1) r) n

def Q p := Nat.blt 1 p && Nat.gcd p (G (p - 1)) == 1

theorem H {p : ℕ} (h : Q p) : p.Prime := by
  have e n : G n = Nat.factorial n := by induction n <;> simp_all [G, Nat.factorial_succ]
  simp only [Q, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one, e] at h
  rw [Nat.coprime_factorial_iff (by omega)] at h
  exact Nat.prime_def_minFac.2 ⟨h.1, by have := Nat.minFac_le (by omega : 0 < p); omega⟩

def W (t : ℕ → Bool) (f : ℕ) : ℕ → ℕ := Nat.rec id (fun _ r p => bif t p then p else r (p + 1)) f

def T n m := Nat.ble m n && Q (n - m) && Q (n + m)

theorem OMA.solution : OMA.R_oeis_a047949_R1.H1 := by
  intro n a b
  have := List.all_eq_true.1 (by decide +kernel : (List.range' 2 1000).all fun n => T n (W (T n) 99 0)) n (List.mem_range'_1.2 ⟨a, by omega⟩)
  simp only [T, Bool.and_eq_true, Nat.ble_eq] at this
  exact ⟨_, this.1.1, H this.1.2, H this.2⟩
