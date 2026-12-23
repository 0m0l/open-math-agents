import OMAReductions.R_oeis_a227898_R1_H2_R1

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 25000000 && Nat.gcd p (min (p - 1) 4999).factorial == 1

theorem P {p : ℕ} (h : Q p) : p.Prime := by
  simp only [Q, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [Nat.coprime_factorial_iff (by omega)] at f
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  rcases min_lt_iff.1 f with g | g
  · omega
  nlinarith

def T (n : ℕ) : Bool := ((List.range' 0 5000).filter fun p => Q p && Q (p + 6)).any fun p => Nat.blt p n && Q (n + (n - p) ^ 2)

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a227898_R1_H2_R1.H1 := by
  have h (k) (_ : k < 8) : (List.range' (907 + 512 * k) 512).all T := by interval_cases k <;> decide +kernel
  intro n _ a b
  have := List.all_eq_true.1 (h ((n - 907) / 512) (by omega)) n (List.mem_range'_1.2 (by omega))
  simp only [T, List.any_eq_true, List.mem_filter, Bool.and_eq_true, Nat.blt_eq] at this
  obtain ⟨p, ⟨-, c, d⟩, e, u⟩ := this
  exact ⟨p, P c, e, P d, P u⟩
