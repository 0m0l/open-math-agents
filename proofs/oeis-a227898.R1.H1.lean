import OMAReductions.R_oeis_a227898_R1

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 804609 && Nat.gcd p (min (p - 1) 896).factorial == 1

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

theorem OMA.solution : OMA.R_oeis_a227898_R1.H1 := by
  have h : (List.range' 6 901).all fun n => ((List.range' 0 906).filter fun p => Q p && Q (p + 6)).any fun p => Nat.blt p n && Q (n + (n - p) ^ 2) := by decide +kernel
  intro n a b
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range'_1, List.mem_filter, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨p, ⟨-, c, d⟩, e, u⟩ := h n ⟨a, by omega⟩
  exact ⟨p, P c, e, P d, P u⟩
